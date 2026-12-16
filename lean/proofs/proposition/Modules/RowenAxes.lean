import RowenAlgebra

theorem rowen_coordinates (u : RowenSpace) :
    u.1 • rowenA + u.2.1 • rowenX + u.2.2 • rowenY = u := by
  simp [rowenA, rowenX, rowenY, smul_eq_mul]

def rowenAnn (a : RowenSpace) : Module.End RowenField RowenSpace :=
  rowenScalars.foldr (fun r p =>
    (rowenProduct a - r • (LinearMap.id : Module.End RowenField RowenSpace)).comp p) LinearMap.id

theorem rowen_linear_zero (P : Module.End RowenField RowenSpace)
    (ha : P rowenA = 0) (hx : P rowenX = 0) (hy : P rowenY = 0) : P = 0 := by
  apply LinearMap.ext
  intro u
  nth_rw 1 [← rowen_coordinates u]
  simp [ha, hx, hy]

theorem rowen_a_ann : rowenAnn rowenA = 0 := by
  apply rowen_linear_zero <;> decide

theorem rowen_b_ann : rowenAnn rowenB = 0 := by
  apply rowen_linear_zero <;> decide

theorem rowen_a_primitive : rowenE rowenA 1 = Submodule.span RowenField ({rowenA} : Set RowenSpace) := by
  ext u
  rw [rowenA_one, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨u.1, by simp [rowenA, smul_eq_mul, Prod.ext_iff, hx, hy]⟩
  · rintro ⟨r, rfl⟩
    simp [rowenA]

theorem rowen_b_primitive : rowenE rowenB 1 = Submodule.span RowenField ({rowenB} : Set RowenSpace) := by
  ext u
  rw [rowenB_one, Submodule.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

theorem rowen_a_pair (u : RowenSpace) : u ∈ rowenPair rowenA ↔ u.2.2 = 0 := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    simp [(rowenA_zero _).mp hx |>.2, (rowenA_one _).mp hy |>.2]
  · intro hu
    refine ⟨(0,u.2.1,0), (rowenA_zero _).mpr ⟨rfl,rfl⟩,
      (u.1,0,0), (rowenA_one _).mpr ⟨rfl,rfl⟩, ?_⟩
    simp [Prod.ext_iff, hu]

theorem rowen_b_pair : rowenPair rowenB = rowenE rowenB 1 := by
  have h : rowenE rowenB 0 = ⊥ := by
    ext u
    rw [rowenB_zero, Submodule.mem_bot]
  change rowenE rowenB 0 ⊔ rowenE rowenB 1 = rowenE rowenB 1
  rw [h, bot_sup_eq]

theorem rowen_a_fusion_pair (u : RowenSpace) (hu : u ∈ rowenPair rowenA)
    (v : RowenSpace) (hv : v ∈ rowenPair rowenA) : rowenProduct u v ∈ rowenPair rowenA := by
  rw [rowen_a_pair] at hu hv ⊢
  change (rowenMul u v).2.2 = 0
  simp [rowenMul, hu, hv]

theorem rowen_a_fusion_other (r : RowenField) (h0 : r ≠ 0) (h1 : r ≠ 1)
    (u : RowenSpace) (hu : u ∈ rowenPair rowenA) (v : RowenSpace) (hv : v ∈ rowenE rowenA r) :
    rowenProduct u v ∈ rowenE rowenA r := by
  have hz := (rowen_a_pair _).mp hu
  have eqv : (v.1, 0, 3 * v.2.2) = r • v :=
    (rowenA_apply v).symm.trans ((rowen_mem_eig _ _ _).mp hv)
  have hfirst : v.1 = 0 := by
    have h : v.1 = r * v.1 := congrArg Prod.fst eqv
    have he : (1 - r) * v.1 = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h1.symm)
  have hmid : v.2.1 = 0 := by
    have h : 0 = r * v.2.1 := congrArg (fun x : RowenSpace => x.2.1) eqv
    exact (mul_eq_zero.mp h.symm).resolve_left h0
  have hp : rowenProduct u v = (3 * u.1) • v := by
    change rowenMul u v = _
    simp [rowenMul, Prod.ext_iff, hz, hmid, hfirst, smul_eq_mul, mul_assoc]
  rw [hp]
  exact (rowenE rowenA r).smul_mem _ hv

theorem rowen_b_fusion (r : RowenField) (u : RowenSpace) (hu : u ∈ rowenPair rowenB)
    (v : RowenSpace) (hv : v ∈ rowenE rowenB r) : rowenProduct u v ∈ rowenE rowenB r := by
  rw [rowen_b_pair] at hu
  obtain ⟨c, rfl⟩ := (rowenB_one _).mp hu
  have he : rowenProduct rowenB v = r • v := (rowen_mem_eig _ _ _).mp hv
  rw [LinearMap.map_smul, LinearMap.smul_apply, he]
  exact (rowenE rowenB r).smul_mem _ ((rowenE rowenB r).smul_mem _ hv)
