import Mathlib

instance rowenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev RowenField := ZMod 7
abbrev RowenSpace := RowenField × RowenField × RowenField

def rowenMul (u v : RowenSpace) : RowenSpace :=
  (u.1 * v.1 + u.2.1 * v.2.1 - u.2.2 * v.2.2,
   u.2.2 * v.2.2,
   3 * (u.1 * v.2.2 + u.2.2 * v.1) + u.2.2 * v.2.2)

def rowenProduct : RowenSpace →ₗ[RowenField] Module.End RowenField RowenSpace where
  toFun u :=
    { toFun := rowenMul u
      map_add' := by
        intro v w
        simp [rowenMul, Prod.ext_iff] ; ring_nf; simp
      map_smul' := by
        intro r v
        simp [rowenMul, Prod.ext_iff, smul_eq_mul] ; ring_nf; simp }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro w
    change rowenMul (u + v) w = rowenMul u w + rowenMul v w
    simp [rowenMul, Prod.ext_iff] ; ring_nf; simp
  map_smul' := by
    intro r u
    apply LinearMap.ext
    intro w
    change rowenMul (r • u) w = r • rowenMul u w
    simp [rowenMul, Prod.ext_iff, smul_eq_mul] ; ring_nf; simp

theorem rowen_mul_comm (u v : RowenSpace) :
    rowenProduct u v = rowenProduct v u := by
  change rowenMul u v = rowenMul v u
  simp [rowenMul, Prod.ext_iff] ; ring_nf; simp

def rowenA : RowenSpace := (1, 0, 0)
def rowenX : RowenSpace := (0, 1, 0)
def rowenY : RowenSpace := (0, 0, 1)
def rowenB : RowenSpace := (0, 1, 1)

def rowenScalars : List RowenField := [0, 1, 2, 3, 5]

abbrev rowenE (a : RowenSpace) (r : RowenField) :=
  Module.End.eigenspace (rowenProduct a) r

abbrev rowenPair (a : RowenSpace) := rowenE a 0 ⊔ rowenE a 1

theorem rowen_mem_eig (a : RowenSpace) (r : RowenField) (u : RowenSpace) :
    u ∈ rowenE a r ↔ rowenMul a u = r • u :=
  Module.End.mem_eigenspace_iff

theorem rowenA_apply (u : RowenSpace) : rowenMul rowenA u = (u.1, 0, 3 * u.2.2) := by
  simp [rowenMul, rowenA]

theorem rowenA_zero (u : RowenSpace) :
    u ∈ rowenE rowenA 0 ↔ u.1 = 0 ∧ u.2.2 = 0 := by
  rw [rowen_mem_eig, rowenA_apply, zero_smul]
  have h3 : ∀ t : RowenField, 3 * t = 0 ↔ t = 0 := by decide
  simp [Prod.ext_iff, h3]

theorem rowenA_one (u : RowenSpace) :
    u ∈ rowenE rowenA 1 ↔ u.2.1 = 0 ∧ u.2.2 = 0 := by
  rw [rowen_mem_eig, rowenA_apply, one_smul]
  have h3 : ∀ t : RowenField, 3 * t = t ↔ t = 0 := by decide
  simp only [Prod.ext_iff, true_and]
  exact and_congr eq_comm (h3 _)

theorem rowenB_apply (u : RowenSpace) :
    rowenMul rowenB u = (u.2.1 - u.2.2, u.2.2, 3 * u.1 + u.2.2) := by
  simp [rowenMul, rowenB]

theorem rowenB_zero (u : RowenSpace) : u ∈ rowenE rowenB 0 ↔ u = 0 := by
  rw [rowen_mem_eig, rowenB_apply, zero_smul]
  rcases u with ⟨x,y,z⟩
  have h3 : ∀ t : RowenField, 3 * t = 0 ↔ t = 0 := by decide
  constructor
  · intro h
    have hz : z = 0 := congrArg (fun v : RowenSpace => v.2.1) h
    subst z
    simp [Prod.ext_iff, h3] at h ⊢
    exact ⟨h.2,h.1⟩
  · intro h
    have ⟨hx,hy,hz⟩ : x = 0 ∧ y = 0 ∧ z = 0 := by simpa [Prod.ext_iff] using h
    simp [hx,hy,hz]

theorem rowenB_one (u : RowenSpace) :
    u ∈ rowenE rowenB 1 ↔ ∃ r : RowenField, u = r • rowenB := by
  rw [rowen_mem_eig, rowenB_apply, one_smul]
  rcases u with ⟨x,y,z⟩
  constructor
  · intro h
    have hz : z = y := congrArg (fun v : RowenSpace => v.2.1) h
    subst z
    have hx : 0 = x := by
      simpa only [sub_self] using congrArg (fun v : RowenSpace => v.1) h
    exact ⟨y, by simp [rowenB, hx.symm, smul_eq_mul]⟩
  · rintro ⟨r,h⟩
    have he : x = 0 ∧ y = r ∧ z = r := by simpa [rowenB, Prod.ext_iff, smul_eq_mul] using h
    simp [he.1,he.2.1,he.2.2]
