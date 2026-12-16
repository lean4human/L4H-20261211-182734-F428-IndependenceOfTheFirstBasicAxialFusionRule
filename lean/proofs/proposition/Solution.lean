import Target
import RowenAxes

private def rowenGenerators : Set RowenSpace := {rowenA, rowenB}

private theorem rowen_generates (U : Submodule RowenField RowenSpace)
    (h : rowenGenerators ⊆ (U : Set RowenSpace))
    (hm : ∀ x ∈ U, ∀ y ∈ U, rowenProduct x y ∈ U) : U = ⊤ := by
  have ha : rowenA ∈ U := h (by simp [rowenGenerators])
  have hb : rowenB ∈ U := h (by simp [rowenGenerators])
  have hp : rowenProduct rowenA rowenB ∈ U := hm _ ha _ hb
  have he : (5 : RowenField) • rowenProduct rowenA rowenB = rowenY := by decide
  have hy : rowenY ∈ U := he ▸ U.smul_mem _ hp
  have hf : rowenB - rowenY = rowenX := by decide
  have hx : rowenX ∈ U := hf ▸ U.sub_mem hb hy
  apply top_unique
  intro u _
  rw [← rowen_coordinates u]
  exact U.add_mem (U.add_mem (U.smul_mem _ ha) (U.smul_mem _ hx)) (U.smul_mem _ hy)

private theorem rowen_axes (a : RowenSpace) (ha : a ∈ rowenGenerators) :
    a ≠ 0 ∧ rowenProduct a a = a ∧ rowenAnn a = 0 ∧
      rowenE a 1 = Submodule.span RowenField ({a} : Set RowenSpace) := by
  rcases (show a = rowenA ∨ a = rowenB by simpa [rowenGenerators] using ha) with rfl | rfl
  · exact ⟨by decide, by decide, rowen_a_ann, rowen_a_primitive⟩
  · exact ⟨by decide, by decide, rowen_b_ann, rowen_b_primitive⟩

private theorem rowen_fusion (a : RowenSpace) (ha : a ∈ rowenGenerators) :
    (∀ x ∈ rowenPair a, ∀ y ∈ rowenPair a, rowenProduct x y ∈ rowenPair a) ∧
      (∀ r ∈ rowenScalars, r ≠ 0 → r ≠ 1 →
        ∀ x ∈ rowenPair a, ∀ y ∈ rowenE a r, rowenProduct x y ∈ rowenE a r) := by
  rcases (show a = rowenA ∨ a = rowenB by simpa [rowenGenerators] using ha) with rfl | rfl
  · exact ⟨rowen_a_fusion_pair, fun r _ h₀ h₁ => rowen_a_fusion_other r h₀ h₁⟩
  · constructor
    · intro x hx y hy
      rw [rowen_b_pair] at hy ⊢
      exact rowen_b_fusion 1 x hx y hy
    · intro r _ _ _
      exact rowen_b_fusion r

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨RowenField, inferInstance, RowenSpace, inferInstance, inferInstance, rowenProduct,
    rowenScalars, rowenGenerators, inferInstance, inferInstance, ?_, inferInstance,
    by decide, by decide, by decide, ?_, rowen_mul_comm, ?_, rowen_generates,
    rowen_axes, rowen_fusion, ?_⟩
  · exact isUnit_iff_ne_zero.mpr (by decide)
  · intro r _ s _ h
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)
  · exact Set.to_countable _
  · have hx : rowenX ∈ rowenE rowenA 0 := (rowenA_zero _).mpr ⟨rfl,rfl⟩
    refine ⟨rowenA, by simp [rowenGenerators], rowenX, hx, rowenX, hx, ?_⟩
    rw [rowenA_zero]
    decide
