import Mathlib

def wishpool_target_prop : Prop :=
  ∃ (C : Type) (commRingC : CommRing C),
    letI : CommRing C := commRingC
    ∃ (A : Type) (addCommGroupA : AddCommGroup A),
      letI : AddCommGroup A := addCommGroupA
      ∃ moduleA : Module C A,
        letI : Module C A := moduleA
        ∃ (L : A →ₗ[C] Module.End C A) (S : List C) (X : Set A),
          let E := fun (a : A) (r : C) => Module.End.eigenspace (L a) r
          let B := fun (a : A) => E a 0 ⊔ E a 1
          let annihilator := fun (a : A) =>
            S.foldr
              (fun r (product : Module.End C A) =>
                (L a - r • (LinearMap.id : Module.End C A)).comp product)
              (LinearMap.id : Module.End C A)
          IsDomain C ∧ IsNoetherianRing C ∧ IsUnit (2 : C) ∧ FaithfulSMul C A ∧
          S.Nodup ∧ 0 ∈ S ∧ 1 ∈ S ∧
          (∀ r ∈ S, ∀ s ∈ S, r ≠ s → IsUnit (r - s)) ∧
          (∀ x y : A, L x y = L y x) ∧ X.Countable ∧
          (∀ U : Submodule C A, X ⊆ (U : Set A) →
            (∀ x ∈ U, ∀ y ∈ U, L x y ∈ U) → U = ⊤) ∧
          (∀ a ∈ X, a ≠ 0 ∧ L a a = a ∧ annihilator a = 0 ∧
            E a 1 = Submodule.span C ({a} : Set A)) ∧
          (∀ a ∈ X,
            (∀ x ∈ B a, ∀ y ∈ B a, L x y ∈ B a) ∧
            (∀ r ∈ S, r ≠ 0 → r ≠ 1 →
              ∀ x ∈ B a, ∀ y ∈ E a r, L x y ∈ E a r)) ∧
          (∃ a ∈ X, ∃ x ∈ E a 0, ∃ y ∈ E a 0, L x y ∉ E a 0)
