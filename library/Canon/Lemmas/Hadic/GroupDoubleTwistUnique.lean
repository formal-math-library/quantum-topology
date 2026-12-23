/-
The twist forms of the double of a finite group serve every presentation of its clasp element.
-/
import Canon.Lemmas.Hadic.GroupDoubleCore
import Canon.Lemmas.Hadic.TwistFormExists

/-!
# The twist forms of `D(G)` and the presentations of its clasp element

* `Hadic.GroupDouble.isTwistForm_iff_of_isClaspPresentation`: the forms `y ↦ ∑ y(a, a⁻¹)` and
  `y ↦ ∑ y(a, a)` are the only twist forms of the double of a finite group, for every presentation
  of its clasp element and not only for the families `δ_{b⁻¹} a⁻¹` and `δ_a b`.
-/

open PowerSeries HopfAlgebra

namespace Hadic.GroupDouble

variable (k : Type) [CommRing k] (G : Type) [Group G] [Fintype G] [DecidableEq G]

attribute [local instance] GroupDouble.isAdicComplete

/-- For every presentation of the clasp element of `D(G)` and each sign there is one twist form,
the one of that sign for the families `δ_{b⁻¹} a⁻¹` and `δ_a b`. -/
theorem isTwistForm_iff_of_isClaspPresentation
    (hB : IsCoreSubalgebra k (comul k G) (antipode k⟦X⟧) (rMatrix k G) 1
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)))
    {κ : Type} {d' d'' : κ → (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))}
    (hd : IsClaspPresentation k (antipode k⟦X⟧) (rMatrix k G)
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) d' d'') (s : ℤˣ)
    (T' : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) →ₗ[k⟦X⟧] k⟦X⟧) :
    IsTwistForm k hB d' d'' s T' ↔ T' = if s = 1 then twistPos k G else twistNeg k G := by
  have hc := isClaspPresentation k G
  obtain ⟨T, hT, -⟩ := IsClaspPresentation.exists_twistForms (φ := fun p : G × G =>
      ((LinearMap.proj p).comp (HopfAlgebra.GroupDouble.basis k⟦X⟧ G).equivFun.toLinearMap :
        HopfAlgebra.GroupDouble k⟦X⟧ G →ₗ[k⟦X⟧] k⟦X⟧)) (d := fun _ => 0) hB hc
    (isTopologicalBasis_of_linearEquiv_pi k
      (HopfAlgebra.GroupDouble.basis k⟦X⟧ G).equivFun.symm)
    (fun p q => by
      change (HopfAlgebra.GroupDouble.basis k⟦X⟧ G).equivFun
        (HopfAlgebra.GroupDouble.single k⟦X⟧ q.1 q.2) p = _
      change (HopfAlgebra.GroupDouble.basis k⟦X⟧ G).equivFun
        (HopfAlgebra.GroupDouble.basis k⟦X⟧ G q) p = _
      simp [eq_comm])
  rw [hT d' d'' hd, (hT (claspLeft k G) (claspRight k G) hc s _).1 (isTwistForm_ite k G hB s)]

end Hadic.GroupDouble
