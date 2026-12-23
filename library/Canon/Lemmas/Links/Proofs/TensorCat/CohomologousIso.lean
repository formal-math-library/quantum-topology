import Canon.Lemmas.TensorCat.GroupTheoretical.TwistedAlgebraIso
import Canon.Lemmas.TensorCat.GroupTheoretical.TwistedGroupAlgebraLink
import Canon.Published.VecG.CohomologousIso

/-!
# Isomorphisms of twisted group algebras that rescale the basis vectors

Two cochains on a subgroup `L` that differ by the coboundary of a function `c` give isomorphic
twisted group algebras in `Vec_G^ω`: the isomorphism multiplies the basis vector of degree `a` by
`c a`. `Published.VecG.cohomologousIso` is this isomorphism for the algebras `A(L, ψ)`, and
`TensorCat.RightAction.IsTwistedGroupAlgebra.diagIso` for all algebras that have the basis and the
product of such an algebra.

## Main results

* `Published.Links.CohomologousIso.diagIso_eq`: the two agree on the algebras `A(L, ψ)`.
* `Published.Links.CohomologousIso.mat_diagIso`: on the other algebras they have the same matrix.
-/

universe u

open CategoryTheory MonoidalCategory

namespace Published.Links.CohomologousIso

open _root_.TensorCat _root_.TensorCat.VecG _root_.TensorCat.RightAction

variable {k : Type u} [Field k] {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {L : Subgroup G} [Finite L] {ψ ψ' : L → L → kˣ}

/-- **Isomorphisms of twisted group algebras.** Let `ψ` and `ψ'` differ by the coboundary of `c`.
Between the twisted group algebras `A(L, ψ)` and `A(L, ψ')` the isomorphism
`TensorCat.RightAction.IsTwistedGroupAlgebra.diagIso` for `c` is the isomorphism
`Published.VecG.cohomologousIso` for `c`. -/
theorem diagIso_eq (hψ : IsTwistedCochain ω L ψ) (hψ' : IsTwistedCochain ω L ψ') (c : L → kˣ)
    (hc : ∀ a b : L, ψ a b * c (a * b) = c a * c b * ψ' a b) :
    (isTwistedGroupAlgebra_twistedGroupAlgebra ω L ψ hψ).diagIso
      (isTwistedGroupAlgebra_twistedGroupAlgebra ω L ψ' hψ') c =
        (Mon.forget _).mapIso (VecG.cohomologousIso hψ hψ' c hc) :=
  rfl

/-- Let `A` and `A'` be algebras with bases indexed by `L` that satisfy the condition
`TensorCat.RightAction.IsTwistedGroupAlgebra` for `ψ` and `ψ'`. In these bases the isomorphism
`TensorCat.RightAction.IsTwistedGroupAlgebra.diagIso` has the matrix of
`Published.VecG.cohomologousIso`. -/
theorem mat_diagIso {A A' : _root_.TensorCat.VecG k ω} [MonObj A] [MonObj A'] {e : L ≃ A.ι}
    {e' : L ≃ A'.ι} (hA : IsTwistedGroupAlgebra A L ψ e) (hA' : IsTwistedGroupAlgebra A' L ψ' e')
    (hψ : IsTwistedCochain ω L ψ) (hψ' : IsTwistedCochain ω L ψ') (c : L → kˣ)
    (hc : ∀ a b : L, ψ a b * c (a * b) = c a * c b * ψ' a b) (a b : L) :
    mat (hA.diagIso hA' c).hom (e a) (e' b) =
      mat (VecG.cohomologousIso hψ hψ' c hc).hom.hom a b := by
  rw [← show _ = (VecG.cohomologousIso hψ hψ' c hc).hom.hom from
    congrArg Iso.hom (diagIso_eq hψ hψ' c hc)]
  have h := isTwistedGroupAlgebra_twistedGroupAlgebra ω L ψ hψ
  have h' := isTwistedGroupAlgebra_twistedGroupAlgebra ω L ψ' hψ'
  rcases eq_or_ne a b with rfl | hab
  · exact (hA.mat_diagIso_self hA' c a).trans (h.mat_diagIso_self h' c a).symm
  · exact (hA.mat_diagIso_ne hA' c hab).trans (h.mat_diagIso_ne h' c hab).symm

end Published.Links.CohomologousIso
