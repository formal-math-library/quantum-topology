/-
Framed tangles as tangles with one label and as tangles with a structure.
-/
import Canon.Lemmas.Links2.Proofs.StructuredTangle.Labelled
import Canon.Published2.StructuredTangle.Framed
import Canon.TangleGeneral.Labels.Proofs.Framed

/-!
# Framed tangles as labelled tangles

A framing of a tangle gives a path of planes for each of its points, from the normal plane to the
base plane.  Officially the framed tangles are the tangles with a structure for the space of these
paths.  In the proofs they are the tangles whose points are labelled by such a path and by the only
point of a space.

## Main definitions

* `Published2.Links.StructuredTangle.oneLabel r e n`: the homeomorphism of the two spaces of paths.

## Main results

* `Published2.Links.StructuredTangle.tangIso_inv_comp`: the two isomorphisms agree.
-/

open CategoryTheory HigherBord HigherTangle

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace Published2.Links.StructuredTangle

open TangleGeneral.Labels (PathSpace baseMap tangIso)
open Published2.StructuredTangle (framedIso map)

variable (r e n : ℕ)

/-- The paths of planes that end at the base plane, with the only label. -/
def oneLabel :
    {γ : C(unitInterval, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))) //
      (γ 1).toSubmodule = basePlane r e n} ≃ₜ
      PathSpace (baseMap r e n) where
  toFun γ := ⟨(PUnit.unit, γ.1), TangleGeneral.Labels.eq_basePoint γ.2⟩
  invFun x := ⟨x.1.2, by rw [x.2]; exact Submodule.range_starProjection _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **Framed tangles**: the isomorphism with the tangles with one label is the official isomorphism
with the tangles with a structure, up to the homeomorphism of the two spaces of paths. -/
theorem tangIso_inv_comp :
    (tangIso r e n).inv ≫ (spaceIso (TangleGeneral.Labels.pathStart (baseMap r e n))).hom =
      (framedIso r e n).hom ≫ map (oneLabel r e n : C(_, _)) rfl :=
  rfl

end Published2.Links.StructuredTangle
