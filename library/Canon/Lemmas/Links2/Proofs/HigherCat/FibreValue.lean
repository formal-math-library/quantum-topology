/-
The fibres of the relative nerve of a diagram on multisimplices.
-/
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Retarget
import Canon.Lemmas.Links2.Proofs.HigherCat.DiagramBase
import Canon.Published2.RelativeNerve.Fibre

/-!
# The fibres of the relative nerve of a diagram on `(Δⁿ)ᵒᵖ`

For a diagram `F` of simplicial sets on `(Δⁿ)ᵒᵖ` the proofs identify the fibre of the relative nerve
over an object with the value of `F` there, `InfinityCat.fibreValueIso`. The official isomorphism
`Published2.relativeNerveFibreIso` puts the value into the relative nerve in the same way.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat
open Canon (MultiSimplex)
open _root_.HigherCat.Bridge (diagramBase)

namespace Published2.Links.HigherCat

variable {n : ℕ} (F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) (J : Fin n → SimplexCategory)

/-- **The isomorphisms of the fibre over an object with the value there agree**: composed with the
inclusion of the fibre in the relative nerve, their inverses are the same map from the value. -/
theorem fibreValueIso_inv_comp :
    (fibreValueIso F J).inv ≫ (fibre (diagramBase F) (NDelta.pt.{u} J)).ι ≫
        (diagramNerveIso F).hom =
      (Published2.relativeNerveFibreIso (smallDiagram F) (AsSmall.up.obj (op J))).inv ≫
        pullback.fst _ _ := by
  refine Eq.trans ?_ (IsPullback.isoPullback_hom_fst _).symm
  rw [← Category.assoc, fibreValueIso_inv_ι]
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Export.RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext fun θ => ?_))
  exact ((F.obj (op J)).map_comp_apply _ (HigherCategory.cutoff θ).op x).symm.trans
    (congrArg (fun φ => (F.obj (op J)).map (Quiver.Hom.op φ) x)
      (HigherCategory.cutoff_comp_initialSegment θ))

end Published2.Links.HigherCat
