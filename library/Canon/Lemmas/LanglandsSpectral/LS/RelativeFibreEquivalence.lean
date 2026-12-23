import Canon.Lemmas.InfinityCat.PathFibreProduct.MapOver
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver

/-!
# Relative fibres of a fibrewise equivalence of left fibrations

A map of left fibrations that is a weak equivalence on every fibre is one on the relative fibres of
every diagram at every point.

## Main results

* `LanglandsSpectral.isWeakEquivalence_relFibre_mapTo`
-/

universe u

open CategoryTheory Limits Simplicial InfinityCat HomotopicalAlgebra SSet.modelCategoryQuillen
open SSet (leftFibrations overFibreMap)

noncomputable section

namespace LanglandsSpectral

/-- **A fibrewise equivalence is one on relative fibres.** -/
theorem isWeakEquivalence_relFibre_mapTo {B K : SSet.{u}} {p : K ⟶ B} {b : B _⦋0⦌} {v : K _⦋0⦌}
    (hv : p.app _ v = b) {X V : Over B} (hX : leftFibrations X.hom) (hV : leftFibrations V.hom)
    (f : X ⟶ V) (hf : ∀ s, HigherCat.IsWeakEquivalence (overFibreMap f s))
    {x : Δ[0] ⟶ pullback X.hom (SSet.const (X := Δ[0]) b)}
    {y : Δ[0] ⟶ pullback V.hom (SSet.const (X := Δ[0]) b)} (h : x ≫ overFibreMap f b = y) :
    HigherCat.IsWeakEquivalence (relFibre.mapTo hv f h) := by
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  have := hX.kanComplex_mapOver p
  have := hV.kanComplex_mapOver p
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hV b
  have := mapOver.fibration_evalTo hX hv
  have := mapOver.fibration_evalTo hV hv
  exact Export.isWeakEquivalence_pullback_map
    (mapOver.isWeakEquivalence_postcomp_of_fibrewise p hX hV f.left (Over.w f) fun s => hf _)
    (HigherCat.isWeakEquivalence_id _) (hf b)
    (mapOver.postcomp_evalTo _ _ _ hv).symm (h.trans (Category.id_comp _).symm)

end LanglandsSpectral

end
