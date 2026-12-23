import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ClassifiedFibration
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SectionLoops
import Canon.Lemmas.InfinityCat.NerveThinLoops
import Canon.Lemmas.LanglandsSpectral.LS.NerveLoopsLoops

/-!
# Loops at sections of classified left fibrations

When a left fibration is classified by a category, its fibres over the values of `T` are nerves of
groupoids, so the loops at a section of it have contractible loops.

## Main results

* `LanglandsSpectral.isWeakEquivalence_toUnit_loops_of_classified`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open SSet (leftFibrations)

noncomputable section

namespace LanglandsSpectral

variable {M C 𝔇 : Type (u + 1)} [Category.{u} M] [Category.{u} C] [Category.{u} 𝔇] {p : 𝔇 ⥤ M}
  {T : M ⥤ C} {D : Over (nerve C : SSet.{u + 1})} (Ψ : nerve 𝔇 ⟶ D.left)
  (hΨ : Ψ ≫ D.hom = nerveMap p ≫ nerveMap T) (hp : leftFibrations (nerveMap p))
  (hD : leftFibrations D.hom)
  (hfib : ∀ a, HigherCat.IsWeakEquivalence
    (mapOver.fibrePushforward (P := Over.mk (nerveMap p)) Ψ hΨ
      (rfl : (nerveMap T).app _ a = _)))

include Ψ hΨ hp hD hfib in
/-- **The loops at a section have contractible loops.** -/
theorem isWeakEquivalence_toUnit_loops_of_classified
    (s : Over.mk (𝟙 (nerve C : SSet.{u + 1})) ⟶ D) (V : M)
    (y : Δ[0] ⟶ objectFibre (pathFibreProduct s s) (T.obj V)) :
    HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback y y)) := by
  let b := objectVertex (T.obj V)
  have := InfinityCat.kanComplex_fibre_of_leftFibration hD b
  have := kanComplex_nerve_fiber hp V
  have := InfinityCat.kanComplex_fibre_of_leftFibration 
    (leftFibrations_id (nerve C : SSet.{u + 1})) b
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  refine HigherCat.isWeakEquivalence_toUnit_loops_of_isIso
    (pathFibreProduct.toFibreHoPullback s s b) (fun z => ?_) y
  let a := SSet.pullbackFibreMap s.left (Over.w s) (SSet.const (X := Δ[0]) b)
  let π := pullback.snd (Over.mk (𝟙 (nerve C : SSet.{u + 1}))).hom (SSet.const (X := Δ[0]) b)
  have : IsIso π := inferInstanceAs (IsIso (pullback.snd (𝟙 _) _))
  obtain ⟨g, h₁, h₂⟩ :=
    (isWeakEquivalence_classifiedFibreMap Ψ hΨ hfib V).exists_homotopyInverse
  let q : Δ[0] ⟶ nerve (p.Fiber V) := inv π ≫ a ≫ g
  have := HigherCat.kanComplex_hoPullback a a
  have := HigherCat.kanComplex_hoPullback q q
  exact HigherCat.isWeakEquivalence_toUnit_loops_of_isWeakEquivalence
    (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (f := a) (g := a) (f' := q) (g' := q) (HigherCat.isWeakEquivalence_of_isIso π)
      (HigherCat.isWeakEquivalence_of_isIso π)
      (HigherCat.isWeakEquivalence_of_homotopyInverse g _ h₂ h₁)
      (IsIso.hom_inv_id_assoc π _).symm (IsIso.hom_inv_id_assoc π _).symm)
    isWeakEquivalence_toUnit_loops_loops_nerve z

end LanglandsSpectral

end
