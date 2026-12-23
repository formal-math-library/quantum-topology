import Canon.Lemmas.LanglandsTheory.DetRatio.IsDetRatioOfLaws
import Canon.Lemmas.LanglandsTheory.DetRatio.RunPostcomp
import Canon.Lemmas.LanglandsTheory.DetRatio.SplitLaw

/-!
# A determinant line has ratios

Ratios of runs respect maps of chains on discs and composition of runs, so the maps of values of a
determinant line have a family of ratios with the laws of a determinant ratio.

## Main results

* `LanglandsTheory.exists_isDetRatio`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement HopfAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- **Determinant lines have ratios**, for reductive groups on curves. -/
theorem exists_isDetRatio (hH : IsReductive k H) (hL : IsDetLine L) :
    ∃ χ : RatioFamily.{u, w} L, IsDetRatio χ :=
  exists_isDetRatio_of_laws hH hL
    (fun {_ _} _ _ {_ _ _} f h {_ _} hD {_ _ _ _ _ _} hab hab' hω hω' haa =>
      isRunPushed_iff_of_isRunRatio f h hD hH hab hab' hω hω' haa)
    (fun {_ _} hcov ev {_ _} f {_ _ _} h {_ _ _ _ _ _ _ _ _ _} ha hc hb₁ hb₂ hb₃ h₁ h₂ h₃ =>
      isRunComposite_of_carries f h hH hcov ev ha hc hb₁ hb₂ hb₃ h₁ h₂ h₃)

end LanglandsTheory

end
