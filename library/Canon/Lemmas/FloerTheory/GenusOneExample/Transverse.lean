/-
Transversally cut out moduli spaces of every class from the regularity of the discs that move.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.ConstantDisc
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberRegular
import Canon.Lemmas.FloerAnalysis.TR.Transversality
import Canon.Lemmas.FloerAnalysis.Transverse.RegularClass

/-!
# Transversality from regular discs

Given that the discs of a pointed diagram are smooth with exponential ends, a path at which every
disc that is not constant is regular cuts out every moduli space transversally: the remaining
discs are the constant ones at generators, and these are regular for every path.

## Main results

* `FloerTheory.GenusOneExample.isTransverse_of_smoothDiscs`: the statement above.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.GenusOneExample

/-- Where the discs are smooth and those that are not constant are regular, the moduli space of
every class is cut out transversally. -/
theorem isTransverse_of_smoothDiscs {D : PointedDiagram} {A : AnalyticData D}
    (hsmooth : TR.HasSmoothDiscs A) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (J : A.PathsOf)
    (hreg : ∀ x y u, TR.IsDisc A J x y u → (∃ z z', u z ≠ u z') →
      TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u) :
    FloerAnalysis.GenericPaths.IsTransverse SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J.1 := by
  intro x y φ u hu
  obtain ⟨hJ, hw, hφ, hol⟩ := hu
  obtain ⟨hsm, hends⟩ := hsmooth x y J u ⟨hw, hol⟩
  subst hφ
  refine Transverse.exists_transverse_stripRep hp hp' hJ hw hol hsm hends ?_
    fun h => TR.isStripCoeff_const h (EuclideanSpace ℝ (Fin 0)) J
  by_cases hne : ∃ z z', u z ≠ u z'
  · exact hreg x y u ⟨hw, hol⟩ hne
  -- what is left is the constant disc at a generator, a member of the constant family of paths
  simp only [not_exists, not_not] at hne
  have hux : ∀ c, u c = x.1 := fun c =>
    (hne c StripPath.bottomPoint).trans (hw.1 StripPath.bottomPoint rfl)
  have hyx : y = x := Subtype.ext ((hw.2.1 StripPath.topPoint rfl).symm.trans (hux _))
  subst hyx
  rw [show u = ContinuousMap.const _ y.1 from ContinuousMap.ext hux]
  have hconst : Continuation.IsPathJoining (fun _ : ℝ => J.1) J.1 J.1 0 :=
    ⟨fun _ => J.2.1, fun _ _ => rfl, fun _ _ => rfl, fun x₀ =>
      ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 J.2.1).2 x₀).comp
        contDiff_snd.contDiffOn fun _ hb => hb.2⟩
  exact Continuation.isRegularMember_const A.toNearlySymmetricData hp hp' hconst (fun _ => J.2) y

end FloerTheory.GenusOneExample
