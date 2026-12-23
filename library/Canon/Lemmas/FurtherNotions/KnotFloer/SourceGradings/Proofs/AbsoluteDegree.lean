/-
Lemmas only: the Maslov grading of the knot of a link is the absolute grading.
-/
import Canon.Lemmas.AdditionalLemmas.AbsoluteGrading.Proofs.Uniqueness
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Proofs.OfDegree.Assembly
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.BasepointDegrees

/-!
# The Maslov grading of the knot of a link is the absolute grading

A degree of the generators of pointed diagrams with the laws of the moves and of the handles is the
absolute grading of Heegaard Floer homology.  So on a diagram of the knot of a link with `m + 1`
components the Maslov grading, counted from the top, is the absolute grading less `m / 2`.

## Main results

* `FloerTheory.AbsoluteGrading.eq_of_isAbsoluteGrading`: the degree is the absolute grading.
* `FurtherNotions.KnotFloer.holdsForGenericPath_isGrading_iff_absolute`: so is the Maslov grading.
-/

open Set Function HeegaardFloer FloerAnalysis FloerTheory.AbsoluteGrading
open FloerAnalysis.AnalyticBridge (pointed)
open scoped Manifold ContDiff

noncomputable section

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} (hd : 0 < D.genus + 1 - 1)
  {δ : PointedDegree} (hδ : IsMoveDegree δ) (htwo : HasTwoHandleLaw δ) (hone : HasOneHandleLaw δ)
  {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)

include hδ htwo hone hdeg

/-- **The absolute grading** of a generator of a torsion structure is its degree, for every degree
with the laws of the moves and of the handles. -/
theorem FloerTheory.AbsoluteGrading.eq_of_isAbsoluteGrading {t : Manifold.VectorFieldClass (𝓡 3) Y}
    (ht : HasTorsionChernClass o t) {x : D.Generator} (hx : x ∈ D.spinGenerators t) :
    deg D x = δ (pointed D hd) x :=
  (AdditionalLemmas.AbsoluteGrading.eq_of_isRationalGrading hdeg.toIsRationalGrading
    (isAbsoluteGrading_gradingFamily hδ htwo hone
      FloerTheory.TorsionNonvanishing.hasNonzeroPlus).toIsRationalGrading (by omega) ht x hx).trans
    (gradingFamily_eq δ D hd x)

/-- **The Maslov grading of the knot of a link is the absolute grading.**  On an admissible diagram
of the knot of a link with `m + 1` components, with the basepoints `w` and `z`, the functions `M`
and `A` are the Maslov and Alexander gradings, counted from the top, exactly when all generators
have torsion structures, `M + m / 2` is their absolute grading, and `M - 2 A + m / 2` is their
absolute degree when `z` is the basepoint. -/
theorem FurtherNotions.KnotFloer.holdsForGenericPath_isGrading_iff_absolute {m : ℕ} {z : D.Surface}
    {K : Knot.Link (𝓡 3) Y 1}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) (hA : D.IsAdmissible)
    (hD : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K) :
    D.HoldsForGenericPath fun J => ∀ M A : D.Generator → ℤ,
      IsLinkHatHomology.IsGrading SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint z J M A ↔
        ∀ x, (∃ t, HasTorsionChernClass o t ∧ x ∈ D.spinGenerators t) ∧ deg D x = M x + m / 2 ∧
          δ ((pointed D hd).atPoint rfl (mem_offCurves_of_isKnotDiagram hD)) x =
            M x - 2 * A x + m / 2 := by
  refine AnalyticDiagram.holdsForGenericPath_mono
    (holdsForGenericPath_isGrading_iff_degree hd hδ hK hA hD) fun J hJ M A =>
      (hJ M A).trans (forall_congr' fun x => ?_)
  have := D.isDiagram.isPointed.isHeegaardSplitting.connectedSpace
  constructor
  · rintro ⟨hx, hM, hMA⟩
    obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators D x
    have htor := Checks.TorsionGenerator.hasTorsionChernClass_of_isTorsionAt D hd ht hx
    exact ⟨⟨t, htor, ht⟩, (eq_of_isAbsoluteGrading hd hδ htwo hone hdeg htor ht).trans hM, hMA⟩
  · rintro ⟨⟨t, htor, ht⟩, hM, hMA⟩
    exact ⟨isTorsionAt_of_mem_spinGenerators htor D hd ht,
      (eq_of_isAbsoluteGrading hd hδ htwo hone hdeg htor ht).symm.trans hM, hMA⟩

end
