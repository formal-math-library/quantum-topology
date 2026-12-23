/-
Every SLn quantum trace is a state sum over the lifts of a web to the faces.
-/
import Canon.Lemmas.QuantumTrace.SLn.Existence
import Canon.Lemmas.QuantumTrace.SLn.TraceUnique
import Canon.Lemmas.Skein.SLnCounit.HalfPlaneEvaluation
import Canon.Lemmas.Skein.SLnCounit.RowBalance
import Canon.Lemmas.Skein.SLnCut.SplittingTheorem

/-!
# The state sum of a quantum trace

A quantum trace is given on disjoint triangles, so there is only one quantum trace, the one
assembled from the cut traces of the triangulated surfaces.  Hence every
quantum trace sends a web transverse to the interior edges to the sum over its lifts to the faces of
the products of the values of one triangle map.

## Main results

* `FurtherTheorems.SLnNaturality.trace_eq`: two quantum traces agree.
* `FurtherTheorems.SLnNaturality.exists_isCutTrace`: the state sum formula.
-/

open scoped Manifold ContDiff
open Set Function Surface Skein SLnTriangle

universe u v t

noncomputable section

namespace FurtherTheorems.SLnNaturality

variable {n : ℕ} {R : Type*} [CommRing R] {w : Rˣ}
  {Tr Tr' : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n)}

/-- **There is only one quantum trace.** -/
theorem trace_eq (hn : 2 ≤ n) (hTr : IsSLnQuantumTrace n w Tr) (hTr' : IsSLnQuantumTrace n w Tr')
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
    [Fintype F] {lam : IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o) :
    Tr S o F E lam h = Tr' S o F E lam h :=
  hTr.eq_of_eq_triangles (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg =>
      (hg.existsUnique_isSLnSplittingHom hn (w ^ n)).exists) hTr'
    (fun D _ _ _ o F E _ τ hτ hinj => AlgHom.ext fun x => (hTr.2.snd D o F E τ hτ hinj x).trans
      (hTr'.2.snd D o F E τ hτ hinj x).symm) S o F E lam h

/-- **The state sum formula of a quantum trace.**  A quantum trace of a web transverse to the
interior edges is the sum over its lifts to the faces of the products of the values of one
homogeneous triangle map. -/
theorem exists_isCutTrace (hn : 2 ≤ n) (hTr : IsSLnQuantumTrace n w Tr) :
    ∃ φ₀ : StatedSLnSkein n ModelTriangle.orientation.{u} R (w ^ n) →ₐ[R]
        FockGoncharovTorus R w ModelTriangle.triangulation.{u} n,
      IsSLnTriangleMap w ModelTriangle.triangulation.{u} () φ₀ ∧ IsTriangleHomogeneous φ₀ ∧
      ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t)
        [Fintype F] (lam : IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o),
        ∃ χ, lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ ∧
          IsCutTrace φ₀ lam χ ((toFaceTorus n lam w).comp (Tr S o F E lam h)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ε, hε, hval⟩ := SLnCounit.exists_isEvaluation (w ^ n) hn
  obtain ⟨φ₀, hφ, hhom⟩ := exists_homogeneous_triangleMap.{u} hn w hε
    fun _ _ _ hL hG _ hj => SLnCounit.exists_signCount_eq_of_isValue (w ^ n) hval hL hG hj
  obtain ⟨Tr', hTr', hcut⟩ := exists_isSLnQuantumTrace (by omega)
    ModelTriangle.isSmooth_triangulation hφ hhom fun _ _ _ _ _ _ _ _ _ _ _ _ _ h =>
      (h.existsUnique_isSLnSplittingHom hn (w ^ n)).exists
  refine ⟨φ₀, hφ, hhom, fun S _ _ _ o F E _ lam h => ?_⟩
  rw [trace_eq hn hTr hTr' h]
  exact hcut S o F E lam h

end FurtherTheorems.SLnNaturality
