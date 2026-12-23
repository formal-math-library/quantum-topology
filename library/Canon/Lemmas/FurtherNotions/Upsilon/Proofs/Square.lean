/-
The square of the minus differential of a doubly pointed diagram of a knot in the three-sphere.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.UnmarkedSquare
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.GenericGoodPaths
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.SquareZeroPath

/-!
# The square of the minus differential at a generic path

For data whose marked points contain the basepoint the square of `∂⁻` is zero at a regular path, the
boundary degenerations of every generator being even in number.  The multiplicities are constant on
the regions, so the basepoint may be moved to a marked point of its region and the same holds for
all data with a marked point in every region.

## Main results

* `FurtherNotions.Upsilon.holdsForGenericPath_comp_self`: the square is zero.
-/

open Set Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Grid (moveBasepoints)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.Upsilon

/-- **The square of `∂⁻` is zero** at a generic path of the data of a diagram of a knot. -/
theorem holdsForGenericPath_comp_self {D : PointedDiagram}
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {z : Fin D.k → D.Surface}
    (i₀ : Fin D.k) (A : NearlySymmetricData D)
    (hA : Disjoint (closure A.nearDiagonal) (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper)))
    (hk : D.k = 1) (hD : D.IsKnotDiagramOf o z K) :
    A.HoldsForGenericPath fun J =>
      minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J ∘ₗ
        minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J = 0 := by
  have : Subsingleton (Fin D.k) := hk ▸ inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨w', hw'A, hw'⟩ := Grid.exists_marked_mem_region D A
  let a : AnalyticData (moveBasepoints D w' hw') :=
    { marked := A.marked
      nearDiagonal := A.nearDiagonal
      metric := A.metric
      isData := A.isData
      meetsEveryRegion := A.meetsEveryRegion
      disjoint_closure := hA
      w_mem := hw'A }
  have heq := fun J => Link.minusDifferential_eq_of_mem_region D (fun _ : Fin 1 => D.w i₀)
    (fun _ : Fin 1 => w' i₀) (fun _ => D.w_notMem i₀) (fun _ => hw' i₀) J
  obtain ⟨M, hM⟩ := Grid.exists_relativeMaslov hk hD i₀
  obtain ⟨H₁, H₂, ι, hι, -⟩ := id hD
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨U, hU, hUd, hP⟩ :=
    DoublyPointed.holdsForGenericPath_isGood ⟨moveBasepoints D w' hw', i₀, hk, z i₀⟩ a
  refine ⟨U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨hpath, hreg⟩ := hP J hJ
  have h := a.minusDifferential_comp_self_eq_zero (p := 3) (by norm_num) (by norm_num) hpath hreg
    i₀ (M := M) (fun x y φ μ n hμ hn => ?_)
    (fun f hf => PointedDiagram.IsDiagramOf.eq_zero_of_forall_isNull ⟨H₁, H₂, ι, hι⟩ hk
      Diag.isNull_sphere_three ((Grid.isPeriodicDomain_moved D w' hw' f).1 hf))
    fun x => MinusParity.parity_eq_zero MinusParity.systemInputs (moveBasepoints D w' hw') hk a
      hpath hreg x
  · rw [← heq J.1]
    exact h
  · have := hM x y φ μ (fun _ => n) hμ fun _ =>
      (Grid.isClassMultiplicity_moved D w' hw' i₀ φ n).1 hn
    simpa [maslovDifference] using this.symm

end FurtherNotions.Upsilon
