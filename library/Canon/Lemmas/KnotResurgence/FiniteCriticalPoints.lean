/-
A state integral has finitely many non-degenerate critical points, which are algebraic.
-/
import Canon.KnotResurgence.CriticalPoint
import Canon.Lemmas.FurtherTheory.KnotResurgence.NondegenerateAlgebraic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Order.Filter.FilterProduct

/-!
# The number of critical points

If there were infinitely many non-degenerate critical points, then an ultraproduct of them would be
a non-degenerate solution of the gluing equations in an extension field of `ℂ`.  Such solutions are
algebraic over `ℂ`, so almost all of these points would be equal.

## Main results

* `NeumannZagierDatum.isAlgebraic_of_mem_nondegenerateCriticalPoints`: the points are algebraic.
* `NeumannZagierDatum.finite_nondegenerateCriticalPoints`: there are finitely many.
-/

open Filter Matrix

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The non-degenerate critical points are algebraic**: their coordinates are algebraic
numbers. -/
theorem isAlgebraic_of_mem_nondegenerateCriticalPoints {D : NeumannZagierDatum ι} {z : ι → ℂ}
    (h : z ∈ D.nondegenerateCriticalPoints) (j : ι) : IsAlgebraic ℚ (z j) :=
  FurtherTheory.isAlgebraic_of_det_ne_zero D.A D.B D.ν z (D.mem_criticalShapes_iff.1 h.1).1
    (D.equation_of_mem_criticalShapes h.1)
    (fun h0 => h.2 h.1 (by simp only [oneLoop, atCriticalPoint, h0, zero_mul, zero_div])) j

/-- **A state integral has finitely many non-degenerate critical points.** -/
theorem finite_nondegenerateCriticalPoints (D : NeumannZagierDatum ι) :
    D.nondegenerateCriticalPoints.Finite := by
  by_contra hS
  set S := D.nondegenerateCriticalPoints
  have : Infinite S := Set.infinite_coe_iff.2 hS
  let U : Ultrafilter S := hyperfilter S
  let ev : (S → ℂ) →+* (U : Filter S).Germ ℂ := Germ.coeRingHom _
  let _ : Algebra ℂ ((U : Filter S).Germ ℂ) := (ev.comp (Pi.constRingHom S ℂ)).toAlgebra
  let w (j : ι) : (U : Filter S).Germ ℂ := ev fun z => z.1 j
  have h0 {f g : S → ℂ} : ev f = ev g ↔ ∀ᶠ z in (U : Filter S), f z = g z := Germ.coe_eq
  have hne (z : S) := (D.mem_criticalShapes_iff.1 z.2.1).1
  have h1 (j : ι) : IsAlgebraic ℂ (w j) := by
    refine FurtherTheory.isAlgebraic_of_det_ne_zero D.A D.B D.ν w
      (fun j => ⟨fun h => ?_, fun h => ?_⟩) (fun i => ?_) (fun h => ?_) j
    · obtain ⟨z, hz⟩ := (h0.1 (h.trans (map_zero ev).symm)).exists
      exact (hne z j).1 hz
    · obtain ⟨z, hz⟩ := (h0.1 (h.trans (map_one ev).symm)).exists
      exact (hne z j).2 hz
    · have h2 : ev (∏ j, (fun z => z.1 j) ^ D.A i j * (1 - 1 / fun z => z.1 j) ^ D.B i j) =
          ev ((-1) ^ D.ν i) :=
        h0.2 (.of_forall fun z => by simpa using D.equation_of_mem_criticalShapes z.2.1 i)
      rwa [map_prod] at h2
    · let M : Matrix ι ι (S → ℂ) := D.A.map (Int.cast : ℤ → S → ℂ) *
        diagonal (fun j => 1 - 1 / fun z => z.1 j) +
          D.B.map (Int.cast : ℤ → S → ℂ) * diagonal (fun j => (fun z => z.1 j)⁻¹)
      have h2 : ev M.det = 0 := by
        rw [ev.map_det, ← h]
        congr 1
        ext i j
        show ev (M i j) = _
        simp only [M, Matrix.add_apply, mul_diagonal, map_apply]
        rfl
      obtain ⟨z, hz⟩ := (h0.1 (h2.trans (map_zero ev).symm)).exists
      refine z.2.2 z.2.1 ?_
      have h3 : (Pi.evalRingHom (fun _ => ℂ) z).mapMatrix M = D.A.map (Int.cast : ℤ → ℂ) *
          diagonal (fun j => 1 - 1 / z.1 j) +
            D.B.map (Int.cast : ℤ → ℂ) * diagonal (fun j => (z.1 j)⁻¹) := by
        ext i j
        simp [M, mul_diagonal]
      have h4 := ((Pi.evalRingHom (fun _ => ℂ) z).map_det M).symm.trans hz
      rw [h3] at h4
      simp only [oneLoop, atCriticalPoint, h4, Pi.zero_apply, zero_mul, zero_div]
  have h2 (j : ι) : ∃ c : ℂ, ∀ᶠ z in (U : Filter S), z.1 j = c := by
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one ℂ (w j)
      (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible (h1 j).isIntegral))
    exact ⟨c, h0.1 hc.symm⟩
  choose c hc using h2
  have h3 : ∀ᶠ z in (U : Filter S), z.1 = c := by
    filter_upwards [eventually_all.2 hc] with z hz using funext hz
  exact Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite
    fun z hz z' hz' => Subtype.ext (Eq.trans hz (Eq.symm hz'))) h3

end NeumannZagierDatum
