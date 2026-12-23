/-
The way of a path of monopole fields in each Sobolev norm is at most the integral of its speed.
-/
import Canon.Lemmas.Analysis.EllipticFredholm.DenseEstimate
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SpinorBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Norms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Curves

/-!
# The way of a path

The distance of two slices of a path, in any Sobolev norm, is at most the integral of the norm of
the velocity.

## Main results

* `FurtherProofs.MonopoleKnot.fieldNorm_sub_le_integral_timeDeriv`: the way of a path.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer
open EllipticFredholm (toCompletion norm_toCompletion)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

/-- **The way of a path** in a Sobolev norm is at most the integral of its speed. -/
theorem fieldNorm_sub_le_integral_timeDeriv (k : ℕ) {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) {s t : ℝ} (hst : s ≤ t) :
    fieldNorm e k (z t - z s) ≤ ∫ r in s..t, fieldNorm e k (timeDeriv 1 z r) := by
  set ι := toCompletion (pathSeminorm he k)
  have hn : ∀ z, ‖ι z‖ = pathNormNat e k z.1 := norm_toCompletion (pathSeminorm he k)
  have hι : IsContinuousOnFamilies ι := isContinuousOnFamilies_of_pathNormNat_le he (C := 1)
    fun z => (hn z).trans_le (one_mul _).ge
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz 1
  let γ : (w : ℝ → MonopoleFloer.Field Y) → IsSmoothFamily w → ℝ → smoothPaths Y := fun w hw r =>
    ⟨fun _ => w r, isSmoothFamily_const (isSmoothField_slice hw r)⟩
  have hγ : ∀ w hw, IsSmoothFamily fun p : ℝ × ℝ => (γ w hw p.1).1 p.2 := fun w hw =>
    isSmoothFamily_comp hw contDiff_fst
  have hd : ∀ r, HasDerivAt (fun r => ι (γ z hz r)) (ι (γ _ hv r)) r := fun r => by
    have h1 := hasDerivAt_apply_family hι (w := fun s => γ z hz (s + r)) (w' := γ _ hv r)
      (isSmoothFamily_comp hz (contDiff_fst.add contDiff_const)) fun _ => by
        have h := timeDeriv_shift z r 0
        rw [zero_add, timeDeriv_one] at h
        exact h.symm
    have h2 := HasDerivAt.comp_sub_const r r (by rwa [sub_self])
    simpa only [sub_add_cancel] using h2
  have hc : Continuous fun r => ι (γ _ hv r) := hι.continuous (hγ _ hv)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (hc.intervalIntegrable s t)
  have h2 : ∀ w hw r, ‖ι (γ w hw r)‖ = fieldNorm e k (w r) := fun w hw r =>
    (hn _).trans (pathNormNat_const k _)
  have h3 : fieldNorm e k (z t - z s) = ‖ι (γ z hz t) - ι (γ z hz s)‖ := by
    rw [← map_sub, hn]
    exact (pathNormNat_const k _).symm
  rw [h3, ← h1]
  exact (intervalIntegral.norm_integral_le_integral_norm hst).trans_eq (by simp only [h2])

end FurtherProofs.MonopoleKnot
