/-
The slices of a path of monopole fields are bounded by the norm of the path.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.PathLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SliceGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FamilyBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.CylinderShift

/-!
# Slices of paths

A path of monopole fields with one more derivative in square mean has slices in square mean at each
time, also at the ends of the interval.

## Main results

* `FurtherProofs.MonopoleKnot.exists_fieldNorm_le_pathNormNat`: over the times from `0` to `1`.
* `FurtherProofs.MonopoleKnot.exists_fieldNorm_le_sobolevSize`: over longer intervals.
* `FurtherProofs.MonopoleKnot.TendsToPath.eventually_fieldNorm_le`: limits of paths are uniform
  limits of slices.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Filter MonopoleFloer
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include he

omit [T2Space Y] [CompactSpace Y] he in
/-- The norm of order zero of a path. -/
private theorem pathNormNat_zero (z : ℝ → MonopoleFloer.Field Y) :
    pathNormNat e 0 z = √(∫ t in (0 : ℝ)..1, fieldNorm e 0 (z t) ^ 2) := by
  have h (t : ℝ) : timeDeriv 0 z t = z t := by simp [timeDeriv]
  simp [pathNormNat, h, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- **The trace of a path**: the norms of the slices between `0` and `1` are bounded by the norm of
the path with one more derivative. -/
theorem exists_fieldNorm_le_pathNormNat (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z : ℝ → MonopoleFloer.Field Y, IsSmoothFamily z → ∀ t ∈ Icc (0 : ℝ) 1,
      fieldNorm e k (z t) ≤ C * pathNormNat e (k + 1) z := by
  induction k with
  | zero =>
    refine ⟨5, by norm_num, fun z hz t ht => ?_⟩
    obtain ⟨s, hs, h1⟩ := exists_mul_le_integral (continuous_fieldNorm_sq he hz 0) zero_le_one
    have h2 := fieldNorm_sub_le_sqrt he hz le_rfl hs ht
    have hs' := isSmoothField_slice hz s
    have ht' := isSmoothField_slice hz t
    have h3 := fieldNorm_add_le he 0 hs' (y := z t - z s) ⟨ht'.1.sub hs'.1, ht'.2.sub hs'.2⟩
    have h4 := pathNormNat_succ_le he hz 0
    rw [add_sub_cancel] at h3
    rw [sub_zero, Real.sqrt_one, one_mul, ← pathNormNat_zero] at h2
    rw [sub_zero, mul_one] at h1
    have h5 : fieldNorm e 0 (z s) ≤ pathNormNat e 0 z :=
      (Real.le_sqrt_of_sq_le h1).trans_eq (pathNormNat_zero z).symm
    linarith [h4.1, h4.2.1]
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨C * 4, by positivity, fun z hz t ht => ?_⟩
    have ht' := isSmoothField_slice hz t
    have h1 := (pathNormNat_succ_le he (isSmoothFamily_const ht') k).2.2.2
    have h2 (i : Fin 3) : pathNormNat e k (sliceDeriv e i fun _ => z t) ≤
        C * pathNormNat e (k + 2) z :=
      (pathNormNat_const k (sliceDeriv e i z t)).trans_le
        ((h _ (isSmoothFamily_sliceDeriv he hz i) t ht).trans
          (mul_le_mul_of_nonneg_left ((pathNormNat_succ_le he hz (k + 1)).2.2.1 i) hC))
    have h3 : pathNormNat e k (timeDeriv 1 fun _ : ℝ => z t) = 0 := by
      have h : (timeDeriv 1 fun _ : ℝ => z t) = (0 : ℝ) • fun _ => z t :=
        funext fun s => Prod.ext (funext fun y => by simp [timeDeriv])
          (funext fun y => by simp [timeDeriv])
      rw [h, pathNormNat_smul he k (isSmoothFamily_const ht'), abs_zero, zero_mul]
    rw [pathNormNat_const, pathNormNat_const, h3] at h1
    have h4 := h z hz t ht
    have h5 := mul_le_mul_of_nonneg_left (pathNormNat_succ_le he hz (k + 1)).1 hC
    refine (h1.trans (add_le_add_right (Finset.sum_le_sum fun i _ => h2 i) _)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith

/-- **The trace of a path** over intervals of length at least one. -/
theorem exists_fieldNorm_le_sobolevSize (k : ℕ) : ∃ C : ℝ≥0, ∀ a b : ℝ, a + 1 ≤ b →
    ∀ z : ℝ → MonopoleFloer.Field Y, IsSmoothFamily z → ∀ t ∈ Icc a b,
      ENNReal.ofReal (fieldNorm e k (z t)) ≤
        C * sobolevSize (cylinderFrame e) (Icc a b ×ˢ univ) (k + 1) (cylinderField z) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨C, hC, h⟩ := exists_fieldNorm_le_pathNormNat he k
  obtain ⟨C', h'⟩ := exists_pathNormNat_le he (k + 1)
  refine ⟨C.toNNReal * C', fun a b hab z hz t ht => ?_⟩
  set s := min t (b - 1)
  have hs : s ≤ t := min_le_left _ _
  have hs1 : s ≤ b - 1 := min_le_right _ _
  have hs2 : a ≤ s := le_min ht.1 (by linarith)
  have hs3 : t ≤ s + 1 := by
    rcases min_cases t (b - 1) with h | h <;> linarith [ht.2]
  have hzs := isSmoothFamily_shift hz s
  have h1 := h _ hzs (t - s) ⟨by linarith, by linarith⟩
  have h2 := sobolevSize_comp_add he s (K := Icc s (s + 1) ×ˢ univ) (measurableSet_Icc.prod .univ)
    (k + 1) (contMDiff_cylinderField hz)
  rw [sub_add_cancel] at h1
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_mul hC, ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right ((h' _ hzs).1.trans (mul_le_mul_right ?_ _)) _
  have h3 : Icc 0 1 ×ˢ univ = (fun p : ℝ × Y => (p.1 + s, p.2)) ⁻¹' (Icc s (s + 1) ×ˢ univ) :=
    Set.ext fun p => by simp [add_comm s]
  rw [h3]
  exact h2.trans_le (sobolevSize_mono (prod_mono (Icc_subset_Icc hs2 (by linarith)) le_rfl))

/-- Limits of paths are uniform limits of slices, up to the ends. -/
theorem TendsToPath.eventually_fieldNorm_le {J : Set ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
    {w : ℝ → MonopoleFloer.Field Y} (h : TendsToPath e J z w) (hz : ∀ n, IsSmoothFamily (z n))
    (hw : IsSmoothFamily w) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a + 1 ≤ b) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ t ∈ Icc a b, fieldNorm e k (z n t - w t) ≤ ε := by
  obtain ⟨C, hC⟩ := exists_fieldNorm_le_sobolevSize he k
  have h1 := ENNReal.Tendsto.const_mul ((tendsToPath_iff he hz hw).1 h a ha b hb (k + 1))
    (.inr (ENNReal.coe_ne_top (r := C)))
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_le_const (ENNReal.ofReal_pos.2 hε)] with n hn t ht
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).1 ((hC a b hab (z n - w)
    ⟨(hz n).1.sub hw.1, (hz n).2.sub hw.2⟩ t ht).trans hn)

end FurtherProofs.MonopoleKnot
