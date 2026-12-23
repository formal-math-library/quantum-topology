/-
The derivatives of a tame perturbation along a sequence of paths that converges.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.PathLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.CylinderShift
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PathNorm

/-!
# Derivatives of tame perturbations along sequences of paths

The derivatives of a tame perturbation at the paths of a sequence that converges over a piece of
length one of the cylinder are bounded there, in every order.

## Main results

* `FurtherProofs.MonopoleKnot.sobolevSize_cylinderField_shift`: the norm of a path moved in time.
* `FurtherProofs.MonopoleKnot.TendsToPath.exists_slicewiseDerivative_le`: the bounds.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Filter MonopoleFloer
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

variable (he) in
omit [T2Space Y] in
include he in
/-- The norm over a piece of length one of the cylinder, for the path moved in time. -/
theorem sobolevSize_cylinderField_shift {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (s : ℝ) (k : ℕ) :
    sobolevSize (cylinderFrame e) (Icc 0 1 ×ˢ univ) k (cylinderField fun t => z (t + s)) =
      sobolevSize (cylinderFrame e) (Icc s (s + 1) ×ˢ univ) k (cylinderField z) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  rw [← sobolevSize_comp_add he s (measurableSet_Icc.prod MeasurableSet.univ) k
    (contMDiff_cylinderField hz)]
  refine congrArg (fun K => sobolevSize (cylinderFrame e) K k _) (ext fun p => ?_)
  simp [add_comm s]

/-- A sequence of paths that converges over a piece of length one of the cylinder, moved in time, is
a Cauchy sequence. -/
theorem TendsToPath.tendsto_pathNormNat_sub (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    e univ) {z : ℕ → ℝ → MonopoleFloer.Field Y} {w : ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w) {s : ℝ}
    (h : TendsToPath e (Icc s (s + 1)) z w) (k : ℕ) :
    Tendsto (fun p : ℕ × ℕ => pathNormNat e k ((fun t => z p.1 (t + s)) - fun t => z p.2 (t + s)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_pathNormNat_le he k
  have hs {z w : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (hw : IsSmoothFamily w) :
      IsSmoothFamily (z - w) := ⟨hz.1.sub hw.1, hz.2.sub hw.2⟩
  have h0 (z : ℝ → MonopoleFloer.Field Y) : 0 ≤ pathNormNat e k z := Real.sqrt_nonneg _
  have h1 : Tendsto (fun n => pathNormNat e k ((fun t => z n (t + s)) - fun t => w (t + s))) atTop
      (𝓝 0) := by
    have h2 := (tendsToPath_iff he hz hw).1 h s ⟨le_rfl, by simp⟩ (s + 1) ⟨by simp, le_rfl⟩ k
    have h3 : Tendsto (fun n => ENNReal.ofReal
        (pathNormNat e k ((fun t => z n (t + s)) - fun t => w (t + s)))) atTop (𝓝 0) :=
      tendsto_zero_of_le_mul (C := C) ENNReal.coe_ne_top h2 <| Eventually.of_forall fun n => by
        rw [show cylinderField (z n) - cylinderField w = cylinderField (z n - w) from rfl,
          ← sobolevSize_cylinderField_shift he (hs (hz n) hw)]
        exact (hC _ (isSmoothFamily_shift (hs (hz n) hw) s)).1
    have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
    simpa only [ENNReal.toReal_zero, Function.comp_def, ENNReal.toReal_ofReal (h0 _)] using h4
  have h2 := (h1.comp tendsto_fst).add (h1.comp tendsto_snd)
  rw [prod_atTop_atTop_eq, add_zero] at h2
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun p => ?_) h2
  have hw' := isSmoothFamily_shift hw s
  have h3 := hs (isSmoothFamily_shift (hz p.1) s) hw'
  have h4 := hs (isSmoothFamily_shift (hz p.2) s) hw'
  have h5 := pathNormNat_add_le he k h3 (hs hw' (isSmoothFamily_shift (hz p.2) s))
  have h6 := pathNormNat_smul he k h4 (-1)
  rw [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] at h6
  rwa [sub_add_sub_cancel, h6] at h5

/-- **Along a sequence of paths that converges** the derivatives of a tame perturbation are bounded,
in every order. -/
theorem TendsToPath.exists_slicewiseDerivative_le (hq : IsTame he u q)
    {z : ℕ → ℝ → MonopoleFloer.Field Y} {w : ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w) {s : ℝ}
    (h : TendsToPath e (Icc s (s + 1)) z w) (j : ℕ) : ∃ C : ℝ≥0, ∀ n v, IsSmoothFamily v →
      sobolevSize (cylinderFrame e) (Icc s (s + 1) ×ˢ univ) j
          (cylinderField (slicewiseDerivative q ![v] (z n))) ≤
        C * sobolevSize (cylinderFrame e) (Icc s (s + 1) ×ˢ univ) j (cylinderField v) := by
  have hD := hq.derivative_sobolev (max 2 j) (le_max_left _ _) j (le_max_right _ _) 0
  have hZ (n : ℕ) := isSmoothFamily_shift (hz n) s
  have h0 (v : ℝ → MonopoleFloer.Field Y) : 0 ≤ pathNormNat e j v := Real.sqrt_nonneg _
  have hv1 {v : ℝ → MonopoleFloer.Field Y} (hv : IsSmoothFamily v) (i : Fin 1) :
      IsSmoothFamily ((![v] : Fin 1 → ℝ → MonopoleFloer.Field Y) i) := by
    fin_cases i
    exact hv
  have hs {v z : ℝ → MonopoleFloer.Field Y} (hv : IsSmoothFamily v) (hz : IsSmoothFamily z) :
      IsSmoothFamily (slicewiseDerivative q ![v] z) :=
    isSmoothFamily_fieldDerivative hq.smooth (hv1 hv) hz
  choose A hA using fun n => hD.1 _ (hZ n)
  obtain ⟨⟨N₁, N₂⟩, hN⟩ := eventually_atTop.1
    (hD.2 _ hZ (h.tendsto_pathNormNat_sub he hz hw (max 2 j)) 1 one_pos)
  set N := max N₁ N₂
  set B := 1 + ∑ m ∈ Finset.range (N + 1), |A m| with hB
  have hAB {m : ℕ} (hm : m ≤ N) : 1 + |A m| ≤ B := add_le_add le_rfl (Finset.single_le_sum
    (f := fun m => |A m|) (fun _ _ => abs_nonneg _) (Finset.mem_range_succ_iff.2 hm))
  have hdB (n : ℕ) (v : ℝ → MonopoleFloer.Field Y) (hv : IsSmoothFamily v) : pathNormNat e j
      (slicewiseDerivative q ![v] fun t => z n (t + s)) ≤ B * pathNormNat e j v := by
    have h3 (m : ℕ) : pathNormNat e j (slicewiseDerivative q ![v] fun t => z m (t + s)) ≤
        |A m| * pathNormNat e j v :=
      ((hA m ![v] (hv1 hv)).trans_eq (congrArg (A m * ·) (Fin.prod_univ_one _))).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (h0 v))
    rcases le_total n N with hn | hn
    · exact (h3 n).trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left zero_le_one).trans (hAB hn)) (h0 v))
    have h4 := (hN (n, N) ⟨(le_max_left _ _).trans hn, le_max_right _ _⟩ ![v] (hv1 hv)).trans_eq
      (congrArg (1 * ·) (Fin.prod_univ_one _))
    have h5 := pathNormNat_add_le he j (z := (slicewiseDerivative q ![v] fun t => z n (t + s)) -
      slicewiseDerivative q ![v] fun t => z N (t + s)) ⟨(hs hv (hZ n)).1.sub (hs hv (hZ N)).1,
        (hs hv (hZ n)).2.sub (hs hv (hZ N)).2⟩ (hs hv (hZ N))
    rw [sub_add_cancel] at h5
    exact h5.trans ((add_le_add h4 (h3 N)).trans ((add_mul 1 |A N| _).symm.trans_le
      (mul_le_mul_of_nonneg_right (hAB le_rfl) (h0 v))))
  obtain ⟨C, hC⟩ := exists_pathNormNat_le he j
  refine ⟨C * (B.toNNReal * C), fun n v hv => ?_⟩
  have h2 : (fun t => slicewiseDerivative q ![v] (z n) (t + s)) =
      slicewiseDerivative q ![fun t => v (t + s)] fun t => z n (t + s) := funext fun t =>
    congrArg (fieldDerivative q · (z n (t + s))) (funext fun i => by fin_cases i; rfl)
  rw [← sobolevSize_cylinderField_shift he (hs hv (hz n)), ← sobolevSize_cylinderField_shift he hv,
    h2]
  have hv' := isSmoothFamily_shift hv s
  refine (hC _ (hs hv' (hZ n))).2.trans ?_
  push_cast
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul' le_rfl ((ENNReal.ofReal_le_ofReal (hdB n _ hv')).trans ?_)
  rw [ENNReal.ofReal_mul' (h0 _)]
  exact mul_le_mul' le_rfl (hC _ hv').1

end FurtherProofs.MonopoleKnot
