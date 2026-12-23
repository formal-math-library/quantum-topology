/-
The lengths of the images of the slices of a function.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Slices of a function

The slice of a function `ρ` at `r` is the set of points with `ρ p = r`.  The length of its image
under a function `y` bounds the variation of `y` on the components of the slice, and the integral of
these lengths is the area of an image in the plane.

## Main definition

* `FurtherProofs.OoguriVafa.sliceLength`: the length.

## Main results

* `FurtherProofs.OoguriVafa.exists_step`: a smooth step.
* `FurtherProofs.OoguriVafa.abs_sub_le_sliceLength`: the variation on the components.
* `FurtherProofs.OoguriVafa.lintegral_sliceLength_le`: the integral of the lengths.
-/

open MeasureTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- A smooth function that is one on an interval and zero off a larger one. -/
theorem exists_bump {s s' t' t : ℝ} (hs : s < s') (ht : t' < t) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ Icc s' t', ψ x = 1) ∧
      ∀ x ∉ Ioo s t, ψ x = 0 := by
  obtain ⟨ψ, h0, h1, h⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, ℝ)
    (isOpen_Ioo (a := s) (b := t)).isClosed_compl (isClosed_Icc (a := s') (b := t'))
    (disjoint_compl_left_iff_subset.2 (Icc_subset_Ioo hs ht))
  exact ⟨ψ, ψ.contMDiff.contDiff, h, fun x hx => h1 hx, fun x hx => h0 hx⟩

/-- A smooth function has a smooth primitive. -/
theorem exists_contDiff_deriv_eq {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (c : ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ deriv g = ψ ∧ ∀ x, g x = ∫ y in c..x, ψ y := by
  have h (x) : HasDerivAt (fun x => ∫ y in c..x, ψ y) (ψ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hψ.continuous.intervalIntegrable _ _)
      (hψ.continuous.stronglyMeasurableAtFilter _ _) hψ.continuous.continuousAt
  have h1 : deriv (fun x => ∫ y in c..x, ψ y) = ψ := funext fun x => (h x).deriv
  exact ⟨_, contDiff_infty_iff_deriv.2 ⟨fun x => (h x).differentiableAt, h1.symm ▸ hψ⟩, h1,
    fun _ => rfl⟩

/-- A smooth step from zero to one on the interval of length `2 δ` about `r`, whose slope is at most
`1 / δ`. -/
theorem exists_step (r : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ χ ψ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ Continuous ψ ∧
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ≤ r - δ, χ t = 0) ∧ (∀ t ≥ r + δ, χ t = 1) ∧
      (∀ t, |deriv χ t| ≤ 1 / δ * ψ t) ∧ (∀ t, ψ t ≤ 1) ∧ ∀ t ∉ Ioo (r - δ) (r + δ), ψ t = 0 := by
  obtain ⟨ψ, hψ, h1, h2, h3⟩ := exists_bump (s := r - δ) (s' := r - δ / 2) (t' := r + δ / 2)
    (t := r + δ) (by linarith) (by linarith)
  obtain ⟨g, hg, hd, hgx⟩ := exists_contDiff_deriv_eq hψ (r - δ)
  have hm : Monotone g := monotone_of_deriv_nonneg (hg.differentiable (by simp)) fun x =>
    hd ▸ (h1 x).1
  have h0 : ∀ t ≤ r - δ, g t = 0 := fun t ht => by
    rw [hgx, intervalIntegral.integral_congr (g := fun _ => 0) fun y hy => ?_]
    · simp
    · rw [uIcc_of_ge ht] at hy
      exact h3 y fun h => h.1.not_ge hy.2
  have h4 : ∀ t ≥ r + δ, g t = g (r + δ) := fun t ht => by
    rw [hgx, hgx, ← intervalIntegral.integral_add_adjacent_intervals (b := r + δ)
      (hψ.continuous.intervalIntegrable _ _) (hψ.continuous.intervalIntegrable _ _),
      intervalIntegral.integral_congr (a := r + δ) (g := fun _ => 0) fun y hy => ?_]
    · simp
    · rw [uIcc_of_le ht] at hy
      exact h3 y fun h => h.2.not_ge hy.1
  have h5 : δ ≤ g (r + δ) := by
    have h6 : g (r + δ / 2) - g (r - δ / 2) = δ := by
      rw [hgx, hgx, intervalIntegral.integral_interval_sub_left
        (hψ.continuous.intervalIntegrable _ _) (hψ.continuous.intervalIntegrable _ _),
        intervalIntegral.integral_congr (g := fun _ => 1) fun y hy => ?_]
      · simp
      · rw [uIcc_of_le (by linarith)] at hy
        exact h2 y hy
    have h7 := hm (show r - δ ≤ r - δ / 2 by linarith)
    have h8 := hm (show r + δ / 2 ≤ r + δ by linarith)
    rw [h0 _ le_rfl] at h7
    linarith
  have h9 : 0 < g (r + δ) := hδ.trans_le h5
  refine ⟨fun t => (g (r + δ))⁻¹ * g t, ψ, contDiff_const.mul hg, hψ.continuous, fun t => ?_,
    fun t ht => ?_, fun t ht => ?_, fun t => ?_, fun t => (h1 t).2, h3⟩
  · have h10 : 0 ≤ g t := by
      rcases le_total t (r - δ) with h | h
      · exact (h0 t h).ge
      · exact (h0 _ le_rfl).ge.trans (hm h)
    have h11 : g t ≤ g (r + δ) := by
      rcases le_total t (r + δ) with h | h
      · exact hm h
      · exact (h4 t h).le
    exact ⟨mul_nonneg (inv_nonneg.2 h9.le) h10, (inv_mul_le_one₀ h9).2 h11⟩
  · exact (congrArg _ (h0 t ht)).trans (mul_zero _)
  · exact (congrArg _ (h4 t ht)).trans (inv_mul_cancel₀ h9.ne')
  · rw [deriv_const_mul_field, hd, abs_mul, abs_of_pos (inv_pos.2 h9), abs_of_nonneg (h1 t).1,
      one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ h5) (h1 t).1

variable {S : Type*} {ρ y : S → ℝ} {r : ℝ}

/-- **The length** of the image under `y` of the slice of `ρ` at `r`. -/
def sliceLength (ρ y : S → ℝ) (r : ℝ) : ℝ :=
  volume.real (Prod.mk r ⁻¹' range fun p => (ρ p, y p))

theorem sliceLength_nonneg : 0 ≤ sliceLength ρ y r := measureReal_nonneg

variable [TopologicalSpace S] [CompactSpace S] (hρ : Continuous ρ) (hy : Continuous y)
include hρ hy

private theorem isCompact_slices : IsCompact (range fun p => (ρ p, y p)) :=
  isCompact_range (by fun_prop)

private theorem volume_slice_ne_top : volume (Prod.mk r ⁻¹' range fun p => (ρ p, y p)) ≠ ⊤ :=
  ne_top_of_le_ne_top ((isCompact_slices hρ hy).image continuous_snd).measure_ne_top
    (measure_mono fun y hy => ⟨(r, y), hy, rfl⟩)

theorem measurable_sliceLength : Measurable (sliceLength ρ y) :=
  (measurable_measure_prodMk_left (isCompact_slices hρ hy).measurableSet).ennreal_toReal

/-- On a component of the slice a function varies at most by the length of its image. -/
theorem abs_sub_le_sliceLength {p q : S} (hp : ρ p = r)
    (hq : q ∈ connectedComponentIn {q | ρ q = r} p) : |y q - y p| ≤ sliceLength ρ y r := by
  have h1 : IsPreconnected (y '' connectedComponentIn {q | ρ q = r} p) :=
    isPreconnected_connectedComponentIn.image _ hy.continuousOn
  have h2 : uIcc (y p) (y q) ⊆ Prod.mk r ⁻¹' range fun p => (ρ p, y p) := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := h1.ordConnected.uIcc_subset
      (mem_image_of_mem _ (mem_connectedComponentIn hp)) (mem_image_of_mem _ hq) hx
    exact ⟨z, Prod.ext (connectedComponentIn_subset {q | ρ q = r} p hz) rfl⟩
  have h3 := measureReal_mono h2 (volume_slice_ne_top hρ hy)
  rwa [Measure.real, Real.volume_interval, ENNReal.toReal_ofReal (abs_nonneg _)] at h3

/-- **The integral of the lengths** is at most the area of the image in the plane. -/
theorem lintegral_sliceLength_le {s t : ℝ} {m : ENNReal} (h : ∀ g ψ : ℝ → ℝ, ContDiff ℝ ∞ g →
      Continuous ψ → (∀ x, |deriv g x| ≤ ψ x) → (∀ x, ψ x ≤ 1) → (∀ x ∉ Ioo s t, ψ x = 0) →
        volume (range fun p => (g (ρ p), y p)) ≤ m) :
    ∫⁻ r in Ioo s t, ENNReal.ofReal (sliceLength ρ y r) ≤ m := by
  let I (n : ℕ) : Set ℝ := Ioo (s + 1 / (n + 1)) (t - 1 / (n + 1))
  have hI : Monotone I := fun i j hij => Ioo_subset_Ioo
    (add_le_add_right (Nat.one_div_le_one_div hij) _)
    (sub_le_sub_left (Nat.one_div_le_one_div hij) _)
  have hU : Ioo s t = ⋃ n, I n := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun n => Ioo_subset_Ioo
      (le_add_of_nonneg_right (by positivity)) (sub_le_self _ (by positivity)))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2))
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hn
    exact mem_iUnion.2 ⟨n, by linarith, by linarith⟩
  rw [hU, setLIntegral_iUnion_of_directed _ hI.directed_le]
  refine iSup_le fun n => ?_
  have h0 : (0 : ℝ) < 1 / (n + 1) := by positivity
  obtain ⟨ψ, hψ, h1, h2, h3⟩ := exists_bump (s := s) (t := t) (lt_add_of_pos_right s h0)
    (sub_lt_self t h0)
  obtain ⟨g, hg, hd, hgx⟩ := exists_contDiff_deriv_eq hψ (s + 1 / (n + 1))
  have h4 : ∀ x ∈ I n, g x = x - (s + 1 / (n + 1)) := fun x hx => by
    rw [hgx, intervalIntegral.integral_congr (g := fun _ => 1) fun y hy => ?_]
    · simp
    · rw [uIcc_of_le hx.1.le] at hy
      exact h2 y ⟨hy.1, hy.2.trans hx.2.le⟩
  refine le_trans ?_ (h (fun x => g x + (s + 1 / (n + 1))) ψ (hg.add contDiff_const) hψ.continuous
    (fun x => ?_) (fun x => (h1 x).2) h3)
  · have hA := (isCompact_slices hρ hy).measurableSet
    have h5 : ∫⁻ r in I n, ENNReal.ofReal (sliceLength ρ y r) =
        (volume.restrict (I n)).prod volume (range fun p => (ρ p, y p)) := by
      rw [Measure.prod_apply hA]
      exact lintegral_congr fun r => ENNReal.ofReal_toReal (volume_slice_ne_top hρ hy)
    rw [h5, Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply hA]
    refine measure_mono (μ := (volume : Measure (ℝ × ℝ))) ?_
    rintro _ ⟨⟨p, rfl⟩, hp, -⟩
    exact ⟨p, Prod.ext ((congrArg (· + _) (h4 _ hp)).trans (sub_add_cancel _ _)) rfl⟩
  · rw [deriv_add_const, hd, abs_of_nonneg (h1 x).1]

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
