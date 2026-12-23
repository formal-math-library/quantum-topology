/-
The upper fan of the open book with trivial monodromy.
-/
import Canon.Lemmas.Kuperberg.SphereFan
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BookDisc
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BookFrameLines
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PoleChart
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.UpperBase
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.UpperLines

/-!
# The upper fan of the open book with trivial monodromy

## Main results

* `FurtherProofs.KuperbergHennings.exists_isFan_bookFrame`: the fan.
-/

open Set Kuperberg Kuperberg.IsPresentedFraming Manifold.SpunDomain
open scoped Manifold Topology

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- Far from the origin the fan is a stereographic projection in the chart about the leftmost
point. -/
theorem IsPoleChart.val_add_fanInversion {f : Plane → ℝ} {h : IsDefining f}
    {F : (x : h.Carrier) → Space ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {χ : Space → h.Carrier}
    (H : IsPoleChart F χ) {v : Space} (hv : 2 ≤ ‖v‖) :
    h.val (χ (!₂[0, 1 / 2, 0] + fanInversion v)) =
      (2 / ((v 1 + 1) ^ 2 + v 0 ^ 2 + v 2 ^ 2 + 1)) •
        ((!₂[v 1 + 1, ((v 1 + 1) ^ 2 + v 0 ^ 2 + v 2 ^ 2 - 1) / 2], !₂[-v 0, v 2]) : Ambient) := by
  have h₀ : 0 < ‖v‖ := zero_lt_two.trans_le hv
  have h₁ : ‖(!₂[0, 1 / 2, 0] : Space)‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp
  have h₂ : ‖fanInversion v‖ ≤ 1 / 2 := by
    have h₃ : ‖(!₂[-v 0, v 1, v 2] : Space)‖ = ‖v‖ := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    rw [fanInversion, norm_smul, norm_inv, norm_pow, norm_norm, h₃, ← div_eq_inv_mul, sq,
      div_mul_cancel_left₀ h₀.ne', inv_eq_one_div]
    exact one_div_le_one_div_of_le zero_lt_two hv
  rw [H.val_eq _ ((norm_add_le _ _).trans (by linarith)), fanInversion,
    equatorChartMap_add_inversion (one_pow 2) (norm_pos_iff.1 h₀), ofQuat_apply]
  have h₃ : 2 + 2 * 1 * v 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) =
      (v 1 + 1) ^ 2 + v 0 ^ 2 + v 2 ^ 2 + 1 := by ring
  rw [sphereFanMap_apply_zero, sphereFanMap_apply_one, sphereFanMap_apply_two,
    sphereFanMap_apply_three, h₃]
  have h₄ : (v 1 + 1) ^ 2 + v 0 ^ 2 + v 2 ^ 2 + 1 ≠ 0 := by positivity
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;> simp <;>
    field_simp <;> ring

variable {n : ℕ}

/-- The base points of the circles are over the tops and the bottoms of the holes. -/
theorem val_slitCircle_one (σ : ℤˣ) (k : Fin n) : (isDefining_discFun n).val (slitCircle σ k 1) =
    (!₂[holeCentre n k, (σ : ℤ) * holeRadius n], 0) := by
  rw [val_slitCircle]
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;>
    simp [slitHeight_eq]

/-- The points of the closed 3-manifold over the tops and the bottoms of the holes are the base
points of the circles. -/
theorem eq_slitCircle_one {x : (isDefining_discFun n).Carrier} {k : Fin n} {σ : ℤˣ}
    (h₀ : ((isDefining_discFun n).val x).1 0 = holeCentre n k)
    (h₁ : ((isDefining_discFun n).val x).1 1 = (σ : ℤ) * holeRadius n) : x = slitCircle σ k 1 := by
  have h₂ : (isDefining_discFun n).val x = (!₂[holeCentre n k, (σ : ℤ) * holeRadius n], 0) := by
    refine Prod.ext (PiLp.ext fun i => ?_) ?_
    · fin_cases i
      exacts [h₀, h₁]
    · have h₃ := (isDefining_discFun n).spinFun_val x
      have h₄ : ¬discFun n ⟨holeCentre n k, holeRadius n⟩ < 0 := by
        rw [discFun_line_neg_iff, abs_of_pos (holeRadius_pos n)]
        exact fun h => h.1.false
      rw [spinFun, discFun_of_apply_eq σ h₀, discFun_units_mul, h₁, discFun_units_mul] at h₃
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by
        linarith [sq_nonneg ‖((isDefining_discFun n).val x).2‖]))
  exact (isDefining_discFun n).val_injective (h₂.trans (val_slitCircle_one σ k).symm)

/-- Near the lowest point of a hole there is no other slit than the one below this hole. -/
theorem eventually_apply_zero_eq (k : Fin n) :
    ∀ᶠ z in 𝓝 (!₂[holeCentre n k, -holeRadius n] : Plane),
      z ∈ ⋃ j : Fin n, pageSlit (-1) j → z 0 = holeCentre n k := by
  have hc : Continuous fun z : Plane => |slotPos n k (z 0)| :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).div_const _).abs
  filter_upwards [hc.continuousAt.eventually_lt_const (show _ < (9 : ℝ) by simp [slotPos])]
    with z hz hzs
  obtain ⟨j, hj, -⟩ := mem_iUnion.1 hzs
  by_contra hjk
  have h₁ := lt_abs_slotPos (j := j) (k := k) (fun h => hjk (h ▸ hj)) (hz.le.trans (by norm_num))
  rw [hj, slotPos, sub_self, zero_div, abs_zero] at h₁
  linarith

/-- Near the lowest point of a hole the function of the page increases towards the hole. -/
theorem eventually_halfGrad (k : Fin n) : ∀ᶠ z in 𝓝 (!₂[holeCentre n k, -holeRadius n] : Plane),
    0 < halfGrad (fun p => discFun n (toPlane.symm p)) z 1 ∧ ∃ m, 0 < m ∧
      halfGrad (fun p => discFun n (toPlane.symm p)) z 0 = m * (holeCentre n k - z 0) := by
  have hρ := holeRadius_pos n
  have hc : Continuous fun z : Plane => ‖expand n (toPlane.symm z) - k.val‖ :=
    (((contDiff_expand n).continuous.comp toPlane.symm.continuous).sub continuous_const).norm
  have h₀ : (0 : ℝ) < n + 1 := by positivity
  filter_upwards [hc.continuousAt.eventually_lt_const (show _ < (3 / 50 : ℝ) by
      dsimp only
      rw [toPlane_symm_apply, norm_expand_line, abs_neg, abs_of_pos hρ, holeRadius]
      field_simp
      norm_num),
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.eventually_lt_const
      (show _ < (0 : ℝ) from neg_neg_of_pos hρ)] with z hz hz₁
  obtain ⟨h₁, h₂⟩ := halfGrad_discFun_of_hole hz
  have hz₂ : z 1 < 0 := hz₁
  refine ⟨?_, 9 / 25 * (400 * (n + 1)) ^ 2, by positivity, ?_⟩
  · rw [h₂]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) hz₂
  · rw [h₁, holeCentre]
    ring

/-- **The open book with trivial monodromy has an upper fan.** -/
theorem exists_isFan_bookFrame {χ : Space → (isDefining_discFun n).Carrier}
    (H : IsPoleChart (bookFrame n) χ) :
    ∃ Θ, IsFan (bookFrame n) {y | 0 ≤ height (isDefining_discFun n) y}
      {y | height (isDefining_discFun n) y ≤ 0} (slitCircle (n := n) (-1)) 1
      (fun q => χ (!₂[0, 1 / 2, 0] + q)) Θ := by
  obtain ⟨L⟩ := nonempty_pageLines n
  choose d hd using fun j : Fin n => exists_disc_slitCircle (-1) j (one_pow 2 : (1 : ℝ) ^ 2 = 1)
  simp only [one_mul] at hd
  have hc := fun y => mul_pos (spunNormSq_pos (isDefining_discFun n) y)
    (pow_pos (turnFactor_pos (spunFrame (isDefining_discFun n)) (height (isDefining_discFun n))
      (fun x => turnFun n (toPlane.symm ((isDefining_discFun n).val x).1)) y) 2)
  have hdot := dot_gradTurn_spunFrame (isDefining_discFun n)
    fun x => turnFun n (toPlane.symm ((isDefining_discFun n).val x).1)
  refine ⟨_, L.isFan_fanMap (x₀ := χ 0) (isDefining_discFun n) (isFraming_bookFrame n) hc hdot
    (d := d) hd (fun j z => ?_) (fun i j hij => ?_) (fun v _ hv => H.val_add_fanInversion hv) ?_
    (fun y => valDeriv_bookFrame_nonpos) (fun y hy hy' hγ r hr h => ?_)
    fun j => L.isFanNear_fanMap _ hc hdot ?_ ?_ ?_ ?_⟩
  · have h₁ : d j z ∈ range (d j) := mem_range_self z
    rw [(hd j).2.1] at h₁ ⊢
    exact isNeatAt_slit h₁.1 h₁.2
  · refine Set.disjoint_left.2 fun p hi hj => hij (Fin.ext ?_)
    have h₁ := congrArg (fun r : ℝ => expand n r) (hi.1.symm.trans hj.1)
    simp only [← shrink_slot, expand_shrink] at h₁
    exact_mod_cast h₁
  · rintro y ⟨k, h₁⟩
    exact ⟨k, eq_slitCircle_one (by rw [h₁]; rfl) (by rw [h₁]; simp)⟩
  · obtain ⟨k, hk⟩ := exists_eq_slitCircle hy hy' hr h
    exact hγ k hk
  · rw [val_slitCircle_one]
    exact ⟨j, by simp⟩
  · simpa [val_slitCircle_one] using eventually_apply_zero_eq j
  · simpa [val_slitCircle_one] using eventually_halfGrad j
  · have hv : Continuous fun y => ((isDefining_discFun n).val y).1 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_fst.comp (isDefining_discFun n).isEmbedding_val.continuous)
    filter_upwards [hv.continuousAt.eventually_lt_const (show _ < (0 : ℝ) by
      dsimp only
      rw [val_slitCircle_one]
      simpa using holeRadius_pos n)] with y hy hy'
    exact (valDeriv_bookFrame_nonpos hy').resolve_right fun h => hy.not_gt h.1.1

end FurtherProofs.KuperbergHennings

end
