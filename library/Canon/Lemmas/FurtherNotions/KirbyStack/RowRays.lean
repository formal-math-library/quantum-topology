/-
Bands that follow the legs of a row of feet are straight at these feet.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.RowLegs
import Canon.Lemmas.FurtherNotions.KirbyValue.RadialZone

/-!
# The rays on the feet of a row

In the coordinates of a foot the legs of a row of feet are finitely many steep rays.  So bands whose
cores follow these legs are straight at the feet.

## Main definitions

* `FurtherNotions.RelativeHandlebody.footRays`: the rays.

## Main results

* `FurtherNotions.RelativeHandlebody.rowHandle_mem_rowLegs_iff`: the legs of a row are these rays near
  its feet.
* `FurtherNotions.RelativeHandlebody.Region.IsFrame.isRadial_of_row`: bands that follow the legs.
-/

open Set Function Metric Topology Filter Skein EuclideanSpace
open RibbonGraphB (outward)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {r m i n : ℕ} {k : ℕ → ℕ} {z : ℝ} {e top : Bool} {v : Space}

/-- The rays of `n` legs in the coordinates of a foot, in its upper half for `top = true` and in its
lower half for `top = false`. -/
def footRays (n : ℕ) (top : Bool) : Set Space :=
  {v | v 1 = 0 ∧ 0 < outward top * v 2 ∧ ∃ j < n, v 0 = 8 / 3 * offset n j * (outward top * v 2)}

/-- Two places near standard feet are equal only if the feet are and the distances from them are. -/
theorem eq_of_footPlace_add {i j : ℕ} {e c : Bool} {x y : ℝ} (hx : |x| ≤ 1 / 4) (hy : |y| < 3 / 4)
    (h : footPlace i e + x = footPlace j c + y) : i = j ∧ e = c ∧ x = y := by
  rw [abs_le] at hx
  rw [abs_lt] at hy
  rw [footPlace, footPlace] at h
  have h1 : 2 * i + e.toNat < 2 * j + c.toNat + 1 := by
    have : ((2 * i + e.toNat : ℕ) : ℝ) < (2 * j + c.toNat : ℕ) + 1 := by linarith
    exact_mod_cast this
  have h2 : 2 * j + c.toNat < 2 * i + e.toNat + 1 := by
    have : ((2 * j + c.toNat : ℕ) : ℝ) < (2 * i + e.toNat : ℕ) + 1 := by linarith
    exact_mod_cast this
  obtain ⟨rfl, rfl⟩ : i = j ∧ e = c := by
    cases e <;> cases c <;> simp at h1 h2 ⊢ <;> omega
  exact ⟨rfl, rfl, by linarith⟩

/-- The outward sign does not change the absolute value. -/
theorem abs_outward_mul (top : Bool) (x : ℝ) : |outward top * x| = |x| := by
  cases top <;> simp [outward]

/-- A number is positive in the outward direction of one side only. -/
theorem eq_of_outward_mul_pos {top top' : Bool} {x : ℝ} (h : 0 < outward top * x)
    (h' : 0 < outward top' * x) : top = top' := by
  cases top <;> cases top' <;> simp [outward] at h h' ⊢ <;> linarith

/-- The height of a point of a foot above the height of its row. -/
theorem rowHandle_apply_two_sub (r : ℕ) (z : ℝ) (i : ℕ) (e : Bool) (v : Space) :
    rowHandle r z i e v 2 - z = rowLift r i + v 2 / 8 := by
  rw [rowHandle, standardFoot_apply_two]
  ring

/-- The points of a foot up to the norm two are at most one away from the height of the row. -/
theorem abs_rowHandle_sub_le (hv : ‖v‖ ≤ 2) : |rowHandle r z i e v 2 - z| ≤ 1 := by
  have h := abs_le.1 ((PiLp.norm_apply_le v 2).trans hv)
  rw [rowHandle_apply_two_sub, rowLift, abs_le]
  split_ifs <;> constructor <;> linarith

/-- **Near the feet of a row its legs are rays.** -/
theorem rowHandle_mem_rowLegs_iff (hi : i < r + m) (hv : ‖v‖ ≤ 2) :
    rowHandle r z i e v ∈ rowLegs r m k z ↔ ∃ top, v ∈ footRays (legNumber r k i top) top := by
  have hv' := fun j => abs_le.1 ((PiLp.norm_apply_le v j).trans hv)
  have hx : |(if e then -1 else 1) * v 0 / 8| ≤ 1 / 4 := by
    rw [abs_le]
    cases e <;> constructor <;> simp <;> linarith [hv' 0]
  have h1 : rowHandle r z i e v 1 = v 1 / 8 := by cases e <;> rfl
  have hs : ∀ top, spread (outward top * (v 2 / 8)) = outward top * v 2 / 3 := fun top => by
    have h := (le_abs_self _).trans_eq (abs_outward_mul top (v 2 / 8))
    rw [spread_of_le (h.trans (abs_le.2 ⟨by linarith [hv' 2], by linarith [hv' 2]⟩))]
    ring
  rw [mem_rowLegs_iff (abs_rowHandle_sub_le hv), h1, rowHandle_apply_two_sub, rowHandle,
    standardFoot_apply_zero]
  constructor
  · rintro ⟨i', -, c, top, j, hj, h3, h4, h5⟩
    obtain ⟨rfl, rfl, h6⟩ := eq_of_footPlace_add hx (by
      rw [abs_mul, abs_of_pos (spread_pos h4)]
      nlinarith [abs_legPlace_lt c hj, abs_nonneg (legPlace (legNumber r k i' top) c j),
        spread_pos h4, spread_le_one (outward top * (rowLift r i + v 2 / 8 - rowLift r i'))]) h5
    rw [add_sub_cancel_left] at h4 h6
    rw [hs, legPlace] at h6
    refine ⟨top, by linarith, by linarith, j, hj, ?_⟩
    cases e <;> simp at h6 <;> linarith
  · rintro ⟨top, h3, h4, j, hj, h5⟩
    refine ⟨i, hi, e, top, j, hj, by rw [h3, zero_div], ?_, ?_⟩
    · rw [add_sub_cancel_left]
      linarith
    · rw [add_sub_cancel_left, hs, legPlace, h5, footPlace]
      ring

/-- The rays of a foot are steep, and there are finitely many. -/
theorem exists_slopes (n : Bool → ℕ) : ∃ F : Set ℝ, F.Finite ∧
    ∀ v, (∃ top, v ∈ footRays (n top) top) → v 1 = 0 ∧ |v 0| < |v 2| ∧ v 0 / v 2 ∈ F := by
  refine ⟨⋃ top, (fun j => outward top * (8 / 3 * offset (n top) j)) '' Iio (n top),
    finite_iUnion fun top => (finite_Iio _).image _, ?_⟩
  rintro v ⟨top, h1, h2, j, hj, h3⟩
  have h4 : v 2 ≠ 0 := fun h => by simp [h] at h2
  refine ⟨h1, ?_, mem_iUnion.2 ⟨top, j, hj, ?_⟩⟩
  · have h5 := abs_lt.1 (abs_offset_lt hj)
    rw [h3, abs_mul, abs_outward_mul]
    exact mul_lt_of_lt_one_left (abs_pos.2 h4) (abs_lt.2 ⟨by linarith, by linarith⟩)
  · rw [h3, eq_div_iff h4]
    ring

variable {R : Region} {g : Fin n → ℝ × ℝ → R.Front} {φ : AttachingMap} {τ ν : Space}

/-- Cores that run in finitely many rays in the plane of the picture have radial velocities. -/
theorem Region.IsFrame.exists_eq_smul (hg : IsBandGerm (𝓡 3) g) (hφ : φ ∈ R.feet) {F : Set ℝ}
    (hF : F.Finite) (h : ∀ v τ ν, ‖v‖ < 2 → R.IsFrame (φ e) g v τ ν →
      v 1 = 0 ∧ v 2 ≠ 0 ∧ v 0 / v 2 ∈ F) (hv : ‖v‖ < 2) (hf : R.IsFrame (φ e) g v τ ν) :
    ∃ a : ℝ, τ = a • v := by
  obtain ⟨i, s, k, hk, hkg, hks, hτ, hν⟩ := id hf
  obtain ⟨κ, hκ, hκg⟩ := exists_smooth_ball_lift hφ hv (hg.1 i) (q := (s, 0))
    (hks ▸ hkg.self_of_nhds)
  have hc := hκg.self_of_nhds.1
  obtain rfl : fderiv ℝ κ (s, 0) (1, 0) = τ := (hf.unique hg hφ hv
    ⟨i, s, κ, hc, hκg.mono fun _ h => h.2, hκ, rfl, rfl⟩).1.symm
  have hline : Tendsto (fun y : ℝ => (y, (0 : ℝ))) (𝓝 s) (𝓝 (s, 0)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hd : HasDerivAt (fun y => κ (y, 0)) (fderiv ℝ κ (s, 0) (1, 0)) s :=
    HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => ((y, 0) : ℝ × ℝ)) s
      (hc.differentiableAt (by simp)).hasFDerivAt ((hasDerivAt_id s).prodMk (hasDerivAt_const s 0))
  have hdj : ∀ j, HasDerivAt (fun y => κ (y, 0) j) (fderiv ℝ κ (s, 0) (1, 0) j) s := fun j =>
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hd
  have h1 : ∀ᶠ y in 𝓝 s, κ (y, 0) 1 = 0 ∧ κ (y, 0) 2 ≠ 0 ∧ κ (y, 0) 0 / κ (y, 0) 2 ∈ F := by
    filter_upwards [hline.eventually hκg.eventually_nhds, hline.eventually
      (hc.continuousAt.norm.eventually_lt_const (show ‖κ (s, 0)‖ < 2 by rwa [hκ]))] with y h2 h3
    exact h _ _ _ h3 ⟨i, y, κ, h2.self_of_nhds.1, h2.mono fun _ h => h.2, rfl, rfl, rfl⟩
  obtain ⟨hv1, hv2, -⟩ := h v _ _ hv hf
  have h2 : ∀ᶠ y in 𝓝 s, κ (y, 0) 0 / κ (y, 0) 2 ∉ F \ {v 0 / v 2} := by
    refine ((hdj 0).continuousAt.div (hdj 2).continuousAt (by rwa [hκ])).eventually_mem
      ((hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 ?_)
    show κ (s, 0) 0 / κ (s, 0) 2 = v 0 / v 2
    rw [hκ]
  have h3 : (fun y => κ (y, 0)) =ᶠ[𝓝 s] fun y => (κ (y, 0) 2 / v 2) • v := by
    filter_upwards [h1, h2] with y h1 h2
    have h4 : κ (y, 0) 0 / κ (y, 0) 2 = v 0 / v 2 := by
      by_contra h4
      exact h2 ⟨h1.2.2, h4⟩
    rw [div_eq_div_iff h1.2.1 hv2] at h4
    ext j
    fin_cases j
    · show κ (y, 0) 0 = κ (y, 0) 2 / v 2 * v 0
      field_simp
      linarith
    · show κ (y, 0) 1 = κ (y, 0) 2 / v 2 * v 1
      rw [h1.1, hv1, mul_zero]
    · exact (div_mul_cancel₀ _ hv2).symm
  exact ⟨_, hd.unique ((((hdj 2).div_const (v 2)).smul_const v).congr_of_eventuallyEq h3)⟩

/-- **Bands that follow the legs of a row are straight at its feet.** -/
theorem Region.IsFrame.isRadial_of_row (hg : IsBandGerm (𝓡 3) g)
    (h : ∀ p τ ν, R.IsFrame id g p τ ν → |p 2 - z| ≤ 1 →
      p ∈ rowLegs r m k z ∧ ∃ x y : ℝ, 0 < y ∧ ν = x • τ - single 1 y)
    (hφ : φ ∈ R.feet) (hφ' : φ ∈ rowFeet r m z) (hv : ‖v‖ < 2) (hf : R.IsFrame (φ e) g v τ ν) :
    v 1 = 0 ∧ |v 0| < |v 2| ∧ (∃ a : ℝ, τ = a • v) ∧
      ∃ b > (0 : ℝ), ∃ a : ℝ, ν = a • v - single 1 b := by
  obtain ⟨i, hi, rfl⟩ := mem_rowFeet_iff.1 hφ'
  obtain ⟨F, hF, h1⟩ := exists_slopes (legNumber r k i)
  have h2 : ∀ v τ ν, ‖v‖ < 2 → R.IsFrame (rowHandle r z i e) g v τ ν →
      (v 1 = 0 ∧ |v 0| < |v 2| ∧ v 0 / v 2 ∈ F) ∧ ∃ x y : ℝ, 0 < y ∧ ν = x • τ - single 1 y := by
    intro v τ ν hv hf
    obtain ⟨h4, x, y, hy, h5⟩ := h _ _ _ (IsFrame.apply (f := rowHandle r z i e) hf
      (contDiff_standardFoot _ _ e)) (abs_rowHandle_sub_le hv.le)
    refine ⟨h1 v ((rowHandle_mem_rowLegs_iff hi hv.le).1 h4), x, 8 * y, by linarith, ?_⟩
    rw [rowHandle, fderiv_standardFoot] at h5
    refine injective_footLinear e (h5.trans ?_)
    rw [map_sub, map_smul]
    congr 1
    ext l
    fin_cases l <;> simp [footLinear]
  obtain ⟨⟨h3, h4, -⟩, x, y, hy, rfl⟩ := h2 v τ ν hv hf
  obtain ⟨a, rfl⟩ := hf.exists_eq_smul hg hφ hF (fun v τ ν hv hf =>
    have h := (h2 v τ ν hv hf).1
    ⟨h.1, abs_pos.1 ((abs_nonneg _).trans_lt h.2.1), h.2.2⟩) hv
  exact ⟨h3, h4, ⟨a, rfl⟩, y, hy, x * a, by rw [smul_smul]⟩

end FurtherNotions.RelativeHandlebody

end
