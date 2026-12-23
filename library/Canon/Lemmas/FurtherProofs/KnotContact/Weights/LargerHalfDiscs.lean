/-
Words of larger half discs near a framed chord.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.CoordinateMap
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.CylinderWords

/-!
# Larger half discs near a framed chord

A map that is near a framed chord between two half circles has on the larger half disc the word that
it has on the smaller one.  For the cylinders of chords this is in `Weights/CylinderWords`; here the
chord may run in either direction.

## Main result

* `KnotContact.LinkCoordinates.FramedChord.exists_carries_larger`
-/

open Set Filter Topology Metric

noncomputable section

namespace KnotContact.LinkCoordinates.FramedChord

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} (f : S.FramedChord)

private theorem arg_mem {z : ℂ} (hz : z ∈ upperHalf) : z.arg ∈ Icc 0 Real.pi :=
  ⟨Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z⟩

private theorem unitCovector_curve {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    unitCovector (f.curve t) = f.curve t := by
  simp [unitCovector, f.norm_eq_one t ht]

/-- The ends are on the link. -/
private theorem curve_mem {t : ℝ} (ht : t = 0 ∨ t = Real.pi) :
    f.curve t ∈ conormalCone K ∪ fibreCone p := by
  have key {t : ℝ} (ht : t ∈ Icc 0 Real.pi) {v : Fin 3 → ℝ}
      (hv : S.HasCoordinates (f.curve t) f.frame v) : f.curve t ∈ conormalCone K ∪ fibreCone p := by
    have h0 : (f.curve t).2 ≠ 0 := norm_ne_zero_iff.1 (by
      rw [f.norm_eq_one t ht]
      exact one_ne_zero)
    obtain ⟨h, -⟩ | ⟨h, -⟩ := hv
    · exact .inr ⟨h, h0⟩
    · rw [f.unitCovector_curve ht] at h
      exact .inl ⟨h0, v 0, congrArg Prod.fst h, by
        rw [← h]
        exact S.isSeifertNormal.inner_torusPoint _ _⟩
  rcases ht with rfl | rfl
  exacts [key ⟨le_rfl, Real.pi_pos.le⟩ f.right_mem, key ⟨Real.pi_pos.le, le_rfl⟩ f.left_mem]

/-- The argument is continuous on the half plane without the origin. -/
private theorem continuousOn_arg : ContinuousOn Complex.arg (upperHalf \ {0}) := by
  rintro z ⟨hz, h₀⟩
  by_cases h : z ∈ Complex.slitPlane
  · exact (Complex.continuousAt_arg h).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (lt_of_le_of_ne h.1 fun h₁ =>
      h₀ (Complex.ext h₁ h.2)) h.2).mono sdiff_subset

/-- The covectors of a chord make a disc with one puncture. -/
private theorem isFramedDisc :
    S.IsFramedDisc (fun z => f.curve z.arg) (fun _ : Fin 1 => 0) (fun _ => f) f := by
  have h0 {z : ℂ} (hz : z ∈ upperHalf) :
      dist (unitCovector (f.curve z.arg)) (f.curve z.arg) = 0 := by
    rw [f.unitCovector_curve (arg_mem hz), dist_self]
  refine ⟨f.continuousOn.comp (continuousOn_arg.mono fun z hz => ⟨hz.1, by simpa using hz.2 0⟩)
    fun z hz => arg_mem hz.1, fun z hz _ => norm_ne_zero_iff.1 (by
      rw [f.norm_eq_one _ (arg_mem hz)]
      exact one_ne_zero), fun t ht => f.curve_mem ?_, tendsto_const_nhds.congr' ?_,
    fun i => tendsto_const_nhds.congr' ?_⟩
  · obtain h1 | h1 := (ht 0).lt_or_gt
    · exact .inr (Complex.arg_ofReal_of_neg h1)
    · exact .inl (Complex.arg_ofReal_of_nonneg h1.le)
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz using (h0 hz).symm
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simpa using (h0 hz.1).symm

/-- It has no classes. -/
private theorem hasClasses :
    S.HasClasses (fun z => f.curve z.arg) (fun _ : Fin 1 => 0) (fun _ => f) f 0 := by
  obtain ⟨l, hl, hr⟩ : ∃ l : ℝ → Fin 3 → ℝ, (∀ t < 0, f.left = l t) ∧ ∀ t > 0, f.right = l t :=
    ⟨fun t => if t < 0 then f.left else f.right, fun t ht => (if_pos ht).symm,
      fun t ht => (if_neg ht.not_gt).symm⟩
  refine ⟨fun _ => f.frame, l, continuous_const, fun z hz hx => ?_, .of_forall fun _ => rfl,
    fun _ => .of_forall fun _ => rfl, fun t ht => ?_,
    tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono hl), ?_, fun i => ⟨?_, ?_⟩⟩
  · have h1 := congrArg Prod.snd (f.unitCovector_curve (arg_mem hz))
    rw [show direction (f.curve z.arg) = (f.curve z.arg).2 from h1]
    exact f.ne _ (arg_mem hz)
  · obtain h1 | h1 := (ht 0).lt_or_gt
    · simp only [Complex.arg_ofReal_of_neg h1]
      exact ⟨continuousAt_const.congr ((eventually_lt_nhds h1).mono hl), hl t h1 ▸ f.left_mem⟩
    · simp only [Complex.arg_ofReal_of_nonneg h1.le]
      exact ⟨continuousAt_const.congr ((eventually_gt_nhds h1).mono hr), hr t h1 ▸ f.right_mem⟩
  · simpa [turns_zero] using tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono hr)
  · simpa [turns_zero] using tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall (a := (0 : ℝ)) (s := Iio 0) hl)
  · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall (s := Ioi 0) hr)

/-- **Near a framed chord** larger half discs have the words of smaller ones. -/
theorem exists_carries_larger : ∃ η > 0, ∃ Λ : ℝ, ∀ {W : Type} [Monoid W]
    (κ : Multiplicative (Fin 3 → ℤ) →* W) {ι : Type} (u : ℂ → Phase) (y : ι → ℝ)
    (e : ι → S.FramedChord) (letter : ι → W) (w : W) (q s m r : ℝ), 0 < s → Λ * (|q - m| + s) ≤ r →
    (∀ t : ℝ, (∀ j, t ≠ y j) → u t ∈ conormalCone K ∪ fibreCone p) →
    (∀ j, |y j - m| ≤ r → |y j - q| < s) →
    (∀ z ∈ upperHalf, ‖z - m‖ ≤ r → s ≤ ‖z - q‖ →
      dist (unitCovector (u z)) (f.curve (z - q).arg) ≤ η) →
    S.Carries κ u y e letter q s f w → S.Carries κ u y e letter m r f w := by
  obtain ⟨η, hη, s₀, hs₀, R₀, H⟩ := f.hasClasses.exists_carries (Subsingleton.strictMono _)
    f.isFramedDisc
  refine ⟨η, hη, max 1 (R₀ / s₀), fun {W} _ κ {ι} u y e letter w q s m r hs hr hu hy hd hw => ?_⟩
  have hσ : 0 < s / s₀ := div_pos hs hs₀
  have hR : s * (R₀ / s₀) + |m - q| ≤ r := by
    rw [abs_sub_comm]
    nlinarith [mul_le_mul_of_nonneg_right (le_max_right 1 (R₀ / s₀)) hs.le,
      le_mul_of_one_le_left (abs_nonneg (q - m)) (le_max_left 1 (R₀ / s₀))]
  rw [← carries_affine (s := q) hσ one_pos] at hw ⊢
  have hw' := H κ (fun z => scaleFibre 1 (u (q + (s / s₀ : ℝ) * z))) (fun j => (y j - q) / (s / s₀))
    e letter (fun _ => s₀) (fun _ => w) ((m - q) / (s / s₀)) (r / (s / s₀))
    (fun _ => ⟨hs₀, le_rfl⟩) ?_ (fun t ht => ?_) (fun j hj => ⟨0, ?_⟩) (fun z hz hzm hzs => ?_)
    fun i => ?_
  · simpa [arcWord] using hw'
  · rw [abs_div, abs_of_pos hσ, ← le_sub_iff_add_le', ← sub_div, le_div_iff₀ hσ]
    linarith [mul_div_left_comm R₀ s s₀]
  · have h1 := hu (q + s / s₀ * t) fun j hj => ht j (by
      rw [← hj, add_sub_cancel_left, mul_div_cancel_left₀ _ hσ.ne'])
    simpa [scaleFibre] using h1
  · rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hσ,
      div_le_div_iff_of_pos_right hσ] at hj
    rw [sub_zero, abs_div, abs_of_pos hσ, div_lt_iff₀ hσ, mul_div_cancel₀ _ hs₀.ne']
    exact hy j hj
  · have hs' : s₀ ≤ ‖z‖ := by simpa using hzs 0
    rw [norm_sub_affine hσ, div_le_div_iff_of_pos_right hσ] at hzm
    have h1 := hd (q + (s / s₀ : ℝ) * z) ((mul_nonneg hσ.le hz).trans_eq (by simp)) hzm (by
      rwa [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le,
        div_mul_eq_mul_div, le_div_iff₀ hs₀, mul_le_mul_iff_right₀ hs])
    rw [add_sub_cancel_left, Complex.arg_real_mul _ hσ] at h1
    rwa [unitCovector_scaleFibre one_pos, f.unitCovector_curve (arg_mem hz)]
  · rwa [sub_self, zero_div, div_div_cancel₀ hs.ne'] at hw

end KnotContact.LinkCoordinates.FramedChord

end
