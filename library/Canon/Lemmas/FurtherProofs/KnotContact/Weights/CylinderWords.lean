/-
Words of half discs near the cylinder over a chord.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderWindow
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Affine
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Link
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Substitution

/-!
# Words near cylinders

A map that is near the cylinder over a chord between two half circles has on the larger half disc
the word that it has on the smaller one.

## Main results

* `KnotContact.LinkCoordinates.FramedChord.IsOver.exists_carries`
-/

open Set Filter Topology Metric Bornology Quaternion
open scoped Quaternion

noncomputable section

namespace KnotContact

open Compactness LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {L : Set Phase} {R : ℝ}

/-- Distances in an affine coordinate. -/
theorem norm_sub_affine {σ : ℝ} (hσ : 0 < σ) (z : ℂ) (b y : ℝ) :
    ‖z - ((b - y) / σ : ℝ)‖ = ‖y + σ * z - b‖ / σ := by
  have h : y + σ * z - b = σ * (z - ((b - y) / σ : ℝ)) := by
    rw [mul_sub, ← Complex.ofReal_mul, mul_div_cancel₀ _ hσ.ne']
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le, mul_div_cancel_left₀ _ hσ.ne']

/-- Far from the origin a chord is nearly the same about another real point. -/
theorem exists_dist_curve_le (f : S.FramedChord) {η : ℝ} (hη : 0 < η) :
    ∃ Λ : ℝ, ∀ t : ℝ, ∀ z ∈ upperHalf, Λ * |t| < ‖z‖ →
      dist (f.curve (t + z).arg) (f.curve z.arg) ≤ η := by
  have h1 (s : ℝ) : ∃ Λ : ℝ, ∀ z ∈ upperHalf, Λ ≤ ‖z‖ →
      dist (f.curve (s + z).arg) (f.curve z.arg) ≤ η := by
    have h := (f.tendsto_dist_curve (s := s) one_pos).eventually_le_const hη
    rw [← cobounded_eq_cocompact, (hasBasis_cobounded_norm.inf_principal _).eventually_iff] at h
    obtain ⟨Λ, -, h⟩ := h
    exact ⟨Λ, fun z hz hz' => by simpa using h ⟨hz', hz⟩⟩
  obtain ⟨Λ₁, h₁⟩ := h1 1
  obtain ⟨Λ₂, h₂⟩ := h1 (-1)
  refine ⟨max Λ₁ Λ₂, fun t z hz h => ?_⟩
  obtain rfl | ht := eq_or_ne t 0
  · simpa using hη.le
  have ht' := abs_pos.2 ht
  have hz' : ((|t|⁻¹ : ℝ) * z : ℂ) ∈ upperHalf := by
    rw [upperHalf, mem_ofPred_eq, Complex.im_ofReal_mul]
    exact mul_nonneg (inv_pos.2 ht').le hz
  have hn : max Λ₁ Λ₂ ≤ ‖((|t|⁻¹ : ℝ) * z : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, norm_inv, Real.norm_eq_abs, abs_abs, inv_mul_eq_div]
    exact ((lt_div_iff₀ ht').2 h).le
  have key (s : ℝ) (hs : |t| * s = t) :
      (t + z).arg = (s + (|t|⁻¹ : ℝ) * z).arg := by
    rw [← Complex.arg_real_mul (s + _) ht', mul_add, ← Complex.ofReal_mul, hs, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ ht'.ne', Complex.ofReal_one, one_mul]
  rw [← Complex.arg_real_mul z (inv_pos.2 ht')]
  obtain ht | ht := ht.lt_or_gt
  · rw [key (-1) (by rw [abs_of_neg ht]; ring)]
    exact h₂ _ hz' ((le_max_right _ _).trans hn)
  · rw [key 1 (by rw [abs_of_pos ht]; ring)]
    exact h₁ _ hz' ((le_max_left _ _).trans hn)

namespace LinkCoordinates.FramedChord.IsOver

variable {f : S.FramedChord} {c : Chord L}

/-- The covectors of the cylinder over a chord. -/
private theorem map_eq (hf : f.IsOver (stripCylinder (c, false))) {z : ℂ} (hz : z ∈ upperHalf)
    (h0 : z ≠ 0) : ((chordCylinders L).map (c, false) z).2 ≠ 0 ∧
      unitCovector ((chordCylinders L).map (c, false) z) = f.curve z.arg := by
  have h := hf (halfLog z) (by
    rw [halfLog_eq_log hz h0]
    exact ⟨(Complex.arg_nonneg_iff.2 hz).trans_eq (Complex.log_im z).symm,
      (Complex.log_im z).trans_le (Complex.arg_le_pi z)⟩)
  rw [← Complex.log_im, ← halfLog_eq_log hz h0]
  exact h

/-- Near a translate of a cylinder the unit covectors are near those of its chord. -/
theorem dist_le (hf : f.IsOver (stripCylinder (c, false))) {u : ℂ → Phase} {η x r r' : ℝ}
    (h : IsNearTranslate ((chordCylinders L).map (c, false)) η u x r r') (hr : 0 < r) {z : ℂ}
    (hz : z ∈ upperHalf) (h1 : r ≤ ‖z - x‖) (h2 : ‖z - x‖ ≤ r') :
    dist (unitCovector (u z)) (f.curve (z - x).arg) ≤ 2 * η := by
  obtain ⟨s, hs, H⟩ := h
  obtain ⟨h3, h4⟩ := hf.map_eq (z := z - x) (by simpa [upperHalf] using hz)
    (norm_pos_iff.1 (hr.trans_le h1))
  rw [← h4, ← unitCovector_scaleFibre hs ((chordCylinders L).map (c, false) (z - x))]
  exact (dist_unitCovector_le_relDist (smul_ne_zero hs.ne' h3)).trans
    (mul_le_mul_of_nonneg_left (H z hz h1 h2) zero_le_two)

variable {𝒯 : Set Target}

/-- The cylinder over a chord is a disc with one puncture. -/
private theorem isFramedDisc (hL : L ⊆ conormalCone K ∪ fibreCone p)
    (h : IsSetting 𝒯 L R (chordCylinders L)) (hf : f.IsOver (stripCylinder (c, false))) :
    S.IsFramedDisc ((chordCylinders L).map (c, false)) (fun _ : Fin 1 => 0) (fun _ => f) f := by
  have h0 : ∀ z ∈ upperHalf, z ≠ 0 →
      dist (unitCovector ((chordCylinders L).map (c, false) z)) (f.curve z.arg) = 0 :=
    fun z hz h0 => by rw [(hf.map_eq hz h0).2, dist_self]
  obtain ⟨T, -, hT, -⟩ := h.isBoundedCurve (c, false)
  refine ⟨(h.continuousOn_map (c, false)).mono fun z hz => ⟨by simpa using hz.2 0, hz.1⟩,
    fun z hz hx => (hf.map_eq hz (by simpa using hx 0)).1, fun t ht => hL (hT.boundary ⟨?_, ?_⟩),
    tendsto_const_nhds.congr' ?_, fun i => tendsto_const_nhds.congr' ?_⟩
  · simpa using ht 0
  · rw [upperHalf, Complex.frontier_setOfPred_le_im]
    exact Complex.ofReal_im t
  · filter_upwards [mem_inf_of_right (mem_principal_self _), mem_inf_of_left
      (cocompact_le_cofinite (finite_singleton (0 : ℂ)).compl_mem_cofinite)] with z hz hz0
    exact (h0 z hz hz0).symm
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have h1 : z ≠ 0 := by simpa using hz.2
    simpa using (h0 z hz.1 h1).symm

/-- It has no classes. -/
private theorem hasClasses (hf : f.IsOver (stripCylinder (c, false))) :
    S.HasClasses ((chordCylinders L).map (c, false)) (fun _ : Fin 1 => 0) (fun _ => f) f 0 := by
  have key : ∀ θ ∈ Icc 0 Real.pi, ∀ v, S.HasCoordinates (f.curve θ) f.frame v → ∀ x,
      unitCovector x = f.curve θ → S.HasCoordinates x f.frame v := by
    intro θ hθ v hv x hx
    have h1 : unitCovector (f.curve θ) = f.curve θ := by
      simp [unitCovector, f.norm_eq_one θ hθ]
    have h2 : x.1 = (f.curve θ).1 := (Prod.ext_iff.1 hx).1
    rwa [HasCoordinates, h2, hx, ← h1]
  obtain ⟨l, hl, hr⟩ : ∃ l : ℝ → Fin 3 → ℝ, (∀ t < 0, f.left = l t) ∧ ∀ t > 0, f.right = l t :=
    ⟨fun t => if t < 0 then f.left else f.right, fun t ht => (if_pos ht).symm,
      fun t ht => (if_neg ht.not_gt).symm⟩
  refine ⟨fun _ => f.frame, l, continuous_const, fun z hz hx => ?_, .of_forall fun _ => rfl,
    fun _ => .of_forall fun _ => rfl, fun t ht => ?_,
    tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono hl), ?_, fun i => ⟨?_, ?_⟩⟩
  · have h1 : direction ((chordCylinders L).map (c, false) z) = (f.curve z.arg).2 :=
      (Prod.ext_iff.1 (hf.map_eq hz (by simpa using hx 0)).2).2
    rw [h1]
    exact f.ne _ ⟨Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z⟩
  · have ht0 : t ≠ 0 := ht 0
    have h1 := (hf.map_eq (z := t) (Complex.ofReal_im t).ge (Complex.ofReal_ne_zero.2 ht0)).2
    obtain h2 | h2 := ht0.lt_or_gt
    · rw [Complex.arg_ofReal_of_neg h2] at h1
      exact ⟨continuousAt_const.congr ((eventually_lt_nhds h2).mono hl),
        hl t h2 ▸ key _ ⟨Real.pi_pos.le, le_rfl⟩ _ f.left_mem _ h1⟩
    · rw [Complex.arg_ofReal_of_nonneg h2.le] at h1
      exact ⟨continuousAt_const.congr ((eventually_gt_nhds h2).mono hr),
        hr t h2 ▸ key _ ⟨le_rfl, Real.pi_pos.le⟩ _ f.right_mem _ h1⟩
  · simpa [turns_zero] using tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono hr)
  · simpa [turns_zero] using tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall (a := (0 : ℝ)) (s := Iio 0) hl)
  · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall (s := Ioi 0) hr)

/-- **Near the cylinder over a chord** larger half discs have the words of smaller ones. -/
theorem exists_carries (hL : L ⊆ conormalCone K ∪ fibreCone p)
    (h : IsSetting 𝒯 L R (chordCylinders L)) (hf : f.IsOver (stripCylinder (c, false))) :
    ∃ η > 0, ∃ Λ : ℝ, ∀ {W : Type} [Monoid W] (κ : Multiplicative (Fin 3 → ℤ) →* W) {ι : Type}
      (u : ℂ → Phase) (y : ι → ℝ) (e : ι → S.FramedChord) (letter : ι → W) (w : W) (q s m r : ℝ),
      0 < s → Λ * (|q - m| + s) ≤ r → (∀ t : ℝ, (∀ j, t ≠ y j) → u t ∈ L) →
      (∀ j, |y j - m| ≤ r → |y j - q| < s) →
      (∀ z ∈ upperHalf, ‖z - m‖ ≤ r → s ≤ ‖z - q‖ →
        dist (unitCovector (u z)) (f.curve (z - q).arg) ≤ η) →
      S.Carries κ u y e letter q s f w → S.Carries κ u y e letter m r f w := by
  obtain ⟨η, hη, s₀, hs₀, R₀, H⟩ := hf.hasClasses.exists_carries (Subsingleton.strictMono _)
    (hf.isFramedDisc hL h)
  refine ⟨η, hη, max 1 (R₀ / s₀), fun {W} _ κ {ι} u y e letter w q s m r hs hr hu hy hd hw => ?_⟩
  have hσ : 0 < s / s₀ := div_pos hs hs₀
  have hR : s * (R₀ / s₀) + |m - q| ≤ r := by
    rw [abs_sub_comm]
    nlinarith [mul_le_mul_of_nonneg_right (le_max_right 1 (R₀ / s₀)) hs.le,
      le_mul_of_one_le_left (abs_nonneg (q - m)) (le_max_left 1 (R₀ / s₀))]
  rw [← carries_affine (s := q) hσ one_pos] at hw ⊢
  have hw' := H κ (fun z => scaleFibre 1 (u (q + (s / s₀ : ℝ) * z))) (fun j => (y j - q) / (s / s₀))
    e letter (fun _ => s₀) (fun _ => w) ((m - q) / (s / s₀)) (r / (s / s₀))
    (fun _ => ⟨hs₀, le_rfl⟩) ?_ (fun t ht => hL ?_) (fun j hj => ⟨0, ?_⟩) (fun z hz hzm hzs => ?_)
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
    rwa [unitCovector_scaleFibre one_pos, (hf.map_eq hz (norm_pos_iff.1 (hs₀.trans_le hs'))).2]
  · rwa [sub_self, zero_div, div_div_cancel₀ hs.ne'] at hw

end LinkCoordinates.FramedChord.IsOver

end KnotContact
