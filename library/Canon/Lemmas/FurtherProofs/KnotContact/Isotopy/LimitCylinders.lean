/-
The cylinders of cobordisms near the trivial one converge to those of the limit.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Clusters
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.MovingData
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LimitFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearCylinders

/-!
# Cylinders of cobordisms near the trivial one

On the cone of the limit the cylinders over chords of cobordisms near the trivial one tend to the
cylinders over the limits of these chords.

## Main results

* `KnotContact.IsLimitFamily.tendstoCylinder_inl`, `KnotContact.IsLimitFamily.tendstoCylinder_inr`:
  the chords of the lower and of the upper ends.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness

/-- Maps near moved cylinders on short pieces are near translates of their limit. -/
theorem Compactness.exists_isNearTranslate_flowCylinder {x : ℕ → Phase} {x₀ : Phase}
    (h₁ : ∀ n, ‖(x n).2‖ = 1) (h₀ : ‖x₀.2‖ = 1) (hx : Tendsto x atTop (𝓝 x₀)) {A : ℕ → ℝ} {A₀ : ℝ}
    (hA : Tendsto A atTop (𝓝 A₀)) {Φ : ℕ → Phase → Phase} (hΦ₀ : ∀ n y, y.2 ≠ 0 → (Φ n y).2 ≠ 0)
    (hΦ : ∀ B, ∀ η > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ (y y₀ : Phase) (s : ℝ), 0 < s → ‖y₀.1‖ ≤ B →
      ‖y₀.2‖ = 1 → relDist y (scaleFibre s y₀) ≤ δ → relDist (Φ n y) (scaleFibre s y₀) ≤ η)
    {Λ η : ℝ} (hΛ : 1 ≤ Λ) (hη : 0 < η) :
    ∃ η' > 0, ∀ᶠ n in atTop, ∀ (u : ℂ → Phase) (a t : ℝ), 0 < t →
      IsNearTranslate (fun z => Φ n (flowCylinder (x n) (A n) (halfLog z))) η' u a (t / Λ) (Λ * t) →
        IsNearTranslate (fun z => flowCylinder x₀ A₀ (halfLog z)) η u a (t / Λ) (Λ * t) := by
  obtain ⟨ε, hε0, hε1, hεη⟩ : ∃ ε > 0, ε ≤ 1 ∧ 3 * ε ≤ η :=
    ⟨min 1 (η / 3), by positivity, min_le_left _ _, by linarith [min_le_right 1 (η / 3)]⟩
  obtain ⟨δ, hδ, hΦ⟩ := hΦ (‖x₀.1‖ + |A₀|) ε hε0
  have h1 : Tendsto (fun n => ‖(x n).1 - x₀.1‖ + ‖A n • (x n).2 - A₀ • x₀.2‖ +
      (2 * (Real.log Λ * |A n - A₀|) + ‖(x n).2 - x₀.2‖)) atTop (𝓝 0) := by
    have h2 := ((hx.fst_nhds.sub_const x₀.1).norm.add
      ((hA.smul hx.snd_nhds).sub_const (A₀ • x₀.2)).norm).add
        ((((hA.sub_const A₀).abs.const_mul (Real.log Λ)).const_mul 2).add
          (hx.snd_nhds.sub_const x₀.2).norm)
    simpa using h2
  have h2 : Tendsto (fun n => Real.log Λ * |A n - A₀|) atTop (𝓝 0) := by
    simpa using (hA.sub_const A₀).abs.const_mul (Real.log Λ)
  refine ⟨ε, hε0, ?_⟩
  filter_upwards [hΦ, h1.eventually_le_const hδ, h2.eventually_le_const one_pos]
    with n hΦn h1 h2 u a t ht ⟨s, hs, h3⟩
  obtain ⟨s', hs', h4⟩ := exists_relDist_flowCylinder_le (h₁ n) h₀ h2 (Real.log t)
  refine ⟨s * s', mul_pos hs hs', fun z hz hz1 hz2 => ?_⟩
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hz0 : 0 < ‖z - a‖ := (div_pos ht hΛ0).trans_le hz1
  have hza : z - a ∈ upperHalf := by simpa [upperHalf] using hz
  have hne {y : Phase} (hy : ‖y.2‖ = 1) (B : ℝ) (w : ℂ) : (flowCylinder y B w).2 ≠ 0 :=
    smul_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.1 (hy ▸ one_ne_zero))
  have h5 := (h4 (z - a) hza (norm_pos_iff.1 hz0) (by
    rw [abs_le, ← Real.log_div hz0.ne' ht.ne', ← Real.log_inv]
    constructor
    · refine Real.log_le_log (inv_pos.2 hΛ0) ?_
      rwa [le_div_iff₀ ht, inv_mul_eq_div]
    · exact Real.log_le_log (div_pos hz0 ht) ((div_le_iff₀ ht).2 hz2))).trans h1
  set w := halfLog (z - a) with hw
  have hw' : w = Complex.log (z - a) := halfLog_eq_log hza (norm_pos_iff.1 hz0)
  set y₀ := reebFlow (w.im / Real.pi * A₀) x₀ with hy₀
  have h6 : ‖y₀.1‖ ≤ ‖x₀.1‖ + |A₀| := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, h₀, mul_one, norm_mul, Real.norm_eq_abs A₀]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [hw', Complex.log_im, Real.norm_of_nonneg (div_nonneg (Complex.arg_nonneg_iff.2 hza)
      Real.pi_pos.le)]
    exact (div_le_one Real.pi_pos).2 (Complex.arg_le_pi _)
  have h7 : scaleFibre s' (flowCylinder x₀ A₀ w) =
      scaleFibre (s' * Real.exp (A₀ / Real.pi * w.re)) y₀ := by
    simp [flowCylinder, scaleFibre, hy₀, reebFlow, smul_smul]
  rw [h7] at h5
  have h8 := hΦn _ y₀ _ (mul_pos hs' (Real.exp_pos _)) h6 h₀ h5
  rw [← h7, ← relDist_scaleFibre hs, scaleFibre_scaleFibre] at h8
  have h9 := relDist_le (y := scaleFibre s (Φ n (flowCylinder (x n) (A n) w)))
    (z := scaleFibre (s * s') (flowCylinder x₀ A₀ w))
    (smul_ne_zero hs.ne' (hΦ₀ n _ (hne (h₁ n) (A n) w)))
    (smul_ne_zero (mul_pos hs hs').ne' (hne h₀ A₀ w)) (u z)
  have h10 := h3 z hz hz1 hz2
  have h11 := relDist_nonneg (u z) (scaleFibre s (Φ n (flowCylinder (x n) (A n) w)))
  have h12 := relDist_nonneg (scaleFibre s (Φ n (flowCylinder (x n) (A n) w)))
    (scaleFibre (s * s') (flowCylinder x₀ A₀ w))
  nlinarith

variable {K K' : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p p' : ℕ → Space} {p₀ : Space}
  {J J' : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}
  {C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)} {R : ℝ}
  {φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space} {f : ℕ → Phase → ℝ} {κ : ℕ → ℝ}
  {𝒯 : Set Target} {c₀ : LinkChord K₀ p₀}

namespace IsLimitFamily

/-- **The cylinders over the lower chords** converge. -/
theorem tendstoCylinder_inl (hC : IsLimitFamily C K₀ p₀ J₀ φ f κ 𝒯)
    {c : ∀ n, LinkChord (K n) (p n)} (hs : Tendsto (fun n => (c n).start) atTop (𝓝 c₀.start))
    (hl : Tendsto (fun n => (c n).length) atTop (𝓝 c₀.length)) :
    TendstoCylinder (fun n => (cobordismCylinders (C n) (κ n)).pullBack (φ n).symm 1)
      (fun n => .inl (.ofLinkChord (c n), false)) (chordCylinders (conormalCone K₀ ∪ fibreCone p₀))
      (.ofLinkChord c₀, false) where
  near Λ hΛ η hη := exists_isNearTranslate_flowCylinder (fun n => (c n).norm_start) c₀.norm_start
    hs hl (Φ := fun n => cotangentLift (φ n).symm) (fun n y => cotangentLift_snd_ne_zero (φ n).symm)
    (fun B η hη => ⟨η / 2, half_pos hη, by
      simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using eventually_relDist_cotangentLift
        (tendstoSmoothlyOn_symm hC.tendsto_map) B (half_pos hη)⟩) hΛ hη
  action := by
    refine hl.congr fun n => ?_
    exact (one_mul _).symm

/-- **The cylinders over the upper chords** converge. -/
theorem tendstoCylinder_inr (hC : IsLimitFamily C K₀ p₀ J₀ φ f κ 𝒯) (h : IsNearTrivial C R J₀)
    {c : ∀ n, LinkChord (K' n) (p' n)} (hs : Tendsto (fun n => (c n).start) atTop (𝓝 c₀.start))
    (hl : Tendsto (fun n => (c n).length) atTop (𝓝 c₀.length)) :
    TendstoCylinder (fun n => (cobordismCylinders (C n) (κ n)).pullBack (φ n).symm 1)
      (fun n => .inr (.ofLinkChord (c n), false)) (chordCylinders (conormalCone K₀ ∪ fibreCone p₀))
      (.ofLinkChord c₀, false) where
  near Λ hΛ η hη := exists_isNearTranslate_flowCylinder (fun n => (c n).norm_start) c₀.norm_start
    hs hl (Φ := fun n => cotangentLift (φ n).symm ∘ cotangentLift (C n).map.symm)
    (fun n y hy => cotangentLift_snd_ne_zero _ (cotangentLift_snd_ne_zero _ hy))
    (fun B η hη => ⟨η / 4, by positivity, by
      filter_upwards [eventually_relDist_cotangentLift (tendstoSmoothlyOn_symm hC.tendsto_map) B
        (half_pos hη), eventually_relDist_cotangentLift (tendstoSmoothlyOn_symm h.tendsto_map) B
        (by positivity : 0 < η / 4)] with n h1 h2 y y₀ s hs hB hy₀ h3
      refine (h1 _ y₀ s hs hB hy₀ ((h2 y y₀ s hs hB hy₀ h3).trans ?_)).trans ?_ <;> linarith⟩) hΛ hη
  action := by
    simpa [Cylinders.pullBack, cobordismCylinders, Cylinders.sum, chordCylinders,
      Chord.ofLinkChord] using hC.tendsto_factor.mul hl

end IsLimitFamily

end KnotContact

end
