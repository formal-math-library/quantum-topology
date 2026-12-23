/-
The links that have a sweep-around loop.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Sweep
import Canon.Lemmas.FoamCategories.Sweep.MovingArc
import Canon.Lemmas.FoamCategories.Sweep.Turning
import Canon.Lemmas.FoamCategories.SweepClosingArc
import Canon.Lemmas.Knot.Reparametrization
import Canon.Lemmas.TangleSkeleton.CircleLink
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The links that have a sweep-around loop

A sweep-around loop drags an unknotted arc of a link once across the whole sphere that bounds a
ball.  Such a loop exists whenever all of the link but this arc lies in the ball: the middle of the
arc is pushed past the point at infinity, turned once around it and brought back.

## Main results

* `FoamCat.exists_isSweepAround_iff`: the links with a sweep-around loop.
-/

open Knot Metric Set Real FloerLinks.SphereLoops
open FoamCat.SweepAround.Witnesses (angle)
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FoamCat

namespace SweepExists

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L : Link (𝓡 3) E₃ n} {i : Fin n} {a b : ℝ}

/-- The piece of the arc around its outermost point. -/
theorem exists_isWindow (hab : a < b) (hper : b < a + 2 * π) (hout : ∀ θ ∈ Ioo a b, 1 < ‖L i θ‖)
    (hoff : ∀ j θ, OffArc i a b j θ → ‖L j θ‖ ≤ 1) :
    ∃ (B : OrthonormalBasis (Fin 3) ℝ E₃) (θ₀ r δ D η : ℝ), IsWindow (L i) a b B θ₀ r δ D η ∧
      ∀ θ ∈ Icc (θ₀ - r) (θ₀ + r), ⟪B 2, L i θ⟫ * deriv (fun s => ‖L i s‖ ^ 2) θ <
        (‖L i θ‖ ^ 2 - 1) * ⟪B 2, deriv (L i) θ⟫ := by
  obtain ⟨B, θ₀, r, M, hr, hM, htop, hsub, hle, hder⟩ := exists_top hab hper hout hoff
  obtain ⟨κ, hκ, hap⟩ := exists_apart hab hper hout (B.norm_eq_one 0) hr hM htop hsub hle
  have hm : 0 < M ^ 2 - 1 := by nlinarith
  have hD : 0 < 2 * M / (M ^ 2 - 1) := by positivity
  have hw : ∀ θ ∈ Ioo a b, 0 < ‖L i θ‖ ^ 2 - 1 := fun θ hθ => by nlinarith [hout θ hθ]
  have hLc : Continuous (L i) := (L.contDiff i).continuous
  have hθ₀ : θ₀ ∈ Ioo a b := hsub ⟨by linarith, by linarith⟩
  have hc : ContinuousOn (fun θ => inward (L i θ)) (Ioo a b) :=
    (continuousOn_const.div (by fun_prop) fun θ hθ => (hw θ hθ).ne').smul hLc.continuousOn
  have htop' : inward (L i θ₀) = (2 * M / (M ^ 2 - 1)) • B 0 := by
    rw [inward, htop, norm_smul, B.norm_eq_one, mul_one, norm_of_nonneg (by linarith), smul_smul]
    congr 1
    ring
  set η := min (κ / 6) (2 * M / (M ^ 2 - 1) / 4) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨ρ, hρ, hnear⟩ := Metric.continuousAt_iff.1
    (hc.continuousAt (isOpen_Ioo.mem_nhds hθ₀)) η hη0
  have hmin : 0 < min r ρ := lt_min hr hρ
  refine ⟨B, θ₀, r, min r ρ / 8, 2 * M / (M ^ 2 - 1), η, ⟨by positivity, ?_, hη0, ?_, hsub, htop',
    fun θ hθ => norm_inward_le (hout θ hθ) (hle θ hθ), fun θ hθ θ' hθ' e => ?_, hc, ?_,
    fun θ hθ => ?_, fun θ hθ hθ' => ?_⟩, hder⟩
  · linarith [min_le_left r ρ]
  · linarith [min_le_right (κ / 6) (2 * M / (M ^ 2 - 1) / 4)]
  · exact SweepAround.Witnesses.injOn_of_lt L i hper (Ioo_subset_Icc_self hθ)
      (Ioo_subset_Icc_self hθ') (injOn_inward (hout θ hθ) (hout θ' hθ') e)
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_const.inner (hc.mono hsub))
      fun θ hθ => ?_
    rw [interior_Icc] at hθ
    have hθ' := Ioo_subset_Icc_self hθ
    have h0 := hw θ (hsub hθ')
    have hxd : HasDerivAt (L i) (deriv (L i) θ) θ :=
      ((L.contDiff i).differentiable (by simp) θ).hasDerivAt
    have hwd : HasDerivAt (fun s => ‖L i s‖ ^ 2 - 1) (deriv (fun s => ‖L i s‖ ^ 2) θ) θ :=
      ((((L.contDiff i).norm_sq ℝ).differentiable (by simp) θ).hasDerivAt).sub_const 1
    have hbd : HasDerivAt (fun s => ⟪B 2, L i s⟫) ⟪B 2, deriv (L i) θ⟫ θ := by
      simpa using (hasDerivAt_const θ (B 2)).inner ℝ hxd
    have e : (fun s => ⟪B 2, inward (L i s)⟫) =
        fun s => 2 * (⟪B 2, L i s⟫ / (‖L i s‖ ^ 2 - 1)) := funext fun s => by
      rw [inward, real_inner_smul_right]
      ring
    have hq : HasDerivAt (fun s => 2 * (⟪B 2, L i s⟫ / (‖L i s‖ ^ 2 - 1))) _ θ :=
      (hbd.div hwd h0.ne').const_mul 2
    rw [e, hq.deriv]
    have := hder θ hθ'
    refine mul_pos two_pos (div_pos ?_ (by positivity))
    linarith
  · have : dist θ θ₀ < ρ := by
      rw [dist_eq_norm, Real.norm_eq_abs]
      have h1 := min_le_right r ρ
      exact abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have h2 := hnear this
    rw [htop', dist_eq_norm] at h2
    exact h2.le
  · have := hap θ hθ hθ'
    linarith [min_le_left (κ / 6) (2 * M / (M ^ 2 - 1) / 4)]

/-- **An arc outside the unit ball, turned once around the point at infinity.** -/
theorem exists_turning (hab : a < b) (hper : b < a + 2 * π) (hout : ∀ θ ∈ Ioo a b, 1 < ‖L i θ‖)
    (hoff : ∀ j θ, OffArc i a b j θ → ‖L j θ‖ ≤ 1) :
    ∃ (B : OrthonormalBasis (Fin 3) ℝ E₃) (θ₀ r δ D η : ℝ) (Q : ℝ → Link (𝓡 3) E₃ n),
      IsWindow (L i) a b B θ₀ r δ D η ∧ Link.IsLinkFamily Q ∧
      (∀ t j θ, OffArc i a b j θ → Q t j θ = L j θ) ∧
      (∀ t, ∀ θ ∈ Ioo a b, 1 < ‖Q t i θ‖ ∧ ∃ l > (0 : ℝ), Q t i θ = l • arcAt (L i) B θ₀ δ D t θ) ∧
      ∀ t, t ≤ 1 / 8 ∨ 7 / 8 ≤ t → Q t = L := by
  obtain ⟨B, θ₀, r, δ, D, η, h, hder⟩ := exists_isWindow hab hper hout hoff
  have hw : ∀ θ ∈ Ioo a b, 0 < ‖L i θ‖ ^ 2 - 1 := fun θ hθ => by nlinarith [hout θ hθ]
  have hLs : ContDiff ℝ ∞ (L i) := L.contDiff i
  set y : ℝ × ℝ → E₃ := fun z => (2 : ℝ) • L i z.2 + push z.1 •
    (flat ((z.2 - θ₀) / δ) • (((‖L i z.2‖ ^ 2 - 1) * D) • B 0 - (2 : ℝ) • L i z.2 +
      (2 * ⟪B 2, L i z.2⟫) • B 2) + (peak ((z.2 - θ₀) / δ) * (‖L i z.2‖ ^ 2 - 1) * D / 2) •
      ((cos (angle z.1) - 2) • B 0 + sin (angle z.1) • B 1)) with hy
  have hys : ContDiff ℝ ∞ y := by
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => L i z.2 := hLs.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ => ‖L i z.2‖ ^ 2 := h1.norm_sq ℝ
    have h3 : ContDiff ℝ ∞ fun z : ℝ × ℝ => angle z.1 :=
      SweepAround.Witnesses.contDiff_angle.comp contDiff_fst
    have h4 : ContDiff ℝ ∞ fun z : ℝ × ℝ => push z.1 := contDiff_push.comp contDiff_fst
    have h5 : ContDiff ℝ ∞ fun z : ℝ × ℝ => flat ((z.2 - θ₀) / δ) :=
      contDiff_flat.comp ((contDiff_snd.sub contDiff_const).div_const δ)
    have h6 : ContDiff ℝ ∞ fun z : ℝ × ℝ => peak ((z.2 - θ₀) / δ) :=
      contDiff_peak.comp ((contDiff_snd.sub contDiff_const).div_const δ)
    have h7 : ContDiff ℝ ∞ fun z : ℝ × ℝ => ⟪B 2, L i z.2⟫ := contDiff_const.inner ℝ h1
    fun_prop
  have hyarc : ∀ t, ∀ θ ∈ Ioo a b,
      y (t, θ) = (‖L i θ‖ ^ 2 - 1) • arcAt (L i) B θ₀ δ D t θ := fun t θ hθ => by
    have e1 : (2 : ℝ) • L i θ = (‖L i θ‖ ^ 2 - 1) • inward (L i θ) := by
      rw [inward, smul_smul, mul_div_cancel₀ _ (hw θ hθ).ne']
    have e2 : 2 * ⟪B 2, L i θ⟫ = (‖L i θ‖ ^ 2 - 1) * ⟪B 2, inward (L i θ)⟫ := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, e1]
    simp only [hy]
    rw [e1, e2, arcAt, moved]
    module
  have hrest : ∀ t θ, θ ∉ Icc (θ₀ - 4 * δ) (θ₀ + 4 * δ) → y (t, θ) = (2 : ℝ) • L i θ :=
    fun t θ hθ => by
      have h4 := h.four_le_abs hθ
      simp [hy, flat_of_four_le h4, peak_of_two_le (by linarith : 2 ≤ |(θ - θ₀) / δ|)]
  have hb2 : ∀ t θ, ⟪B 2, y (t, θ)⟫ = 2 * ⟪B 2, L i θ⟫ := fun t θ => by
    simp [hy, inner_add_right, inner_sub_right, inner_smul_right]
  have hsub : Icc (θ₀ - 4 * δ) (θ₀ + 4 * δ) ⊆ Icc (θ₀ - r) (θ₀ + r) :=
    Icc_subset_Icc (by linarith [h.le_r]) (by linarith [h.le_r])
  have h4 := h.δ_pos
  obtain ⟨Q, hQ, hQoff, hQarc, hQL⟩ := exists_arcFamily (y := y)
    (h.sub (hsub ⟨le_rfl, by linarith⟩)).1 (by linarith) (h.sub (hsub ⟨by linarith, le_rfl⟩)).2
    hper hout hoff hys hrest
    (fun t θ hθ => by
      rw [hyarc t θ hθ]
      exact smul_ne_zero (hw θ hθ).ne' (h.arcAt_ne_zero t hθ))
    (fun t θ hθ θ' hθ' e => by
      rw [hyarc t θ hθ, hyarc t θ' hθ', smul_smul, smul_smul, mul_comm] at e
      exact h.injOn t hθ hθ' (smul_right_injective _ (mul_pos (hw θ hθ) (hw θ' hθ')).ne' e))
    (fun t θ hθ => ⟨B 2, by
      have hyd : HasDerivAt (fun s => y (t, s)) (deriv (fun s => y (t, s)) θ) θ :=
        ((hys.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) θ).hasDerivAt
      have h1 := (hasDerivAt_const θ (B 2)).inner ℝ hyd
      have h2 := ((hasDerivAt_const θ (B 2)).inner ℝ
        ((hLs.differentiable (by simp) θ).hasDerivAt)).const_mul 2
      simp only [hb2] at h1
      have e := h1.unique h2
      simp only [inner_zero_left, add_zero] at e
      rw [hb2, e]
      have := hder θ (hsub hθ)
      exact (by linarith : _ < _).ne⟩)
  refine ⟨B, θ₀, r, δ, D, η, Q, h, hQ, hQoff, fun t θ hθ => ?_, fun t ht => hQL t fun θ _ => ?_⟩
  · obtain ⟨l, hl, e1, e2⟩ := hQarc t θ hθ
    refine ⟨?_, l * (‖L i θ‖ ^ 2 - 1), mul_pos hl (hw θ hθ), by rw [e1, hyarc t θ hθ, smul_smul]⟩
    have := mul_pos (mul_pos two_pos hl) (hw θ hθ)
    nlinarith [norm_nonneg (Q t i θ)]
  · simp [hy, push_eq_zero ht]

/-- **The sweep around the unit ball.**  The turned arc passes every direction, and each direction
of some open part once. -/
theorem exists_sweep (hab : a < b) (hper : b < a + 2 * π) (hout : ∀ θ ∈ Ioo a b, 1 < ‖L i θ‖)
    (hoff : ∀ j θ, OffArc i a b j θ → ‖L j θ‖ ≤ 1) :
    ∃ Q : ℝ → Link (𝓡 3) E₃ n, Link.IsLinkFamily Q ∧
      (∀ t j θ, OffArc i a b j θ → Q t j θ = L j θ) ∧ (∀ t, ∀ θ ∈ Ioo a b, 1 < ‖Q t i θ‖) ∧
      (∀ t, t ≤ 1 / 8 ∨ 7 / 8 ≤ t → Q t = L) ∧
      (∀ u ≠ 0, ∃ t ∈ Ico (0 : ℝ) 1, ∃ θ ∈ Ioo a b, ∃ l > (0 : ℝ), Q t i θ = l • u) ∧
      ∃ V : Set E₃, IsOpen V ∧ (∃ u ≠ 0, ∀ l > (0 : ℝ), l • u ∈ V) ∧
        ∀ u ∈ V, ∃! p : ℝ × ℝ, p.1 ∈ Ico 0 1 ∧ p.2 ∈ Ioo a b ∧ ∃ l > (0 : ℝ),
          Q p.1 i p.2 = l • u := by
  obtain ⟨B, θ₀, r, δ, D, η, Q, h, hQ, hQoff, hQarc, hQL⟩ := exists_turning hab hper hout hoff
  have hray : ∀ t, ∀ θ ∈ Ioo a b, ∀ u,
      (∃ l > (0 : ℝ), Q t i θ = l • u) ↔ ∃ l > (0 : ℝ), arcAt (L i) B θ₀ δ D t θ = l • u :=
    fun t θ hθ u => by
      obtain ⟨k, hk, e⟩ := (hQarc t θ hθ).2
      rw [e]
      constructor
      · rintro ⟨l, hl, e'⟩
        exact ⟨k⁻¹ * l, by positivity, by rw [mul_smul, ← e', inv_smul_smul₀ hk.ne']⟩
      · rintro ⟨l, hl, e'⟩
        exact ⟨k * l, by positivity, by rw [e', smul_smul]⟩
  have hpass : ∀ u ≠ 0, ∃ t ∈ Ico (0 : ℝ) 1, ∃ θ ∈ Ioo a b, ∃ l > (0 : ℝ), Q t i θ = l • u :=
    fun u hu => by
      obtain ⟨t, ht, θ, hθ, hl⟩ := h.exists_eq_smul hu
      exact ⟨t, ht, θ, hθ, (hray t θ hθ u).2 hl⟩
  refine ⟨Q, hQ, hQoff, fun t θ hθ => (hQarc t θ hθ).1, hQL, hpass, ?_⟩
  have hLc : Continuous (L i) := (L.contDiff i).continuous
  have h0 : ∀ θ ∈ Icc a b, L i θ ≠ 0 := fun θ hθ => by
    have : closure (Ioo a b) ⊆ {θ | 1 ≤ ‖L i θ‖} :=
      closure_minimal (fun θ hθ => (hout θ hθ).le) (isClosed_le continuous_const hLc.norm)
    rw [closure_Ioo hab.ne] at this
    exact norm_pos_iff.1 (zero_lt_one.trans_le (this hθ))
  set K : Set E₃ := (fun θ => ‖L i θ‖⁻¹ • L i θ) '' Icc a b with hK
  have hKc : IsClosed K := (isCompact_Icc.image_of_continuousOn
    ((hLc.norm.continuousOn.inv₀ fun θ hθ => norm_ne_zero_iff.2 (h0 θ hθ)).smul
      hLc.continuousOn)).isClosed
  have hside : IsOpen {u : E₃ | ⟪B 0, u⟫ < 0} := isOpen_lt (by fun_prop) continuous_const
  have hne : ∀ {u : E₃}, ⟪B 0, u⟫ < 0 → u ≠ 0 := fun {u} hu e => by simp [e] at hu
  refine ⟨{u | ⟪B 0, u⟫ < 0} ∩ (fun u => ‖u‖⁻¹ • u) ⁻¹' Kᶜ,
    ContinuousOn.isOpen_inter_preimage ((continuousOn_id.norm.inv₀ fun u hu =>
      norm_ne_zero_iff.2 (hne hu)).smul continuousOn_id) hside hKc.isOpen_compl, ?_, fun u hu => ?_⟩
  · have hF : ContDiff ℝ 1 fun z : ℝ × ℝ => z.1 • L i z.2 :=
      contDiff_fst.smul (((L.contDiff i).of_le (by simp)).comp contDiff_snd)
    obtain ⟨u, hu, hu0⟩ := (hF.dense_compl_range_of_finrank_lt_finrank (by simp)).exists_mem_open
      hside ⟨-B 0, by simp⟩
    refine ⟨u, hne hu0, fun l hl => ⟨?_, ?_⟩⟩
    · rw [mem_ofPred_eq, real_inner_smul_right]
      exact mul_neg_of_pos_of_neg hl hu0
    · rintro ⟨θ, -, e⟩
      have hn : ‖l • u‖ ≠ 0 := norm_ne_zero_iff.2 (smul_ne_zero hl.ne' (hne hu0))
      refine hu ⟨(l⁻¹ * ‖l • u‖ * ‖L i θ‖⁻¹, θ), ?_⟩
      simp only at e ⊢
      rw [mul_smul, e, mul_smul, smul_inv_smul₀ hn, inv_smul_smul₀ hl.ne']
  · obtain ⟨t, ht, θ, hθ, hl⟩ := hpass u (hne hu.1)
    refine ⟨(t, θ), ⟨ht, hθ, hl⟩, fun p ⟨hp1, hp2, hp3⟩ => ?_⟩
    obtain ⟨l, hl, e⟩ := (hray _ _ hθ u).1 hl
    obtain ⟨l', hl', e'⟩ := (hray _ _ hp2 u).1 hp3
    obtain ⟨e1, e2⟩ := h.eq_of_eq_smul hu.1 (fun θ hθ k hk e => hu.2 ⟨θ, Ioo_subset_Icc_self hθ,
      SameRay.inv_norm_smul_eq (h0 θ (Ioo_subset_Icc_self hθ)) (hne hu.1) (Or.inr (Or.inr
        ⟨2 / (‖L i θ‖ ^ 2 - 1), k, div_pos two_pos (by nlinarith [hout θ hθ]), hk, e⟩))⟩)
      hp2 hθ hl' hl e' e
    exact Prod.ext e1 e2

end SweepExists

/-- **The links with a sweep-around loop.**  They are the links all of which but one unknotted arc
lies in the ball. -/
theorem exists_isSweepAround_iff {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {c : EuclideanSpace ℝ (Fin 3)} {R : ℝ} :
    (∃ f : Link.Isotopy L L, IsSweepAround c R f) ↔ 0 < R ∧ ∃ (i : Fin n) (a b : ℝ), a < b ∧
      InjOn (L i) (Icc a b) ∧ IsUnknottedOutside c R (L i '' Icc a b) ∧
      (∀ θ ∈ Ioo a b, R < dist (L i θ) c) ∧
      ∀ j θ, L j θ ∉ L i '' Ioo a b → dist (L j θ) c ≤ R := by
  constructor
  · rintro ⟨f, hR, h1, i, a, b, hab, hinj, hun, hout, hin, -, -⟩
    exact ⟨hR, i, a, b, hab, hinj, hun, fun θ hθ => h1 ▸ hout 1 θ hθ, fun j θ h => (hin j θ h).1⟩
  rintro ⟨hR, i, a, b, hab, hinj, hun, hout, hin⟩
  have hper : b < a + 2 * π := by
    by_contra! hle
    have := hinj ⟨by linarith [two_pi_pos], hle⟩ ⟨le_rfl, hab.le⟩ (L.periodic i a)
    linarith [two_pi_pos]
  set K := L.homothety R⁻¹ (inv_ne_zero hR.ne') (-(R⁻¹ • c)) with hK
  have hKe : ∀ j θ, K j θ = R⁻¹ • (L j θ - c) := fun j θ => by
    rw [hK, Link.homothety_apply]
    module
  have hKn : ∀ j θ, ‖K j θ‖ = dist (L j θ) c / R := fun j θ => by
    rw [hKe, norm_smul, norm_inv, norm_of_nonneg hR.le, dist_eq_norm, inv_mul_eq_div]
  obtain ⟨Q, hQ, hQoff, hQout, hQL, hpass, V, hV, ⟨u₀, hu₀, hu₀V⟩, honce⟩ :=
    SweepExists.exists_sweep (L := K) (i := i) hab hper
      (fun θ hθ => by rw [hKn, one_lt_div hR]; exact hout θ hθ)
      fun j θ h => by rw [hKn, div_le_one hR]; exact hin j θ (h.notMem_image (L := L))
  have hback : ∀ {t}, Q t = K → (Q t).homothety R hR.ne' c = L := fun {t} e =>
    Link.ext fun j θ => by
      rw [Link.homothety_apply, e, hKe, smul_inv_smul₀ hR.ne', sub_add_cancel]
  have h1 : (Q 1).homothety R hR.ne' c = L := hback (hQL 1 (Or.inr (by norm_num)))
  let f : Link.Isotopy L L :=
    { toFun := fun t => (Q t).homothety R hR.ne' c
      contMDiff' := fun j => Link.contMDiff_prod_iff_contDiff.2
        (((Link.contMDiff_prod_iff_contDiff.1 (hQ j)).const_smul R).add contDiff_const)
      start' := ⟨1 / 8, by norm_num, fun t ht => hback (hQL t (Or.inl ht.le))⟩
      finish' := ⟨1 / 8, by norm_num, fun t ht =>
        (hback (hQL t (Or.inr (by linarith)))).trans h1.symm⟩
      isReparametrization' := by
        rw [h1]
        exact Link.IsReparametrization.refl L }
  have hf : ∀ t j θ, f.toFun t j θ = R • Q t j θ + c := fun t j θ => rfl
  have hfd : ∀ t, ∀ θ ∈ Ioo a b, R < dist (f.toFun t i θ) c := fun t θ hθ => by
    rw [hf, dist_eq_norm, add_sub_cancel_right, norm_smul, norm_of_nonneg hR.le]
    exact lt_mul_of_one_lt_right hR (hQout t θ hθ)
  have hrad : ∀ t, ∀ θ ∈ Ioo a b, ∀ u ∈ sphere c R, radialPoint c R (f.toFun t i θ) = u ↔
      ∃ l > (0 : ℝ), Q t i θ = l • (u - c) := fun t θ hθ u hu => by
    rw [radialPoint_eq_iff hR (hfd t θ hθ) hu, hf, add_sub_cancel_right]
    constructor
    · rintro ⟨l, hl, e⟩
      exact ⟨R⁻¹ * l, by positivity, by rw [mul_smul, ← e, inv_smul_smul₀ hR.ne']⟩
    · rintro ⟨l, hl, e⟩
      exact ⟨R * l, by positivity, by rw [e, smul_smul]⟩
  refine ⟨f, hR, h1, i, a, b, hab, hinj, hun, hfd, fun j θ h => ⟨hin j θ h, fun t => ?_⟩,
    fun u hu _ _ => ?_, (fun u => u - c) ⁻¹' V, hV.preimage (by fun_prop), ?_, fun u hu => ?_⟩
  · have hstay : ∀ θ, OffArc i a b j θ → f.toFun t j θ = L j θ := fun θ h => by
      rw [hf, hQoff t j θ h, hKe, smul_inv_smul₀ hR.ne', sub_add_cancel]
    rcases eq_or_ne j i with rfl | hj
    · obtain ⟨k, hk⟩ := exists_param a b θ
      have e := (L.periodic j).int_mul k θ
      rcases hk with hk | hk
      · exact absurd ⟨_, hk, e⟩ h
      · rw [← e, ← hstay _ (Or.inr hk), ((f.toFun t).periodic j).int_mul k θ]
    · exact hstay θ (Or.inl hj)
  · obtain ⟨t, ht, θ, hθ, hl⟩ := hpass (u - c) (sub_ne_zero.2 (ne_of_mem_sphere hu hR.ne'))
    exact ⟨t, ht, θ, hθ, (hrad t θ hθ u hu).2 hl⟩
  · have := norm_pos_iff.2 hu₀
    refine ⟨c + (R / ‖u₀‖) • u₀, ?_, ?_⟩
    · rw [mem_preimage, add_sub_cancel_left]
      exact hu₀V _ (by positivity)
    · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ this.ne']
  · refine (existsUnique_congr fun p => ?_).1 (honce (u - c) hu.1)
    exact and_congr_right fun _ => and_congr_right fun h => (hrad _ _ h u hu.2).symm

end FoamCat

end
