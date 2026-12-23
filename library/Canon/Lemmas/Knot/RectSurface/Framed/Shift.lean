/-
Sideways moves next to a jog.
-/
import Canon.Lemmas.Knot.RectSurface.Framed.JogCurve

/-!
# Sideways moves next to a jog

A jog needs the curve after it, or before it, to move sideways by one step; the move is undone on
the neighbouring horizontal interval, in a zone where the normal field crosses the line and away
from the windows (`exists_shift_after`, `exists_shift_before`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel.Framing

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {k : ℕ} {r : Rail}
  {c ν : ℝ → EuclideanSpace ℝ (Fin 3)} {q : ℤ} {s L h φ₀ : ℝ} {Φ : ℝ → ℝ}

/-- A sideways move that may accompany a jog of the circle `k`, in either direction. -/
structure IsShift (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) (k : ℕ) (r : Rail)
    (c ν : ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℤ) (s L φ₀ : ℝ) (Φ : ℝ → ℝ) : Prop where
  eventually : ∀ᶠ w in 𝓝 (0 : ℝ), IsJogShift r c q s L w φ₀ Φ
  bound : ∀ θ, |Φ θ| ≤ 1
  window : ∀ θ, InWindow g a δ k θ → Φ θ = 0 ∧ deriv Φ θ = 0
  zone : ∀ θ, deriv Φ θ ≠ 0 → (∃ n : ℤ, θ + n * (2 * π) ∈ Ioo (s + L) (s + 2 * L)) ∨
    ∃ i, θ ∈ Ioo (r.τ (2 * i + 1)) (r.τ (2 * i + 2)) ∧ ν θ 1 ≠ 0

theorem periodic_deriv_real {f : ℝ → ℝ} {p : ℝ} (hf : Periodic f p) : Periodic (deriv f) p :=
  fun θ => by rw [← deriv_comp_add_const, funext hf]

theorem Ioo_horI_shift (hr : r.IsRailOf c) {i : ℤ} {θ : ℝ}
    (hθ : θ ∈ Ioo (r.τ (2 * i + 1)) (r.τ (2 * i + 2))) (n : ℤ) :
    θ + n * (2 * π) ∈
      Ioo (r.τ (2 * (i + n * r.m) + 1)) (r.τ (2 * (i + n * r.m) + 2)) := by
  have e1 := hr.period_int (2 * i + 1) n
  have e2 := hr.period_int (2 * i + 2) n
  rw [show 2 * i + 1 + n * (2 * r.m) = 2 * (i + n * r.m) + 1 by ring] at e1
  rw [show 2 * i + 2 + n * (2 * r.m) = 2 * (i + n * r.m) + 2 by ring] at e2
  exact ⟨by rw [e1]; linarith [hθ.1], by rw [e2]; linarith [hθ.2]⟩

theorem deriv_periodicPatch_ne_zero {G : ℝ → ℝ} {b e e' θ : ℝ} (hbe : b < e)
    (he : e' < b + 2 * π) (hG : ContDiff ℝ ∞ G) (h0 : ∀ x, x ∉ Ioo e e' → G x = 0)
    (h : deriv (periodicPatch b G) θ ≠ 0) :
    ∃ n : ℤ, θ + n * (2 * π) ∈ Icc e e' ∧ deriv G (θ + n * (2 * π)) ≠ 0 := by
  refine ⟨-toIcoDiv Real.two_pi_pos b θ, ?_⟩
  have hm := toIcoMod_mem_Ico Real.two_pi_pos b θ
  rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos b θ, zsmul_eq_mul] at hm
  push_cast
  rw [neg_mul, ← sub_eq_add_neg]
  set x := θ - (toIcoDiv Real.two_pi_pos b θ : ℝ) * (2 * π) with hx
  rw [← (periodic_deriv_real (periodic_periodicPatch b G)).sub_int_mul_eq
    (toIcoDiv Real.two_pi_pos b θ), ← hx] at h
  have hdiff : Differentiable ℝ (periodicPatch b G) :=
    (contDiff_periodicPatch_of hbe he hG h0).differentiable (by simp)
  rcases eq_or_lt_of_le hm.1 with hb | hb
  · refine absurd (deriv_eq_zero_of_eqOn hdiff hbe (k := 0)
      (fun y hy => ?_) ⟨hb.le, hb ▸ hbe.le⟩) h
    refine periodicPatch_eq_zero h0 fun n hn => ?_
    rcases le_or_gt n 0 with h1 | h1
    · nlinarith [hn.1, hy.2, (Int.cast_nonpos.2 h1 : (n : ℝ) ≤ 0), Real.two_pi_pos]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h1
      nlinarith [hn.2, hy.1, Real.two_pi_pos]
  have hev : periodicPatch b G =ᶠ[𝓝 x] G := by
    filter_upwards [Ioo_mem_nhds hb hm.2] with y hy using periodicPatch_eq ⟨hy.1.le, hy.2⟩
  rw [hev.deriv_eq] at h
  refine ⟨by_contra fun hn => h ?_, h⟩
  have hz : G =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hn] with y hy using
      h0 y fun hy' => hy (Ioo_subset_Icc_self hy')
  rw [hz.deriv_eq, deriv_const]

/-- A small move keeps the horizontal intervals monotone. -/
theorem eventually_horizontal (hr : r.IsRailOf c) (hc : ContDiff ℝ ∞ c)
    (hper : Periodic c (2 * π)) (hΦs : ContDiff ℝ ∞ Φ) (hΦp : Periodic Φ (2 * π))
    (hb : ∀ θ, |Φ θ| ≤ 1) {i₁ : ℤ} {z₀ z₁ : ℝ}
    (hz : Icc z₀ z₁ ⊆ Ioo (r.τ (2 * i₁ + 1)) (r.τ (2 * i₁ + 2)))
    (hsupp : ∀ i, ∀ θ ∈ Ioo (r.τ (2 * i + 1)) (r.τ (2 * i + 2)), deriv Φ θ ≠ 0 →
      ∃ n : ℤ, θ + n * (2 * π) ∈ Icc z₀ z₁) :
    ∀ᶠ w in 𝓝 (0 : ℝ), ∀ i, ∀ θ ∈ Ioo (r.τ (2 * i + 1)) (r.τ (2 * i + 2)),
      0 < (r.X (i + 1) + w * Φ (r.τ (2 * i + 2)) - (r.X i + w * Φ (r.τ (2 * i + 1)))) *
        (deriv c θ 0 + w * deriv Φ θ) := by
  have hcs : Continuous fun θ => deriv c θ 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp (hc.continuous_deriv (by simp))
  have hne : ∀ i, r.X (i + 1) - r.X i ≠ 0 := fun i h0 => by
    have hlt := hr.strictMono (show 2 * i + 1 < 2 * i + 2 by omega)
    have h1 := hr.deriv_horizontal i ((r.τ (2 * i + 1) + r.τ (2 * i + 2)) / 2)
      ⟨by linarith, by linarith⟩
    rw [h0, zero_mul] at h1
    exact lt_irrefl _ h1
  have hlim : ∀ A : ℝ, Tendsto (fun w : ℝ => |w| * A) (𝓝 0) (𝓝 0) := fun A => by
    simpa using (continuous_abs.mul continuous_const).tendsto (0 : ℝ) (f := fun w : ℝ => |w| * A)
  have hfin : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ i ∈ Finset.Ico (0 : ℤ) r.m,
      |w| * 2 < |r.X (i + 1) - r.X i| :=
    (Finset.eventually_all _).2 fun i _ => (hlim 2).eventually_lt_const (abs_pos.2 (hne i))
  obtain ⟨ε, hε, hεle⟩ : ∃ ε > 0, ∀ θ ∈ Icc z₀ z₁, ε ≤ |deriv c θ 0| := by
    rcases (Icc z₀ z₁).eq_empty_or_nonempty with he | hne'
    · exact ⟨1, one_pos, fun θ hθ => by simp [he] at hθ⟩
    obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn hne' hcs.abs.continuousOn
    refine ⟨|deriv c x 0|, abs_pos.2 fun h0 => ?_, fun θ hθ => hmin hθ⟩
    have h1 := hr.deriv_horizontal i₁ x (hz hx)
    rw [h0, mul_zero] at h1
    exact lt_irrefl _ h1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc z₀ z₁)
    (hΦs.continuous_deriv (by simp)).continuousOn
  filter_upwards [hfin, (hlim M).eventually_lt_const hε] with w hw hwM i θ hθ
  have h1 := hr.deriv_horizontal i θ hθ
  have hper' : Periodic (fun j => r.X (j + 1) - r.X j) (r.m : ℤ) := fun j => by
    show r.X (j + r.m + 1) - r.X (j + r.m) = _
    rw [show j + (r.m : ℤ) + 1 = j + 1 + r.m by ring, hr.periodic_X, hr.periodic_X]
  obtain ⟨i', hi', e⟩ := hper'.exists_mem_Ico₀ (by exact_mod_cast hr.pos) i
  have h2 : |w| * 2 < |r.X (i + 1) - r.X i| := by
    simpa only [← e] using hw i' (Finset.mem_Ico.2 ⟨hi'.1, hi'.2⟩)
  set A := r.X (i + 1) - r.X i
  have hA : |w * Φ (r.τ (2 * i + 2)) - w * Φ (r.τ (2 * i + 1))| < |A| := by
    refine lt_of_le_of_lt ?_ h2
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg w)
    refine (abs_sub _ _).trans ?_
    linarith [hb (r.τ (2 * i + 2)), hb (r.τ (2 * i + 1))]
  have hB : |w * deriv Φ θ| < |deriv c θ 0| := by
    rcases eq_or_ne (deriv Φ θ) 0 with h0 | h0
    · rw [h0, mul_zero, abs_zero]
      exact abs_pos.2 (right_ne_zero_of_mul h1.ne')
    obtain ⟨n, hn⟩ := hsupp i θ hθ h0
    have e1 : deriv Φ (θ + n * (2 * π)) = deriv Φ θ := by
      simpa using (periodic_deriv_real hΦp).int_mul n θ
    have e2 : deriv c (θ + n * (2 * π)) = deriv c θ := by
      simpa using (periodic_deriv hper).int_mul n θ
    have h3 := hεle _ hn
    have h4 := hM _ hn
    rw [e2] at h3
    rw [e1, Real.norm_eq_abs] at h4
    rw [abs_mul]
    exact lt_of_lt_of_le (lt_of_le_of_lt (mul_le_mul_of_nonneg_left h4 (abs_nonneg w)) hwM) h3
  have key : ∀ x y : ℝ, |y| < |x| → 0 < x * (x + y) := fun x y hxy => by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h] at hxy
      have h' := abs_lt.1 hxy
      exact mul_pos ((abs_nonneg y).trans_lt hxy) (by linarith)
    · rw [abs_of_nonpos h] at hxy
      have h' := abs_lt.1 hxy
      exact mul_pos_of_neg_of_neg (by linarith [abs_nonneg y]) (by linarith)
  refine (mul_pos_iff_of_pos_left h1).1 ?_
  have := mul_pos (key _ _ hA) (key _ _ hB)
  linarith

variable (hs : IsJogSite r c q s L h) (hν : Periodic ν (2 * π))
include hs hν

/-- A move supported next to the jog. -/
theorem isShift_patch {G : ℝ → ℝ} {j i₁ : ℤ} {e e' z₀ z₁ : ℝ} (hj0 : 2 * q ≤ j + 1)
    (hj1 : j ≤ 2 * q) (he : r.τ j < e) (he' : e' < r.τ (j + 2)) (hG : ContDiff ℝ ∞ G)
    (h0 : ∀ x, x ∉ Ioo e e' → G x = 0) (hb : ∀ x, |G x| ≤ 1)
    (hd : ∀ x, deriv G x ≠ 0 → x ∈ Ioo (s + L) (s + 2 * L) ∨ x ∈ Icc z₀ z₁)
    (hstep : ∀ θ ∈ r.vertI q, G θ = φ₀ + step 1 2 ((θ - s) / L))
    (hz : Icc z₀ z₁ ⊆ Ioo (r.τ (2 * i₁ + 1)) (r.τ (2 * i₁ + 2)))
    (hny : ∀ θ ∈ Icc z₀ z₁, ν θ 1 ≠ 0) (hw : ∀ θ ∈ Icc e e', ¬ InWindow g a δ k θ) :
    IsShift g a δ k r c ν q s L φ₀ (periodicPatch (r.τ j) G) := by
  set Φ := periodicPatch (r.τ j) G
  have hmono := hs.rail.strictMono.monotone
  have hm := hs.two_le_m
  have hend : r.τ (j + 2) ≤ r.τ j + 2 * π := by
    rw [← hs.rail.period]
    exact hmono (by omega)
  have hΦs : ContDiff ℝ ∞ Φ := contDiff_periodicPatch_of he (by linarith) hG h0
  have hne : ∀ θ, deriv Φ θ ≠ 0 → ∃ n : ℤ, θ + n * (2 * π) ∈ Icc e e' ∧
      deriv G (θ + n * (2 * π)) ≠ 0 := fun θ =>
    deriv_periodicPatch_ne_zero he (by linarith) hG h0
  have hΦb : ∀ θ, |Φ θ| ≤ 1 := fun θ => hb _
  have hgap : ∀ i, q < i → i < q + r.m → ∀ θ ∈ r.vertI i, ∀ n : ℤ,
      θ + n * (2 * π) ∉ Icc e e' := by
    intro i hi hi' θ hθ n hn
    have h1 : r.τ (j + 2) ≤ θ := (hmono (by omega)).trans hθ.1
    have h2 : θ ≤ r.τ j + 2 * π := by
      rw [← hs.rail.period]
      exact hθ.2.trans (hmono (by omega))
    rcases le_or_gt 0 n with h3 | h3
    · nlinarith [hn.2, (Int.cast_nonneg h3 : (0 : ℝ) ≤ n), Real.two_pi_pos]
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [hn.1, Real.two_pi_pos]
  have hhor := eventually_horizontal hs.rail hs.smooth hs.periodic hΦs
    (periodic_periodicPatch _ _) hΦb hz fun i θ hθ h1 => by
      obtain ⟨n, -, hn'⟩ := hne θ h1
      refine ⟨n, (hd _ hn').resolve_left fun h2 => ?_⟩
      have h3 := Ioo_horI_shift hs.rail hθ n
      have h4 : θ + n * (2 * π) ∈ Ioo (r.τ (2 * q)) (r.τ (2 * q + 1)) :=
        ⟨by linarith [h2.1, hs.left, hs.pos], by linarith [h2.2, hs.right, hs.pos]⟩
      have h5 := hs.rail.strictMono.lt_iff_lt.1 (h3.1.trans h4.2)
      have h6 := hs.rail.strictMono.lt_iff_lt.1 (h4.1.trans h3.2)
      omega
  refine ⟨?_, hΦb, fun θ hθ => ⟨?_, ?_⟩, fun θ hθ => ?_⟩
  · filter_upwards [hhor] with w hw'
    refine ⟨hΦs, periodic_periodicPatch _ _, fun θ hθ => ?_, fun i hi hi' θ hθ => ?_, hw'⟩
    · show periodicPatch (r.τ j) G θ = _
      rw [periodicPatch_eq ⟨(hmono hj1).trans hθ.1, ?_⟩, hstep θ hθ]
      rw [← hs.rail.period]
      exact hθ.2.trans_lt (hs.rail.strictMono (by omega))
    · exact periodicPatch_eq_zero h0 fun n hn => hgap i hi hi' θ hθ n (Ioo_subset_Icc_self hn)
  · exact periodicPatch_eq_zero h0 fun n hn =>
      hw _ (Ioo_subset_Icc_self hn) ((inWindow_add_int θ n).2 hθ)
  · by_contra h1
    obtain ⟨n, hn, -⟩ := hne θ h1
    exact hw _ hn ((inWindow_add_int θ n).2 hθ)
  · obtain ⟨n, -, hn'⟩ := hne θ hθ
    rcases hd _ hn' with h1 | h1
    · exact Or.inl ⟨n, h1⟩
    · refine Or.inr ⟨i₁ + (-n : ℤ) * r.m, ?_, ?_⟩
      · simpa using Ioo_horI_shift hs.rail (hz h1) (-n)
      · have e1 : ν (θ + n * (2 * π)) = ν θ := by simpa using hν.int_mul n θ
        exact e1 ▸ hny _ h1

omit hs hν in
theorem step_stretch (hL : 0 < L) (θ : ℝ) :
    Framing.step (s + L) (s + 2 * L) θ = Framing.step 1 2 ((θ - s) / L) := by
  rw [Framing.step, Framing.step]
  congr 1
  rw [show s + 2 * L - (s + L) = L by ring]
  field_simp
  ring

omit hs hν in
theorem deriv_plateau_ne_zero {a b p e x : ℝ} (hab : a < b) (hpe : p < e)
    (h : deriv (plateau a b p e) x ≠ 0) : x ∈ Ioo a b ∨ x ∈ Ioo p e := by
  by_contra hn
  obtain ⟨h1, h2⟩ := not_or.1 hn
  have d : ∀ a b, HasDerivAt (Framing.step a b) (deriv (Framing.step a b) x) x := fun a b =>
    ((contDiff_step a b).differentiable (by simp) x).hasDerivAt
  have hp : HasDerivAt (plateau a b p e) _ x := (d a b).mul ((d p e).const_sub 1)
  rw [hp.deriv, deriv_step_eq_zero hab h1, deriv_step_eq_zero hpe h2] at h
  simp at h

/-- The move of the part after the jog. -/
theorem exists_shift_after {z₀ z₁ : ℝ} (h01 : z₀ < z₁) (hz₀ : r.τ (2 * q + 1) < z₀)
    (hz₁ : z₁ < r.τ (2 * q + 2)) (hny : ∀ θ ∈ Icc z₀ z₁, ν θ 1 ≠ 0)
    (hw : ∀ θ ∈ Icc (s + L) z₁, ¬ InWindow g a δ k θ) :
    ∃ Φ, IsShift g a δ k r c ν q s L 0 Φ := by
  have hL := hs.pos
  have h12 : s + L < s + 2 * L := by linarith
  have hright := hs.right
  refine ⟨_, isShift_patch hs hν (i₁ := q) (e := s + L) (e' := z₁) (by omega) le_rfl
    (by linarith [hs.left]) hz₁ (contDiff_plateau (s + L) (s + 2 * L) z₀ z₁) (fun x hx => ?_)
    (fun x => ?_) (fun x hx => ?_) (fun θ hθ => ?_)
    (fun θ hθ => ⟨hz₀.trans_le hθ.1, hθ.2.trans_lt hz₁⟩) hny hw⟩
  · refine plateau_eq_zero h12 h01 ?_
    rwa [mem_Ioo, not_and_or, not_lt, not_lt] at hx
  · obtain ⟨p1, p2⟩ := plateau_mem (s + L) (s + 2 * L) z₀ z₁ x
    rwa [abs_of_nonneg p1]
  · exact (deriv_plateau_ne_zero h12 h01 hx).imp_right fun h' => Ioo_subset_Icc_self h'
  · rw [plateau, step_stretch hL, step_eq_zero h01 (by linarith [hθ.2] : θ ≤ z₀)]
    ring

/-- The move of the part before the jog. -/
theorem exists_shift_before {z₀ z₁ : ℝ} (h01 : z₀ < z₁) (hz₀ : r.τ (2 * q - 1) < z₀)
    (hz₁ : z₁ < r.τ (2 * q)) (hny : ∀ θ ∈ Icc z₀ z₁, ν θ 1 ≠ 0)
    (hw : ∀ θ ∈ Icc z₀ (s + 2 * L), ¬ InWindow g a δ k θ) :
    ∃ Φ, IsShift g a δ k r c ν q s L (-1) Φ := by
  have hL := hs.pos
  have h12 : s + L < s + 2 * L := by linarith
  have hleft := hs.left
  have hG : ContDiff ℝ ∞ fun x => -plateau z₀ z₁ (s + L) (s + 2 * L) x :=
    (contDiff_plateau _ _ _ _).neg
  refine ⟨_, isShift_patch hs hν (j := 2 * q - 1) (i₁ := q - 1) (e := z₀) (e' := s + 2 * L)
    (by omega) (by omega) hz₀ ?_ hG (fun x hx => ?_) (fun x => ?_) (fun x hx => ?_) (fun θ hθ => ?_)
    (fun θ hθ => ?_) hny hw⟩
  · rw [show 2 * q - 1 + 2 = 2 * q + 1 by ring]
    linarith [hs.right]
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rw [plateau_eq_zero h01 h12 hx, neg_zero]
  · obtain ⟨p1, p2⟩ := plateau_mem z₀ z₁ (s + L) (s + 2 * L) x
    rwa [abs_neg, abs_of_nonneg p1]
  · rw [deriv.fun_neg, neg_ne_zero] at hx
    exact (deriv_plateau_ne_zero h01 h12 hx).symm.imp_right fun h' => Ioo_subset_Icc_self h'
  · rw [plateau, step_stretch hL, step_eq_one h01 (by linarith [hθ.1] : z₁ ≤ θ)]
    ring
  · rw [show 2 * (q - 1) + 1 = 2 * q - 1 by ring, show 2 * (q - 1) + 2 = 2 * q by ring]
    exact ⟨hz₀.trans_le hθ.1, hθ.2.trans_lt hz₁⟩

end Knot.SpineModel.Framing

end
