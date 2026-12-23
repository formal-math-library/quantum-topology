/-
Circles and crossings in the plane.
-/
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneLevel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Crossings in the plane

A compact connected set which a segment crosses once cannot be got round from one end of the
segment to the other: on it the logarithm of `(z - i a) / (z + i a)` would be continuous.  A
regular circle of zeros of a function has parallel circles where the function is positive, and
arcs leaving it with opposite signs leave it to opposite sides.

## Main results

* `HandleCalculus.Gamma4.false_of_crossing`
* `HandleCalculus.Gamma4.exists_parallel`
* `HandleCalculus.Gamma4.exists_opposite_sides`
* `HandleCalculus.Gamma4.exists_circle`
-/

noncomputable section

open Set Filter Function Metric Complex
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- Along a path missing a compact set, `(z - p) / (z - q)` has a continuous logarithm on the
set. -/
theorem exists_log_div {K : Set ℂ} (hK : IsCompact K) {p q : ℂ} (γ : Path p q)
    (hγ : Disjoint (range γ) K) :
    ∃ L : ℂ → ℂ, ContinuousOn L K ∧ ∀ z ∈ K, exp (L z) = (z - p) / (z - q) := by
  have hne : ∀ z ∈ K, ∀ t, z - γ.extend t ≠ 0 := fun z hz t h =>
    disjoint_left.1 hγ (γ.extend_range ▸ mem_range_self t) (sub_eq_zero.1 h ▸ hz)
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, continuousOn_empty _, fun z hz => hz.elim⟩
  obtain ⟨⟨z₀, t₀⟩, ⟨hz₀, -⟩, hmin⟩ := (hK.prod isCompact_Icc).exists_isMinOn
    (hKne.prod (nonempty_Icc.2 (zero_le_one (α := ℝ))))
    (f := fun p : ℂ × ℝ => ‖p.1 - γ.extend p.2‖) (by fun_prop)
  set d := ‖z₀ - γ.extend t₀‖
  have hd : 0 < d := norm_pos_iff.2 (hne z₀ hz₀ t₀)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous γ.continuous_extend.continuousOn) d hd
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  suffices H : ∀ k : ℕ, k ≤ n + 1 → ∃ L : ℂ → ℂ, ContinuousOn L K ∧
      ∀ z ∈ K, exp (L z) = (z - p) / (z - γ.extend (k / N)) by
    obtain ⟨L, hL, hL'⟩ := H (n + 1) le_rfl
    refine ⟨L, hL, fun z hz => ?_⟩
    rw [hL' z hz, show ((n + 1 : ℕ) : ℝ) / N = 1 by simp [N, div_self hN.ne'], γ.extend_one]
  intro k hk
  induction k with
  | zero =>
    refine ⟨0, continuousOn_const, fun z hz => ?_⟩
    have := hne z hz 0
    rw [γ.extend_zero] at this
    simp [div_self this]
  | succ k ih =>
    obtain ⟨L, hL, hL'⟩ := ih (by omega)
    set a := (k : ℝ) / N
    set b := ((k + 1 : ℕ) : ℝ) / N
    have hab : dist b a < δ := by
      rw [Real.dist_eq, show b - a = 1 / N by simp [a, b]; ring, abs_of_pos (by positivity)]
      exact hn
    have hI : ∀ j : ℕ, j ≤ n + 1 → (j : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun j hj =>
      ⟨by positivity, (div_le_one hN).2 (by simp [N]; exact_mod_cast hj)⟩
    have hslit : ∀ z ∈ K, (z - γ.extend a) / (z - γ.extend b) ∈ slitPlane := fun z hz => by
      have h1 : d ≤ ‖z - γ.extend b‖ :=
        hmin (a := (z, b)) ⟨hz, hI _ hk⟩
      have h2 := hu b (hI _ hk) a (hI _ (by omega)) hab
      rw [dist_eq_norm] at h2
      have := hne z hz b
      rw [show (z - γ.extend a) / (z - γ.extend b) =
        1 + (γ.extend b - γ.extend a) / (z - γ.extend b) by field_simp; ring]
      refine mem_slitPlane_of_norm_lt_one ?_
      rw [norm_div, div_lt_one (norm_pos_iff.2 this)]
      exact h2.trans_le h1
    refine ⟨fun z => L z + log ((z - γ.extend a) / (z - γ.extend b)),
      hL.add (ContinuousOn.clog ((by fun_prop : ContinuousOn (fun z : ℂ => z - γ.extend a) K).div
        (by fun_prop) fun z hz => hne z hz b) hslit), fun z hz => ?_⟩
    rw [exp_add, hL' z hz, exp_log (slitPlane_ne_zero (hslit z hz))]
    have := hne z hz a
    have := hne z hz b
    field_simp

/-- A compact set which meets the segment from `-i a` to `i a` only at zero, holds the real
segment and is connected off zero, separates the ends of the imaginary segment. -/
theorem false_of_crossing {a : ℝ} (ha : 0 < a) {K Y : Set ℂ} (hK : IsCompact K)
    (h0 : IsPreconnected (K \ {0})) (hre : ∀ x ∈ Icc (-a) a, (x : ℂ) ∈ K)
    (him : ∀ y ∈ Icc (-a) a, y ≠ 0 → I * (y : ℂ) ∉ K) (hY : IsPreconnected Y)
    (hYK : Disjoint Y K) (hp : I * (a : ℂ) ∈ Y) (hq : -(I * (a : ℂ)) ∈ Y) : False := by
  set p := I * (a : ℂ) with hpdef
  have hYc : Y ⊆ connectedComponentIn Kᶜ p :=
    hY.subset_connectedComponentIn hp hYK.subset_compl_right
  have hpath : IsPathConnected (connectedComponentIn Kᶜ p) :=
    (hK.isClosed.isOpen_compl.connectedComponentIn).isConnected_iff_isPathConnected.1
      ⟨⟨p, hYc hp⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := hpath.joinedIn p (hYc hp) (-p) (hYc hq)
  obtain ⟨L, hL, hL'⟩ := exists_log_div hK γ (disjoint_left.2 fun z ⟨t, ht⟩ hz =>
    connectedComponentIn_subset Kᶜ p (ht ▸ hγ t) hz)
  set r : ℂ → ℂ := fun z => (z - p) / (z - -p) with hrdef
  have hne : ∀ z ∈ K, z - p ≠ 0 ∧ z - -p ≠ 0 := fun z hz =>
    ⟨sub_ne_zero.2 fun e => disjoint_left.1 hYK hp (e ▸ hz),
      sub_ne_zero.2 fun e => disjoint_left.1 hYK hq (e ▸ hz)⟩
  have hslit : ∀ z ∈ K \ {0}, r z ∈ slitPlane := fun z ⟨hz, hz0⟩ => by
    rw [mem_slitPlane_iff]
    by_contra hcon
    push Not at hcon
    obtain ⟨hre', him'⟩ := hcon
    set t := (r z).re
    have ht : r z = (t : ℂ) := Complex.ext (by simp [t]) (by simp [him'])
    have ht1 : 0 < 1 - t := by linarith
    have e : z - p = (t : ℂ) * (z - -p) := by
      rw [← ht]; exact (div_mul_cancel₀ _ (hne z hz).2).symm
    have hz' : z = I * ((a * (1 + t) / (1 - t) : ℝ) : ℂ) := by
      have hc : (1 - (t : ℂ)) ≠ 0 := by exact_mod_cast ht1.ne'
      push_cast
      field_simp
      linear_combination e
    refine him _ ⟨?_, ?_⟩ (fun h => hz0 (by simp [hz', h])) (hz' ▸ hz)
    · rw [le_div_iff₀ ht1]; nlinarith
    · rw [div_le_iff₀ ht1]; nlinarith
  set D : ℂ → ℂ := fun z => L z - log (r z) with hD
  have hDc : ContinuousOn D (K \ {0}) :=
    (hL.mono sdiff_subset).sub (ContinuousOn.clog
      ((by fun_prop : ContinuousOn (fun z : ℂ => z - p) (K \ {0})).div (by fun_prop)
        fun z hz => (hne z hz.1).2) hslit)
  have hDexp : ∀ z ∈ K \ {0}, exp (D z) = 1 := fun z hz => by
    rw [exp_sub, hL' z hz.1, exp_log (slitPlane_ne_zero (hslit z hz)),
      div_self (slitPlane_ne_zero (hslit z hz))]
  have hconst : ∀ x ∈ K \ {0}, ∀ y ∈ K \ {0}, (D x).im = (D y).im := by
    suffices ∀ x ∈ K \ {0}, ∀ y ∈ K \ {0}, ¬ (D x).im < (D y).im from fun x hx y hy =>
      le_antisymm (not_lt.1 (this y hy x hx)) (not_lt.1 (this x hx y hy))
    intro x hx y hy hlt
    obtain ⟨m, hm⟩ := exp_eq_one_iff.1 (hDexp x hx)
    obtain ⟨k, hk⟩ := exp_eq_one_iff.1 (hDexp y hy)
    have hm' : (D x).im = (m : ℝ) * (2 * Real.pi) := by simp [hm]
    have hk' : (D y).im = (k : ℝ) * (2 * Real.pi) := by simp [hk]
    have hmk : (m : ℝ) + 1 ≤ k := by
      have : (m : ℝ) < k := lt_of_mul_lt_mul_right (hm' ▸ hk' ▸ hlt) (by positivity)
      exact_mod_cast Int.add_one_le_of_lt (by exact_mod_cast this)
    obtain ⟨z, hz, hzv⟩ := h0.intermediate_value hx hy
      (continuous_im.comp_continuousOn hDc)
      (show (D x).im + Real.pi ∈ Icc (D x).im (D y).im from
        ⟨by linarith [Real.pi_pos], by rw [hm', hk']; nlinarith [Real.pi_pos]⟩)
    obtain ⟨j, hj⟩ := exp_eq_one_iff.1 (hDexp z hz)
    have : (j : ℝ) * 2 = m * 2 + 1 := by
      have e : (j : ℝ) * (2 * Real.pi) = m * (2 * Real.pi) + Real.pi := by
        rw [← hm', ← hzv]; simp [hj]
      nlinarith [Real.pi_pos]
    have : j * 2 = m * 2 + 1 := by exact_mod_cast this
    omega
  -- the branch which is continuous at zero
  set r' : ℝ → ℂ := fun x => -r x with hr'
  have hne' : ∀ x : ℝ, (x : ℂ) - -p ≠ 0 := fun x h => by
    simpa [hpdef, ha.ne'] using congrArg Complex.im h
  have him' : ∀ x : ℝ, (r' x).im = 2 * a * x / (x ^ 2 + a ^ 2) := fun x => by
    simp [r', r, hpdef, Complex.div_im, normSq_apply]
    ring
  have hr0 : ∀ x : ℝ, r' x ∈ slitPlane := fun x => by
    rw [mem_slitPlane_iff]
    rcases eq_or_ne x 0 with rfl | hx
    · left; simp [r', r, hpdef, ha.ne']
    · right; rw [him']
      exact div_ne_zero (by simp [ha.ne', hx]) (by positivity)
  set h : ℝ → ℝ := fun x => (L x - log (r' x)).im with hh
  have hhc : ContinuousOn h (Icc (-a) a) :=
    continuous_im.comp_continuousOn ((hL.comp continuous_ofReal.continuousOn hre).sub
      (ContinuousOn.clog (((by fun_prop : ContinuousOn (fun x : ℝ => (x : ℂ) - p) (Icc (-a) a)).div
        (by fun_prop) fun x _ => hne' x).neg) fun x _ => hr0 x))
  have hmem : ∀ x ∈ Icc (-a) a, x ≠ 0 → (x : ℂ) ∈ K \ {0} := fun x hx hx0 =>
    ⟨hre x hx, by simpa using hx0⟩
  set c := (D (a : ℂ)).im
  have hpos : ∀ x ∈ Ioc 0 a, h x = c - Real.pi := fun x hx => by
    have hI : x ∈ Icc (-a) a := ⟨by linarith [hx.1], hx.2⟩
    have := hconst _ (hmem x hI hx.1.ne') _ (hmem a ⟨by linarith, le_rfl⟩ ha.ne')
    have him0 : 0 < (r' x).im := by rw [him']; exact div_pos (by nlinarith [hx.1]) (by nlinarith)
    have e := arg_neg_eq_arg_sub_pi_of_im_pos him0
    simp only [r', neg_neg] at e
    simp only [D, sub_im, log_im, e] at this
    simp only [h, c, D, sub_im, log_im, r'] at this ⊢
    linarith
  have hneg : ∀ x ∈ Ico (-a) 0, h x = c + Real.pi := fun x hx => by
    have hI : x ∈ Icc (-a) a := ⟨hx.1, by linarith [hx.2]⟩
    have := hconst _ (hmem x hI hx.2.ne) _ (hmem a ⟨by linarith, le_rfl⟩ ha.ne')
    have him0 : (r' x).im < 0 := by
      rw [him']; exact div_neg_of_neg_of_pos (by nlinarith [hx.2]) (by nlinarith [hx.2])
    have e := arg_neg_eq_arg_add_pi_of_im_neg him0
    simp only [r', neg_neg] at e
    simp only [D, sub_im, log_im, e] at this
    simp only [h, c, D, sub_im, log_im, r'] at this ⊢
    linarith
  have key : ∀ v ∈ Ioo (c - Real.pi) (c + Real.pi), h 0 = v := fun v hv => by
    obtain ⟨x, hx, hxv⟩ := intermediate_value_Icc' (by linarith) hhc
      (show v ∈ Icc (h a) (h (-a)) by
        rw [hpos a ⟨ha, le_rfl⟩, hneg (-a) ⟨le_rfl, by linarith⟩]; exact ⟨hv.1.le, hv.2.le⟩)
    rcases lt_trichotomy x 0 with h1 | rfl | h1
    · linarith [hneg x ⟨hx.1, h1⟩, hv.2]
    · exact hxv
    · linarith [hpos x ⟨h1, hx.2⟩, hv.1]
  linarith [key c ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, Real.pi_pos,
    key (c + Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]

variable {G : ℂ → ℝ} {ψ : ℂ ≃ₘ[ℝ] ℂ}

/-- Near a regular circle of zeros the sign of the function tells the side. -/
theorem exists_side_sign (hG : ContDiff ℝ ∞ G) (h0 : ∀ w ∈ sphere (0 : ℂ) 1, G (ψ w) = 0)
    (hreg : ∀ w ∈ sphere (0 : ℂ) 1, fderiv ℝ G (ψ w) ≠ 0) :
    ∃ s η : ℝ, (s = 1 ∨ s = -1) ∧ 0 < η ∧ η < 1 ∧
      ∀ w : ℂ, |‖w‖ - 1| < η → ‖w‖ ≠ 1 → 0 < s * ((‖w‖ - 1) * G (ψ w)) := by
  set H : ℂ → ℝ := fun w => G (ψ w) with hH
  have hHc : ContDiff ℝ ∞ H := hG.comp ψ.contDiff
  set D : ℂ → ℝ := fun w => fderiv ℝ H w w with hD
  have hDc : Continuous D := (hHc.continuous_fderiv (by simp)).clm_apply continuous_id
  have hne : ∀ z ∈ sphere (0 : ℂ) 1, D z ≠ 0 := fun z hz hDz => by
    have hd : fderiv ℝ H z = (fderiv ℝ G (ψ z)).comp (fderiv ℝ ψ z) :=
      fderiv_comp z (hG.differentiable (by simp) _) (ψ.contDiff.differentiable (by simp) _)
    have hsurj : Surjective (fderiv ℝ ψ z) := fun v => ⟨fderiv ℝ ψ.symm (ψ z) v, by
      have h1 : (fderiv ℝ ψ z).comp (fderiv ℝ ψ.symm (ψ z)) = ContinuousLinearMap.id ℝ ℂ := by
        have := fderiv_comp (ψ z) (g := ψ) (f := ψ.symm)
          (ψ.contDiff.differentiable (by simp) _) (ψ.symm.contDiff.differentiable (by simp) _)
        rw [show ⇑ψ ∘ ⇑ψ.symm = id from funext ψ.apply_symm_apply, fderiv_id,
          ψ.symm_apply_apply] at this
        exact this.symm
      exact congrArg (· v) h1⟩
    have ht : fderiv ℝ H z (z * I) = 0 := by
      have hcurve : HasDerivAt (fun t : ℝ => z * exp (t * I)) (z * I) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp.const_mul z
      have hz0 : z * exp (((0 : ℝ) : ℂ) * I) = z := by simp
      have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => z * exp (t * I)) (0 : ℝ)
        (hz0.symm ▸ (hHc.differentiable (by simp) z).hasFDerivAt) hcurve
      rw [hz0] at hcomp
      refine hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      exact Eventually.of_forall fun t => h0 _ (by simpa [norm_exp_ofReal_mul_I] using hz)
    have hall : fderiv ℝ H z = 0 := by
      ext v
      have hz1 : z ≠ 0 := ne_of_mem_sphere hz one_ne_zero
      have hv : v = (v / z).re • z + (v / z).im • (z * I) := by
        rw [real_smul, real_smul]
        calc v = z * (v / z) := by field_simp
          _ = z * ((v / z).re + (v / z).im * I) := by rw [re_add_im]
          _ = _ := by ring
      rw [hv, map_add, map_smul, map_smul, show fderiv ℝ H z z = 0 from hDz, ht]
      simp
    refine hreg z hz (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨u, rfl⟩ := hsurj v
    exact congrArg (· u) (hd.symm.trans hall)
  have hconn : IsPreconnected (sphere (0 : ℂ) 1) :=
    isPreconnected_sphere (by rw [rank_real_complex]; norm_num) 0 1
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  obtain ⟨s, hs, hsD⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * D 1 := by
    rcases lt_or_gt_of_ne (hne 1 h1) with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hs' : ∀ z ∈ sphere (0 : ℂ) 1, 0 < s * D z := fun z hz => by
    by_contra hcon
    obtain ⟨w, hw, hw0⟩ := hconn.intermediate_value hz h1
      ((continuous_const.mul hDc).continuousOn) ⟨not_lt.1 hcon, hsD.le⟩
    refine hne w hw ((mul_eq_zero.1 hw0).resolve_left ?_)
    rcases hs with rfl | rfl <;> norm_num
  obtain ⟨η, hη, hsub⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
    (isOpen_lt continuous_const (continuous_const.mul hDc)) hs'
  refine ⟨s, min η (1 / 2), hs, by positivity,
    (min_le_right _ _).trans_lt (by norm_num), fun w hw hw1 => ?_⟩
  obtain ⟨hwη, hw2⟩ := lt_min_iff.1 hw
  have hn : 0 < ‖w‖ := by linarith [(abs_lt.1 hw2).1]
  set u : ℂ := ‖w‖⁻¹ • w with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hwu : ‖w‖ • u = w := by rw [hu, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  set h : ℝ → ℝ := fun ρ => s * H (ρ • u)
  set S : Set ℝ := Ioo (1 - min η (1 / 2)) (1 + min η (1 / 2))
  have hder : ∀ ρ ∈ S, HasDerivAt h (s * fderiv ℝ H (ρ • u) u) ρ := fun ρ _ => by
    have e := (((hHc.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt ρ
      ((hasDerivAt_id ρ).smul_const u)).const_mul s
    simp only [one_smul, id_eq] at e
    exact e
  have hpos : ∀ ρ ∈ S, 0 < deriv h ρ := fun ρ hρ => by
    have hρ' : |ρ - 1| < η ∧ |ρ - 1| < 1 / 2 := lt_min_iff.1
      (abs_lt.2 ⟨by linarith [hρ.1], by linarith [hρ.2]⟩)
    have hρ0 : 0 < ρ := by linarith [(abs_lt.1 hρ'.2).1]
    have hmem : ρ • u ∈ thickening η (sphere (0 : ℂ) 1) := mem_thickening_iff.2 ⟨u, by simpa, by
      rw [dist_eq_norm, show ρ • u - u = (ρ - 1) • u by rw [sub_smul, one_smul], norm_smul, hu1,
        mul_one]
      exact hρ'.1⟩
    have hD0 : 0 < s * D (ρ • u) := hsub hmem
    simp only [D, map_smul, smul_eq_mul] at hD0
    rw [(hder ρ hρ).deriv]
    nlinarith
  have hmono : StrictMonoOn h S := strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun ρ hρ => (hder ρ hρ).continuousAt.continuousWithinAt)
    (fun ρ hρ => hpos ρ (interior_subset hρ))
  have hmin : 0 < min η (1 / 2) := by positivity
  have hnS : ‖w‖ ∈ S := ⟨by linarith [(abs_lt.1 hw).1], by linarith [(abs_lt.1 hw).2]⟩
  have h1S : (1 : ℝ) ∈ S := ⟨by linarith, by linarith⟩
  have hh1 : h 1 = 0 := by simp [h, H, h0 u (by simpa using hu1)]
  have hhw : h ‖w‖ = s * G (ψ w) := congrArg (fun v => s * H v) hwu
  rcases lt_or_gt_of_ne hw1 with hlt | hgt
  · have := hmono hnS h1S hlt
    rw [hh1, hhw] at this
    nlinarith
  · have := hmono h1S hnS hgt
    rw [hh1, hhw] at this
    nlinarith

/-- The side on which an arc leaves a circle. -/
theorem exists_side (hG : ContDiff ℝ ∞ G) (h0 : ∀ w ∈ sphere (0 : ℂ) 1, G (ψ w) = 0)
    (hreg : ∀ w ∈ sphere (0 : ℂ) 1, fderiv ℝ G (ψ w) ≠ 0) :
    ∃ s η : ℝ, (s = 1 ∨ s = -1) ∧ 0 < η ∧ η < 1 ∧
      (∀ w : ℂ, 0 < s * (‖w‖ - 1) → s * (‖w‖ - 1) < η → 0 < G (ψ w)) ∧
      ∀ (γ : ℝ → ℂ), Continuous γ → γ 0 ∈ ψ '' sphere 0 1 → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        (∀ t ∈ Ioc (0 : ℝ) 1, 0 < σ * G (γ t)) → ∃ t₁ ∈ Ioc (0 : ℝ) 1,
          0 < σ * s * (‖ψ.symm (γ t₁)‖ - 1) ∧
          ∀ δ ∈ Ioc 0 (σ * s * (‖ψ.symm (γ t₁)‖ - 1)),
            ∃ t ∈ Ioc (0 : ℝ) 1, ‖ψ.symm (γ t)‖ = 1 + σ * s * δ := by
  obtain ⟨s, η, hs, hη, hη1, H⟩ := exists_side_sign hG h0 hreg
  refine ⟨s, η, hs, hη, hη1, fun w hw hwη => ?_, fun γ hγ hγ0 σ hσ hγσ => ?_⟩
  · have hsq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have := H w (abs_lt.2 (by rcases hs with rfl | rfl <;> constructor <;> linarith))
      (fun e => by simp [e] at hw)
    nlinarith
  set n : ℝ → ℝ := fun t => ‖ψ.symm (γ t)‖ with hn
  have hnc : Continuous n := (ψ.symm.continuous.comp hγ).norm
  have hn0 : n 0 = 1 := by
    obtain ⟨w, hw, e⟩ := hγ0
    simpa [n, ← e] using hw
  obtain ⟨t₁, ⟨ht₁, ht₁'⟩, hnear⟩ : ∃ t ∈ Ioc (0 : ℝ) 1, |n t - 1| < η := by
    have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 ∧ |n t - 1| < η :=
      (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 from Ioc_mem_nhdsGT zero_lt_one).and
        ((hnc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
          (Metric.mem_nhds_iff.2 ⟨η, hη, fun x hx => by simpa [hn0, Real.dist_eq] using hx⟩))
    exact h.exists
  have hne : n t₁ ≠ 1 := fun e => by
    have hG0 := h0 (ψ.symm (γ t₁)) (by simpa [n] using e)
    have := hγσ t₁ ⟨ht₁, ht₁'⟩
    simp [ψ.apply_symm_apply] at hG0
    simp [hG0] at this
  have hsign := H _ hnear hne
  rw [ψ.apply_symm_apply] at hsign
  have hG1 := hγσ t₁ ⟨ht₁, ht₁'⟩
  refine ⟨t₁, ⟨ht₁, ht₁'⟩, ?_, fun δ hδ => ?_⟩
  · show 0 < σ * s * (n t₁ - 1)
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    nlinarith
  have hmem : 1 + σ * s * δ ∈ uIcc (n 0) (n t₁) := by
    obtain ⟨hδ0, hδ1⟩ := hδ
    change δ ≤ σ * s * (n t₁ - 1) at hδ1
    rw [hn0, mem_uIcc]
    rcases hσ with rfl | rfl <;> rcases hs with rfl | rfl <;>
      first | (left; constructor <;> linarith) | (right; constructor <;> linarith)
  obtain ⟨t, ht, hte⟩ := intermediate_value_uIcc hnc.continuousOn hmem
  rw [uIcc_of_le ht₁.le] at ht
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun e => ?_, ht.2.trans ht₁'⟩, hte⟩
  rw [← e, hn0] at hte
  rcases hσ with rfl | rfl <;> rcases hs with rfl | rfl <;> linarith [hδ.1]

/-- Two arcs leaving a circle to where the function is positive are met by a connected compact set
on which it is positive. -/
theorem exists_parallel (hG : ContDiff ℝ ∞ G) (h0 : ∀ w ∈ sphere (0 : ℂ) 1, G (ψ w) = 0)
    (hreg : ∀ w ∈ sphere (0 : ℂ) 1, fderiv ℝ G (ψ w) ≠ 0) {γ γ' : ℝ → ℂ} (hγ : Continuous γ)
    (hγ' : Continuous γ') (hγ0 : γ 0 ∈ ψ '' sphere 0 1) (hγ0' : γ' 0 ∈ ψ '' sphere 0 1)
    (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < G (γ t)) (hpos' : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < G (γ' t)) :
    ∃ Y : Set ℂ, IsCompact Y ∧ IsPreconnected Y ∧ (∀ v ∈ Y, 0 < G v) ∧
      (∃ t ∈ Ioc (0 : ℝ) 1, γ t ∈ Y) ∧ ∃ t ∈ Ioc (0 : ℝ) 1, γ' t ∈ Y := by
  obtain ⟨s, η, hs, hη, hη1, hside, harc⟩ := exists_side hG h0 hreg
  obtain ⟨t₁, -, hd, h1⟩ := harc γ hγ hγ0 1 (Or.inl rfl) (by simpa using hpos)
  obtain ⟨t₁', -, hd', h1'⟩ := harc γ' hγ' hγ0' 1 (Or.inl rfl) (by simpa using hpos')
  set δ := min (min (1 * s * (‖ψ.symm (γ t₁)‖ - 1)) (1 * s * (‖ψ.symm (γ' t₁')‖ - 1))) (η / 2)
  have hδ : 0 < δ := lt_min (lt_min hd hd') (by linarith)
  have hδη : δ ≤ η / 2 := min_le_right _ _
  obtain ⟨t, ht, e⟩ := h1 δ ⟨hδ, (min_le_left _ _).trans (min_le_left _ _)⟩
  obtain ⟨t', ht', e'⟩ := h1' δ ⟨hδ, (min_le_left _ _).trans (min_le_right _ _)⟩
  refine ⟨ψ '' sphere 0 (1 + s * δ), (isCompact_sphere _ _).image ψ.continuous,
    (isPreconnected_sphere (by rw [rank_real_complex]; norm_num) 0 _).image _
      ψ.continuous.continuousOn, ?_,
    ⟨t, ht, ψ.symm (γ t), by simp [e], ψ.apply_symm_apply _⟩,
    ⟨t', ht', ψ.symm (γ' t'), by simp [e'], ψ.apply_symm_apply _⟩⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_sphere_zero_iff_norm] at hw
  exact hside w (by rcases hs with rfl | rfl <;> linarith)
    (by rcases hs with rfl | rfl <;> linarith)

/-- Arcs leaving a circle to opposite signs leave it to opposite sides. -/
theorem exists_opposite_sides (hG : ContDiff ℝ ∞ G) (h0 : ∀ w ∈ sphere (0 : ℂ) 1, G (ψ w) = 0)
    (hreg : ∀ w ∈ sphere (0 : ℂ) 1, fderiv ℝ G (ψ w) ≠ 0) {γ γ' : ℝ → ℂ} (hγ : Continuous γ)
    (hγ' : Continuous γ') (hγ0 : γ 0 ∈ ψ '' sphere 0 1) (hγ0' : γ' 0 ∈ ψ '' sphere 0 1)
    (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < G (γ t)) (hneg : ∀ t ∈ Ioc (0 : ℝ) 1, G (γ' t) < 0) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ∃ t' ∈ Ioc (0 : ℝ) 1,
      (‖ψ.symm (γ t)‖ - 1) * (‖ψ.symm (γ' t')‖ - 1) < 0 := by
  obtain ⟨s, η, hs, -, -, -, harc⟩ := exists_side hG h0 hreg
  obtain ⟨t, ht, hd, -⟩ := harc γ hγ hγ0 1 (Or.inl rfl) (by simpa using hpos)
  obtain ⟨t', ht', hd', -⟩ := harc γ' hγ' hγ0' (-1) (Or.inr rfl)
    (fun t ht => by linarith [hneg t ht])
  exact ⟨t, ht, t', ht', by rcases hs with rfl | rfl <;> nlinarith⟩

/-- A component of a compact regular zero set is a circle, open in the set. -/
theorem exists_circle {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : IsCompact {v | g v = 0})
    (hreg : ∀ v, g v = 0 → fderiv ℝ g v ≠ 0) {v : ℂ} (hv : g v = 0) :
    ∃ ψ : ℂ ≃ₘ[ℝ] ℂ, ψ '' sphere 0 1 = connectedComponentIn {u | g u = 0} v ∧
      ∃ N : Set ℂ, IsOpen N ∧ N ∩ {u | g u = 0} = connectedComponentIn {u | g u = 0} v := by
  obtain ⟨n, ψ, hd, hU⟩ := Canon.Alexander.exists_circles isOpen_univ hc (subset_univ _)
    hg.contDiffOn (fun _ _ => Iff.rfl) fun x hx => hreg x hx
  have hv' : v ∈ ⋃ i, ψ i '' sphere (0 : ℂ) 1 := by rw [hU]; exact hv
  obtain ⟨i, hi⟩ := mem_iUnion.1 hv'
  set rest : Set ℂ := ⋃ j ∈ ({i}ᶜ : Set (Fin n)), ψ j '' sphere (0 : ℂ) 1
  have hrest : IsClosed rest := (Set.toFinite _).isClosed_biUnion fun j _ =>
    ((isCompact_sphere _ _).image (ψ j).continuous).isClosed
  have hN : restᶜ ∩ {u | g u = 0} = ψ i '' sphere 0 1 := by
    apply Subset.antisymm
    · rintro x ⟨hx, hx0⟩
      have hx0' : x ∈ ⋃ j, ψ j '' sphere (0 : ℂ) 1 := by rw [hU]; exact hx0
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx0'
      rcases eq_or_ne j i with rfl | hne
      · exact hj
      · exact absurd (mem_biUnion (show j ∈ ({i}ᶜ : Set (Fin n)) from hne) hj) hx
    · refine fun x hx => ⟨fun hx' => ?_, hU.subset (mem_iUnion.2 ⟨i, hx⟩)⟩
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
      exact disjoint_left.1 (hd (i := j) (j := i) hj) hxj hx
  have heq : ψ i '' sphere 0 1 = connectedComponentIn {u | g u = 0} v := by
    refine (((isPreconnected_sphere (by rw [rank_real_complex]; norm_num) 0 1).image _
      (ψ i).continuous.continuousOn).subset_connectedComponentIn hi
        (hN ▸ inter_subset_right)).antisymm ?_
    have hcl : IsClosed (ψ i '' sphere (0 : ℂ) 1) :=
      ((isCompact_sphere _ _).image (ψ i).continuous).isClosed
    intro x hx
    by_contra hxi
    have hsub := connectedComponentIn_subset {u | g u = 0} v
    obtain ⟨y, hy, hy1, hy2⟩ := isPreconnected_connectedComponentIn _ _ hrest.isOpen_compl
      hcl.isOpen_compl
      (fun y hy => or_iff_not_imp_left.2 fun hy' hyi => hy' (hN.symm.subset hyi).1)
      ⟨v, mem_connectedComponentIn hv, (hN.symm.subset hi).1⟩ ⟨x, hx, hxi⟩
    exact hy2 (hN.subset ⟨hy1, hsub hy⟩)
  exact ⟨ψ i, heq, restᶜ, hrest.isOpen_compl, hN.trans heq⟩

end HandleCalculus.Gamma4

end
