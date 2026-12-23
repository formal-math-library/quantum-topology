/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Braid.BlackboardClosure
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Homfly.FramedSkein.CableLinking

/-!
# The self-linking of a closed braid of the solid torus in space

The band of a closed braid with one component, widened across the annulus, is carried by the
standard solid torus to a band in space whose self-linking is the exponent sum of the word.

## Main results

* `Homfly.Cables.totalLinkingIntegral_braidBands`: the value.
-/

open Skein Function Real Set
open scoped Manifold ContDiff

noncomputable section

namespace Homfly.Cables

open Braid Braid.ClosedBraid FramedAnnulus GaussLinking
open Knot (coords3 coords3_apply)

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The curve of the slot `k` with radius `(1 - u) eʳ⁺ᵈ + u (r + d)` and height shifted by `h`. -/
def braidCurve (k : Fin n) (u d h x : ℝ) : ℝ × ℝ × ℝ :=
  (((1 - u) * exp ((strandPos w k x).1 + d) + u * ((strandPos w k x).1 + d)) * cos x,
    ((1 - u) * exp ((strandPos w k x).1 + d) + u * ((strandPos w k x).1 + d)) * sin x,
    (strandPos w k x).2 + h)

/-- A point of such curves determines the angle and the shifted place in the half-plane. -/
theorem braidCurve_eq_imp {k : Fin n} {u d h d' h' x x' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hd : -1 < d) (hd' : -1 < d') (e : braidCurve w k u d h x = braidCurve w k u d' h' x') :
    ∃ l : Fin n, (strandPos w l x').1 + d = (strandPos w k x').1 + d' ∧
      (strandPos w l x').2 + h = (strandPos w k x').2 + h' := by
  set G : ℝ → ℝ := fun y => (1 - u) * exp y + u * y with hG
  have hmono : StrictMono G := fun y y' hy => by
    have he := exp_lt_exp.2 hy
    rcases hu.2.lt_or_eq with h1 | h1
    · have : (1 - u) * exp y < (1 - u) * exp y' := mul_lt_mul_of_pos_left he (by linarith)
      have : u * y ≤ u * y' := mul_le_mul_of_nonneg_left hy.le hu.1
      simp only [hG]
      linarith
    · subst h1
      simpa [hG] using hy
  have hpos : ∀ y, 0 < y → 0 < G y := fun y hy => by
    rcases hu.2.lt_or_eq with h1 | h1
    · nlinarith [mul_pos (sub_pos.2 h1) (exp_pos y), mul_nonneg hu.1 hy.le]
    · subst h1
      simpa [hG] using hy
  have hr := one_le_strandPos_fst w k x
  have hr' := one_le_strandPos_fst w k x'
  simp only [braidCurve, Prod.mk.injEq] at e
  obtain ⟨e0, e1, e2⟩ := e
  have hp := hpos _ (show 0 < (strandPos w k x).1 + d by linarith)
  have hp' := hpos _ (show 0 < (strandPos w k x').1 + d' by linarith)
  simp only [hG] at hp hp'
  set A := (1 - u) * exp ((strandPos w k x).1 + d) + u * ((strandPos w k x).1 + d)
  set B := (1 - u) * exp ((strandPos w k x').1 + d') + u * ((strandPos w k x').1 + d')
  have hAB : A = B := (pow_left_inj₀ hp.le hp'.le two_ne_zero).1 (by
    linear_combination (A * cos x + B * cos x') * e0 + (A * sin x + B * sin x') * e1 -
      A ^ 2 * sin_sq_add_cos_sq x + B ^ 2 * sin_sq_add_cos_sq x')
  rw [← hAB] at e0 e1
  obtain ⟨q, hq⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hp.ne' e0) (mul_left_cancel₀ hp.ne' e1))
  have hP : strandPos w k x = strandPos w ((strandPerm w ^ q) k) x' := by
    rw [show x = x' + q * (2 * π) by linarith]
    exact apply_add_int_mul_two_pi _ _ (strandPos_add_two_pi w) q k x'
  refine ⟨(strandPerm w ^ q) k, ?_, ?_⟩
  · rw [← hP]
    exact hmono.injective hAB
  · rw [← hP]
    exact e2

/-- The curves depend smoothly on their parameters. -/
theorem contDiff_braidCurve (k : Fin n) {a b c : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (N : ℝ) :
    ContDiff ℝ 2 fun p : ℝ × ℝ => braidCurve w k (a p.1) (b p.1) (c p.1) (N * p.2) := by
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ => N * p.2 := contDiff_const.mul contDiff_snd
  have hR := ((contDiff_strandPos w k).fst.comp hx).add (hb.comp contDiff_fst)
  have hA := ha.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hG := ((contDiff_const (c := (1 : ℝ))).sub hA).mul hR.exp |>.add (hA.mul hR)
  exact ((hG.mul hx.cos).prodMk ((hG.mul hx.sin).prodMk
    (((contDiff_strandPos w k).snd.comp hx).add (hc.comp contDiff_fst)))).of_le ENat.LEInfty.out

/-- Distinct strands keep a positive distance. -/
theorem exists_separation :
    ∃ δ > 0, δ < 1 / 8 ∧ ∀ (x : ℝ) (k l : Fin n),
      |(strandPos w k x).1 - (strandPos w l x).1| ≤ 3 * δ →
        |(strandPos w k x).2 - (strandPos w l x).2| ≤ 3 * δ → k = l := by
  classical
  have h : ∀ p : Fin n × Fin n, ∃ δ > 0, p.1 ≠ p.2 → ∀ x ∈ Icc 0 (2 * π),
      3 * δ < ‖strandPos w p.1 x - strandPos w p.2 x‖ := fun p => by
    rcases eq_or_ne p.1 p.2 with hp | hp
    · exact ⟨1, one_pos, fun h => absurd hp h⟩
    have hc : Continuous fun x => ‖strandPos w p.1 x - strandPos w p.2 x‖ :=
      ((contDiff_strandPos w p.1).continuous.sub (contDiff_strandPos w p.2).continuous).norm
    obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 two_pi_pos.le) hc.continuousOn
    have h0 : 0 < ‖strandPos w p.1 x₀ - strandPos w p.2 x₀‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun e => hp (strandPos_injective w x₀ e))
    exact ⟨_ / 4, by positivity, fun _ x hx => lt_of_lt_of_le
      (show 3 * (‖strandPos w p.1 x₀ - strandPos w p.2 x₀‖ / 4) < _ by linarith) (hx₀ hx)⟩
  choose δ hδ hsep using h
  obtain ⟨D, hD, hD'⟩ : ∃ D > 0, D < 1 / 8 ∧ ∀ p, D ≤ δ p := by
    refine ⟨min (1 / 16) ((insert 1 (Finset.univ.image δ)).min' (Finset.insert_nonempty _ _)),
      lt_min (by norm_num) ?_, lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun p =>
      (min_le_right _ _).trans (Finset.min'_le _ _ (by simp))⟩
    rw [Finset.lt_min'_iff]
    simp only [Finset.mem_insert, Finset.mem_image]
    rintro a (rfl | ⟨p, -, rfl⟩)
    · exact one_pos
    · exact hδ p
  refine ⟨D, hD, hD'.1, fun x k l h1 h2 => ?_⟩
  by_contra hne
  obtain ⟨y, ⟨hy0, hy1⟩, q, hq⟩ : ∃ y, y ∈ Icc 0 (2 * π) ∧ ∃ q : ℤ, x = y + q * (2 * π) := by
    refine ⟨2 * π * Int.fract (x / (2 * π)), ⟨mul_nonneg two_pi_pos.le (Int.fract_nonneg _),
      mul_le_of_le_one_right two_pi_pos.le (Int.fract_lt_one _).le⟩, ⌊x / (2 * π)⌋, ?_⟩
    rw [Int.fract]
    field_simp
    ring
  have e : ∀ j, strandPos w j x = strandPos w ((strandPerm w ^ q) j) y := fun j =>
    hq ▸ apply_add_int_mul_two_pi _ _ (strandPos_add_two_pi w) q j y
  rw [e, e] at h1 h2
  have hlt := hsep ((strandPerm w ^ q) k, (strandPerm w ^ q) l)
    (fun e' => hne ((strandPerm w ^ q).injective e')) y ⟨hy0, hy1⟩
  have hle := hD'.2 ((strandPerm w ^ q) k, (strandPerm w ^ q) l)
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs] at hlt
  linarith [max_le h1 h2]

/-- The two edges of a band of a closed braid in space link as the closed braid and its vertical
push-off. -/
theorem gaussLinking_braidCurve (k : Fin n) (N : ℕ)
    (hper : ∀ u d h x, braidCurve w k u d h ((N : ℝ) * (x + 2 * π)) =
      braidCurve w k u d h ((N : ℝ) * x))
    {δ ε : ℝ} (hsep : ∀ (x : ℝ) (k l : Fin n),
      |(strandPos w k x).1 - (strandPos w l x).1| ≤ 3 * δ →
        |(strandPos w k x).2 - (strandPos w l x).2| ≤ 3 * δ → k = l)
    (hδ8 : δ < 1 / 8) (hε : 0 < ε) (hεδ : ε ≤ δ) :
    gaussLinking (2 * π) (fun x => braidCurve w k 0 (-(1 / 8)) 0 (N * x))
        (fun x => braidCurve w k 0 (1 / 8) 0 (N * x)) =
      gaussLinking (2 * π) (fun x => braidCurve w k 1 0 0 (N * x))
        (fun x => braidCurve w k 1 0 ε (N * x)) := by
  have hs0 : ∀ u : ℝ, 0 ≤ sin u ^ 2 := fun u => sq_nonneg _
  have hs1 : ∀ u : ℝ, sin u ^ 2 ≤ 1 := sin_sq_le_one
  have hcd : ∀ (a b c : ℝ → ℝ), ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → ContDiff ℝ ∞ c →
      ContDiff ℝ 2 fun p : ℝ × ℝ => braidCurve w k (a p.1) (b p.1) (c p.1) (N * p.2) :=
    fun a b c ha hb hc => contDiff_braidCurve w k ha hb hc N
  have himp : ∀ u d h d' h' x x' : ℝ, u ∈ Icc (0 : ℝ) 1 → -1 < d → -1 < d' →
      braidCurve w k u d h x = braidCurve w k u d' h' x' →
        ∃ l : Fin n, (strandPos w l x').1 + d = (strandPos w k x').1 + d' ∧
          (strandPos w l x').2 + h = (strandPos w k x').2 + h' :=
    fun _ _ _ _ _ _ _ hu hd hd' e => braidCurve_eq_imp w hu hd hd' e
  generalize braidCurve w k = G at hper hcd himp ⊢
  -- the edges are brought close to the core
  have h1 := gaussLinking_eq_of_smooth_family (T := 2 * π)
    (g₁ := fun u x => G 0 (-((1 - sin u ^ 2) / 8 + sin u ^ 2 * ε)) 0 (N * x))
    (g₂ := fun u x => G 0 ((1 - sin u ^ 2) / 8 + sin u ^ 2 * ε) 0 (N * x))
    (hcd (fun _ => 0) (fun u => -((1 - sin u ^ 2) / 8 + sin u ^ 2 * ε)) (fun _ => 0)
      contDiff_const (by fun_prop) contDiff_const)
    (hcd (fun _ => 0) (fun u => (1 - sin u ^ 2) / 8 + sin u ^ 2 * ε) (fun _ => 0)
      contDiff_const (by fun_prop) contDiff_const)
    (fun _ _ => hper _ _ _ _) (fun _ _ => hper _ _ _ _) (fun u x y e => by
      set c := (1 - sin u ^ 2) / 8 + sin u ^ 2 * ε
      have hc0 : 0 < c := by
        rcases (hs1 u).lt_or_eq with h' | h' <;> simp only [c] <;> nlinarith [hs0 u]
      have hc1 : c < 1 / 4 := by
        simp only [c]
        nlinarith [hs0 u, hs1 u, hεδ]
      obtain ⟨l, el, ez⟩ := himp _ _ _ _ _ _ _ (left_mem_Icc.2 zero_le_one) (by linarith)
        (by linarith) e
      have hlk : l = k := ClosedBraidBand.eq_of_strandPos_snd_eq w (by linarith)
        (by rw [abs_lt]; constructor <;> linarith)
      subst hlk
      linarith)
    0 (π / 2)
  -- the radius becomes the one in space and the shift becomes vertical
  have h2 := gaussLinking_eq_of_smooth_family (T := 2 * π)
    (g₁ := fun u x => G (sin u ^ 2) (-((1 - sin u ^ 2) * ε)) 0 (N * x))
    (g₂ := fun u x => G (sin u ^ 2) ((1 - sin u ^ 2) * ε) (sin u ^ 2 * ε) (N * x))
    (hcd (fun u => sin u ^ 2) (fun u => -((1 - sin u ^ 2) * ε)) (fun _ => 0) (by fun_prop)
      (by fun_prop) contDiff_const)
    (hcd (fun u => sin u ^ 2) (fun u => (1 - sin u ^ 2) * ε) (fun u => sin u ^ 2 * ε) (by fun_prop)
      (by fun_prop) (by fun_prop))
    (fun _ _ => hper _ _ _ _) (fun _ _ => hper _ _ _ _) (fun u x y e => by
      have hc0 : 0 ≤ (1 - sin u ^ 2) * ε := mul_nonneg (by linarith [hs1 u]) hε.le
      have hc1 : (1 - sin u ^ 2) * ε ≤ δ := by
        nlinarith [hs0 u, hs1 u, hεδ]
      have hh1 : sin u ^ 2 * ε ≤ δ := by
        nlinarith [hs0 u, hs1 u, hεδ]
      have hh0 : 0 ≤ sin u ^ 2 * ε := mul_nonneg (hs0 u) hε.le
      obtain ⟨l, el, ez⟩ := himp _ _ _ _ _ _ _ ⟨hs0 u, hs1 u⟩ (by linarith) (by linarith) e
      have hlk : l = k := hsep _ l k (by rw [abs_le]; constructor <;> linarith)
        (by rw [abs_le]; constructor <;> linarith)
      subst hlk
      nlinarith)
    0 (π / 2)
  simp only [sin_zero, sin_pi_div_two, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, one_mul, zero_mul, sub_self, zero_add, zero_div, add_zero,
    neg_zero] at h1 h2
  exact h1.trans h2

/-- **The self-linking of a closed braid.** The band of a closed braid with one component has the
exponent sum of the word as self-linking in space. -/
theorem totalLinkingIntegral_braidBands (hone : numCycles (strandPerm w) = 1) :
    totalLinkingIntegral (fun i p => unknotTube (braidBands w i p)) =
      4 * π * ((Multiplicative.toAdd (BraidGroup.exponentSum n
        (BraidGroup.mk n (FreeGroup.mk w))) : ℤ) : ℝ) := by
  have hsub : Subsingleton (Fin (numCycles (strandPerm w))) := by rw [hone]; infer_instance
  set i₀ : Fin (numCycles (strandPerm w)) := finCongr hone.symm 0
  set k := cycleMin (strandPerm w) i₀ with hk
  have hf : ∀ l : Fin n, ∃! c : Fin 1, (strandPerm w).SameCycle ((fun _ => k) c) l := fun l => by
    obtain ⟨c, hc, -⟩ := existsUnique_sameCycle_cycleMin (strandPerm w) l
    refine ⟨0, ?_, fun c' _ => Subsingleton.elim _ _⟩
    rwa [Subsingleton.elim c i₀] at hc
  have hB := isBlackboardClosure_upright (isClosedBraid_closedBraid w (fun _ => k) hf)
  obtain ⟨ε₀, hε₀, hlink⟩ := hB.exists_pos_linkingIntegral_pushoff_eq_exponentSum
  obtain ⟨δ, hδ, hδ8, hsep⟩ := exists_separation w
  set ε := min δ ε₀
  have hε : 0 < ε := lt_min hδ hε₀
  rw [← hlink ε hε (min_le_right _ _)]
  set N := Function.minimalPeriod (strandPerm w) k with hN
  have hper : ∀ (u d h x : ℝ), braidCurve w k u d h ((N : ℝ) * (x + 2 * π)) =
      braidCurve w k u d h ((N : ℝ) * x) := fun u d h x => by
    have hpk : (strandPerm w ^ (N : ℤ)) k = k := by
      rw [zpow_natCast, Equiv.Perm.coe_pow]
      exact iterate_minimalPeriod
    have hs : strandPos w k ((N : ℝ) * x + ((N : ℤ) : ℝ) * (2 * π)) = strandPos w k (N * x) := by
      rw [apply_add_int_mul_two_pi _ _ (strandPos_add_two_pi w), hpk]
    simp only [braidCurve, show (N : ℝ) * (x + 2 * π) = N * x + ((N : ℤ) : ℝ) * (2 * π) by
      push_cast; ring, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, hs]
  have h12 := gaussLinking_braidCurve w k N hper hsep hδ8 hε (min_le_left _ _)
  have hedge : ∀ t : ℝ, edgeCurve (fun i p => unknotTube (braidBands w i p)) i₀ t =
      fun s => braidCurve w k 0 (-(8⁻¹ * t)) 0 ((N : ℝ) * (2 * π * s)) := fun t => by
    funext s
    simp only [edgeCurve, coords3_apply, braidBands, ClosedBraidBand.band, ClosedBraidBand.angle,
      unknotTube, braidCurve, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, sub_zero, one_mul, zero_mul, add_zero, ← hk, ← hN,
      show 2 * π * (N : ℝ) * s = (N : ℝ) * (2 * π * s) by ring]
    simp [neg_add_rev, add_comm]
  rw [totalLinkingIntegral, Fintype.sum_subsingleton _ i₀, Fintype.sum_subsingleton _ i₀, hedge,
    hedge]
  have hT := gaussLinking_comp_mul_left two_pi_pos.ne' (2 * π)
    (fun x => braidCurve w k 0 (-(8⁻¹ * 1)) 0 ((N : ℝ) * x))
    (fun x => braidCurve w k 0 (-(8⁻¹ * -1)) 0 ((N : ℝ) * x))
  rw [div_self two_pi_pos.ne'] at hT
  rw [hT, Knot.linkingIntegral]
  convert h12 using 2
  · norm_num
  · norm_num
  · funext x
    simp [braidCurve, coords3_apply, upright, Knot.FramedLink.blackboard, closedBraid_apply, cyl,
      hN, hk]
  · funext x
    simp [braidCurve, coords3_apply, Knot.FramedLink.pushoff, upright, Knot.FramedLink.blackboard,
      closedBraid_apply, cyl, hN, hk]

end Homfly.Cables
