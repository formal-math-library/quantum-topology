/-
The closure of a string link with upward components.
-/
import Canon.Lemmas.Braid.BraidedFamily
import Canon.Lemmas.FloerLinks.GrigsbyNi.ClosureExists

/-!
# The upward closure of a string link

A string link with matched ends has a closure whose components all run upwards: each winds as
often around the axis as it has strands, and passes the half-plane of angle zero only in the
positive direction.

## Main results

* `FloerLinks.GrigsbyNi.Braiding.exists_upward_closedStrands`: the link of closing data.
-/

open Knot Braid.ClosedBraid Set Real
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Braiding

variable {n : ℕ} (D : ClosingData n)

/-- The closed strands pass a whole height only at whole parameters, rising. -/
theorem deriv_height_pos_of_height_int (i : Fin n) {s : ℝ} {j : ℤ}
    (h : (D.curve 0 i s).2 = j) : 0 < (deriv (D.curve 0 i) s).2 := by
  suffices hs : Int.fract s = 0 by
    rw [show s = ((⌊s⌋ : ℤ) : ℝ) by linarith [Int.fract_add_floor s], D.deriv_curve_snd_seam]
    exact D.lineSlope_pos 0
  by_contra hne
  have hb := (D.slopeZone 0 ((D.next ^ ⌊s⌋) i)).blend_mem_Ioo
    ⟨(Int.fract_nonneg s).lt_of_ne (Ne.symm hne), Int.fract_lt_one s⟩
  have he : (D.curve 0 i s).2 = blendHeight D.eps (D.lineSlope 0)
      (fun x => (D.family.arc (ClosingData.mainTime 0) ((D.next ^ ⌊s⌋) i) x).2) (Int.fract s) +
        ⌊s⌋ := rfl
  rw [h] at he
  have h1 : (⌊s⌋ : ℝ) < j := by linarith [hb.1]
  have h2 : (j : ℝ) < ((⌊s⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith [hb.2]
  have h1' : ⌊s⌋ < j := by exact_mod_cast h1
  have h2' : j < ⌊s⌋ + 1 := by exact_mod_cast h2
  omega

/-- On the ray of angle zero of a rising point of `D × I` the image moves counterclockwise. -/
theorem deriv_closureMap_one_pos {e : ℝ → ℂ × ℝ} {t : ℝ} (hd : DifferentiableAt ℝ e t)
    (he : ‖(e t).1‖ < 1) (h1 : closureMap (e t) 1 = 0) (h0 : 0 < closureMap (e t) 0)
    (hrise : ∀ j : ℤ, (e t).2 = j → 0 < (deriv e t).2) :
    0 < deriv (fun s => closureMap (e s)) t 1 := by
  have hR := closureRadius_pos he
  change (3 / 2 + (e t).1.re / 2) * sin (2 * π * (e t).2) = 0 at h1
  change 0 < (3 / 2 + (e t).1.re / 2) * cos (2 * π * (e t).2) at h0
  have hsin : sin (2 * π * (e t).2) = 0 := (mul_eq_zero.1 h1).resolve_left hR.ne'
  have hcos : 0 < cos (2 * π * (e t).2) := (mul_pos_iff_of_pos_left hR).1 h0
  have hcos1 : cos (2 * π * (e t).2) = 1 := by
    rcases (sin_eq_zero_iff_cos_eq).1 hsin with h | h
    · exact h
    · linarith
  obtain ⟨j, hj⟩ := (cos_eq_one_iff _).1 hcos1
  have hint : (e t).2 = j := by
    have := mul_left_cancel₀ two_pi_pos.ne' (show 2 * π * (e t).2 = 2 * π * (j : ℝ) by linarith)
    exact this
  have hclo : DifferentiableAt ℝ closureMap (e t) :=
    contDiff_closureMap.differentiable (by simp) _
  have hall := (hclo.comp t hd).hasDerivAt
  have hy := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hall
  have hre : HasDerivAt (fun s => (e s).1.re) (deriv e t).1.re t :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt.comp_hasDerivAt t
      hd.hasDerivAt
  have hh : HasDerivAt (fun s => (e s).2) (deriv e t).2 t :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  have hy' : HasDerivAt (fun s => (3 / 2 + (e s).1.re / 2) * sin (2 * π * (e s).2))
      ((deriv e t).1.re / 2 * sin (2 * π * (e t).2) + (3 / 2 + (e t).1.re / 2) *
        (cos (2 * π * (e t).2) * (2 * π * (deriv e t).2))) t :=
    ((hre.div_const 2).const_add _).mul ((hh.const_mul (2 * π)).sin)
  have heq : deriv (fun s => closureMap (e s)) t 1 = _ := hy.unique hy'
  rw [heq, hsin, hcos1, mul_zero, zero_add, one_mul]
  have := hrise j hint
  positivity

/-- **The closed strands run upwards.**  The closed strands of closing data form an annular link
that passes the half-plane of angle zero counterclockwise only and winds `n` times around the axis
in all, each component at least once. -/
theorem exists_upward_closedStrands :
    ∃ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (numCycles D.strandFamily.next))
      (d : Fin (numCycles D.strandFamily.next) → ℕ)
      (θ : Fin (numCycles D.strandFamily.next) → ℝ → ℝ),
      (∀ a t, L a t = closedStrand D.strandFamily (cycleMin D.strandFamily.next a) t) ∧
      L.carrier = closureMap '' D.strandFamily.carrier 0 ∧
      L.IsAnnular ∧ (∀ i, 0 < d i) ∧
      (∀ i t, L i t 1 = 0 → 0 < L i t 0 → 0 < deriv (L i) t 1) ∧
      (∀ i, Continuous (θ i)) ∧ (∀ i t, θ i (t + 2 * π) = θ i t + d i * (2 * π)) ∧
      (∀ i t, ∃ r > 0, L i t 0 = r * cos (θ i t) ∧ L i t 1 = r * sin (θ i t)) ∧
      ∑ i, d i = n := by
  set E := D.strandFamily
  have hf := existsUnique_sameCycle_cycleMin E.next
  set f := cycleMin E.next
  set c : Fin (numCycles E.next) → ℝ := fun a =>
    (Function.minimalPeriod E.next (f a) : ℝ) / (2 * π) with hc
  refine ⟨Link.ofContDiff (fun a => closedStrand E (f a))
      (fun a => contDiff_closedStrand E (f a)) (fun a => periodic_closedStrand E (f a))
      (fun a t => deriv_closedStrand_ne_zero E (f a) t)
      (fun a b s t h => closedStrand_eq_imp E hf h),
    fun a => Function.minimalPeriod E.next (f a),
    fun a t => 2 * π * (E.curve 0 (f a) (c a * t)).2, fun _ _ => rfl, ?_,
    fun a t => closureMap_mem_thickenedAnnulus (E.mem_disc _ _ _),
    fun a => minimalPeriod_pos E.next (f a), fun a t h1 h0 => ?_,
    fun a => ?_, fun a t => ?_, fun a t => ⟨3 / 2 + (E.curve 0 (f a) (c a * t)).1.re / 2,
      closureRadius_pos (E.mem_disc _ _ _), rfl, rfl⟩,
    Braid.sum_minimalPeriod E.next f hf⟩
  · refine Subset.antisymm (iUnion_subset fun a => ?_) fun q hq => ?_
    · rintro _ ⟨t, rfl⟩
      exact E.mem_image_carrier_iff.2 ⟨_, _, rfl⟩
    · obtain ⟨i, s, rfl⟩ := E.mem_image_carrier_iff.1 hq
      obtain ⟨a, ⟨k, hk⟩, -⟩ := hf i
      refine mem_iUnion.2 ⟨a, (c a)⁻¹ * (s + k), ?_⟩
      show E.point 0 (f a) (c a * ((c a)⁻¹ * (s + k))) = _
      have : c a ≠ 0 := div_ne_zero (Nat.cast_ne_zero.2 (minimalPeriod_pos E.next (f a)).ne')
        two_pi_pos.ne'
      rw [mul_inv_cancel_left₀ this, E.point_add_int, hk]
  · show 0 < deriv (fun s => closureMap (E.curve 0 (f a) (c a * s))) t 1
    have hc0 : 0 < c a := div_pos (Nat.cast_pos.2 (minimalPeriod_pos E.next (f a))) two_pi_pos
    refine deriv_closureMap_one_pos (e := fun s => E.curve 0 (f a) (c a * s))
      (((E.contDiff_curve 0 (f a)).comp (contDiff_const.mul contDiff_id)).differentiable
        (by simp) t) (E.mem_disc _ _ _) h1 h0 fun j hj => ?_
    rw [deriv_comp_mul_left (c a) (E.curve 0 (f a)), Prod.smul_snd, smul_eq_mul]
    exact mul_pos hc0 (deriv_height_pos_of_height_int D (f a) hj)
  · exact continuous_const.mul (continuous_snd.comp
      ((E.contDiff_curve 0 (f a)).continuous.comp (continuous_const.mul continuous_id)))
  · have h := E.curve_add_int 0 (Function.minimalPeriod E.next (f a) : ℤ) (f a) (c a * t)
    have e : c a * (t + 2 * π) = c a * t + ((Function.minimalPeriod E.next (f a) : ℤ) : ℝ) := by
      simp only [hc]
      field_simp
      push_cast
      ring
    rw [zpow_natCast, pow_minimalPeriod_apply] at h
    simp only [e, h]
    push_cast
    ring

end FloerLinks.GrigsbyNi.Braiding

end
