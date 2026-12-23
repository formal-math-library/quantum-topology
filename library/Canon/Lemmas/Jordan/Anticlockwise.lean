/-
Curves in the unit disc that run anticlockwise.
-/
import Canon.Lemmas.Braid.DiscTurn
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Topology.CircleOrderIso
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Order.Fin.Tuple

/-!
# Curves in the unit disc that run anticlockwise

A parametrized Jordan curve in the open unit disc runs anticlockwise when it is carried to a round
circle by a homeomorphism of the plane that moves only points of the open disc.

## Main definitions

* `Jordan.IsTurn`: homeomorphisms of the circle that preserve the orientation.
* `Jordan.IsAnticlockwise`: the curve runs anticlockwise.

## Main results

* `Jordan.IsTurn.exists_cone`: the cone on a homeomorphism of the circle, as the end of an isotopy.
* `Jordan.exists_orderIso_angles`: angles are moved to other angles in the same order.
* `Jordan.isAnticlockwise_circle`: round circles run anticlockwise.
* `Jordan.IsAnticlockwise.exists_homeomorph`: two anticlockwise curves are carried to each other.
-/

open Set Metric Topology
open scoped unitInterval Real

namespace Jordan

/-! ### Homeomorphisms of the circle -/

/-- The homeomorphism `ψ` of the circle preserves the orientation: it is covered by an increasing
map of the line. -/
def IsTurn (ψ : Circle ≃ₜ Circle) : Prop :=
  ∃ φ : ℝ ≃o ℝ, (∀ x, φ (x + 2 * π) = φ x + 2 * π) ∧ ∀ x, ψ (Circle.exp x) = Circle.exp (φ x)

/-- A composition of homeomorphisms of the circle that preserve the orientation does so. -/
theorem IsTurn.trans {ψ ψ' : Circle ≃ₜ Circle} (h : IsTurn ψ) (h' : IsTurn ψ') :
    IsTurn (ψ.trans ψ') := by
  obtain ⟨φ, h₁, h₂⟩ := h
  obtain ⟨φ', h₁', h₂'⟩ := h'
  exact ⟨φ.trans φ', fun x => by simp [h₁, h₁'], fun x => by simp [h₂, h₂']⟩

/-- The inverse of a homeomorphism of the circle that preserves the orientation does so. -/
theorem IsTurn.symm {ψ : Circle ≃ₜ Circle} (h : IsTurn ψ) : IsTurn ψ.symm := by
  obtain ⟨φ, h₁, h₂⟩ := h
  refine ⟨φ.symm, Circle.orderIso_symm_add_two_pi h₁, fun x => ?_⟩
  rw [ψ.symm_apply_eq, h₂, φ.apply_symm_apply]

/-- Rotations preserve the orientation of the circle. -/
theorem isTurn_mulLeft (u : Circle) : IsTurn (Homeomorph.mulLeft u) := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  exact ⟨OrderIso.addLeft s, fun x => by simp [add_assoc], fun x => by simp [Circle.exp_add]⟩

/-- **The cone on a homeomorphism of the circle** that preserves the orientation is the end of an
isotopy of the plane that preserves the distances from the origin; the isotopy can be chosen to be
the cone in the disc of any radius `r` and to move no point at distance `2 r` or more. -/
theorem IsTurn.exists_cone {ψ : Circle ≃ₜ Circle} (h : IsTurn ψ) {r : ℝ} (hr : 0 < r) :
    ∃ S : I → ℂ ≃ₜ ℂ, Continuous (fun p : I × ℂ => S p.1 p.2) ∧ S 0 = Homeomorph.refl ℂ ∧
      (∀ u z, ‖S u z‖ = ‖z‖) ∧ (∀ u z, 2 * r ≤ ‖z‖ → S u z = z) ∧
      ∀ ρ ∈ Icc 0 r, ∀ t : Circle, S 1 (ρ * t) = ρ * ψ t := by
  obtain ⟨φ, h₁, h₂⟩ := h
  obtain ⟨H, hH, hH0, hHt⟩ := Planar.exists_isotopy_of_orderIso φ h₁
  have h2r : ((2 * r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  set A : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ ((2 * r : ℝ) : ℂ) h2r with hAdef
  have hA : ∀ z, A z = (2 * r : ℝ) * z := fun z => rfl
  have hAs : ∀ z, A.symm z = ((2 * r : ℝ) : ℂ)⁻¹ * z := fun z => rfl
  have hS : ∀ (u : I) (ρ x : ℝ), 0 ≤ ρ → A (H u (A.symm (ρ * Circle.exp x))) =
      ρ * Circle.exp (x + u * max 0 (min 1 (2 - ρ / r)) * (φ x - x)) := by
    intro u ρ x hρ
    have e : A.symm (ρ * Circle.exp x) = ((ρ / (2 * r) : ℝ) : ℂ) * Complex.exp (x * Complex.I) := by
      rw [hAs, Circle.coe_exp]
      push_cast
      ring
    rw [e, hHt u _ x (by positivity), hA, Circle.coe_exp,
      show 2 * (ρ / (2 * r)) = ρ / r by field_simp, ← mul_assoc, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ (by positivity : (2 * r) ≠ 0)]
  have hpol : ∀ z : ℂ, z = (‖z‖ : ℝ) * Circle.exp z.arg := fun z => by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  refine ⟨fun u => A.symm.trans ((H u).trans A), ?_, ?_, fun u z => ?_, fun u z hz => ?_,
    fun ρ hρ t => ?_⟩
  · exact A.continuous.comp
      (hH.comp (continuous_fst.prodMk (A.symm.continuous.comp continuous_snd)))
  · ext z
    simp [hH0]
  · show ‖A (H u (A.symm z))‖ = ‖z‖
    conv_lhs => rw [hpol z]
    rw [hS u _ _ (norm_nonneg z), norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
  · show A (H u (A.symm z)) = z
    have : max 0 (min 1 (2 - ‖z‖ / r)) = 0 :=
      max_eq_left (min_le_of_right_le (by rw [sub_nonpos, le_div_iff₀ hr]; exact hz))
    conv_lhs => rw [hpol z]
    rw [hS u _ _ (norm_nonneg z), this, mul_zero, zero_mul, add_zero, ← hpol]
  · show A (H 1 (A.symm (ρ * t))) = ρ * ψ t
    obtain ⟨x, rfl⟩ := Circle.exp_surjective t
    have h1 : ρ / r ≤ 1 := (div_le_one hr).2 hρ.2
    have : max 0 (min 1 (2 - ρ / r)) = 1 := by
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    rw [hS 1 ρ x hρ.1, this, h₂]
    simp

/-! ### Angles -/

/-- Finitely many angles, in this order after the angle `0`, are continued by full turns. -/
theorem exists_turning_angles {n : ℕ} {α : Fin n → ℝ} (hα : StrictMono α)
    (hα' : ∀ j, α j ∈ Ioo 0 (2 * π)) :
    ∃ t : ℤ → ℝ, StrictMono t ∧ (∀ m, t (m + (n + 1 : ℕ)) = t m + 2 * π) ∧ t 0 = 0 ∧
      ∀ j : Fin n, t ((j : ℕ) + 1) = α j := by
  set a : Fin (n + 1) → ℝ := Fin.cons 0 α with ha
  have ham : StrictMono a := Fin.strictMono_cons.2 ⟨fun j => (hα' j).1, hα⟩
  have ha0 : ∀ i, 0 ≤ a i := Fin.cases le_rfl fun j => (hα' j).1.le
  have ha1 : ∀ i, a i < 2 * π := Fin.cases Real.two_pi_pos fun j => (hα' j).2
  have hN : (0 : ℤ) < (n + 1 : ℕ) := by positivity
  have hmod : ∀ m : ℤ, (m % (n + 1 : ℕ)).toNat < n + 1 := fun m => by
    have h1 := Int.emod_nonneg m hN.ne'
    have h2 := Int.emod_lt_of_pos m hN
    omega
  set t : ℤ → ℝ := fun m => a ⟨(m % (n + 1 : ℕ)).toNat, hmod m⟩ + (m / (n + 1 : ℕ) : ℤ) * (2 * π)
    with ht
  -- the values on the numbers with a given remainder
  have key : ∀ (q : ℤ) (r : ℕ) (hr : r < n + 1),
      t (r + (n + 1 : ℕ) * q) = a ⟨r, hr⟩ + q * (2 * π) := by
    intro q r hr
    obtain ⟨h1, h2⟩ := (Int.ediv_emod_unique (a := r + (n + 1 : ℕ) * q) (q := q) (r := r) hN).2
      ⟨rfl, by positivity, by exact_mod_cast hr⟩
    simp only [ht, h1, h2, Int.toNat_natCast]
  have hdec : ∀ m : ℤ, ∃ (q : ℤ) (r : ℕ), r < n + 1 ∧ m = r + (n + 1 : ℕ) * q := fun m =>
    ⟨m / (n + 1 : ℕ), (m % (n + 1 : ℕ)).toNat, hmod m, by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg m hN.ne'), Int.emod_add_mul_ediv]⟩
  refine ⟨t, strictMono_int_of_lt_succ fun m => ?_, fun m => ?_, ?_, fun j => ?_⟩
  · obtain ⟨q, r, hr, rfl⟩ := hdec m
    rcases Nat.lt_or_ge (r + 1) (n + 1) with h | h
    · have e : (r + (n + 1 : ℕ) * q + 1 : ℤ) = (r + 1 : ℕ) + (n + 1 : ℕ) * q := by push_cast; ring
      rw [e, key q r hr, key q (r + 1) h]
      have : a ⟨r, hr⟩ < a ⟨r + 1, h⟩ := ham (Fin.mk_lt_mk.2 (Nat.lt_succ_self r))
      linarith
    · have e : (r + (n + 1 : ℕ) * q + 1 : ℤ) = (0 : ℕ) + (n + 1 : ℕ) * (q + 1) := by
        have : r = n := by omega
        subst this
        push_cast
        ring
      rw [e, key q r hr, key (q + 1) 0 (Nat.succ_pos n)]
      push_cast
      linarith [ha1 ⟨r, hr⟩, ha0 ⟨0, Nat.succ_pos n⟩]
  · obtain ⟨q, r, hr, rfl⟩ := hdec m
    have e : (r + (n + 1 : ℕ) * q + (n + 1 : ℕ) : ℤ) = r + (n + 1 : ℕ) * (q + 1) := by ring
    rw [e, key q r hr, key (q + 1) r hr]
    push_cast
    ring
  · have := key 0 0 (Nat.succ_pos n)
    simpa [ha] using this
  · have h : t ((j + 1 : ℕ) + (n + 1 : ℕ) * 0) = a j.succ + (0 : ℤ) * (2 * π) := key 0 (j + 1) _
    simpa [ha] using h

/-- Angles between `0` and `2 π` are moved to as many angles in the same order by an increasing map
of the line that fixes `0` and commutes with full turns. -/
theorem exists_orderIso_angles {n : ℕ} {α β : Fin n → ℝ} (hα : StrictMono α) (hβ : StrictMono β)
    (hα' : ∀ j, α j ∈ Ioo 0 (2 * π)) (hβ' : ∀ j, β j ∈ Ioo 0 (2 * π)) :
    ∃ φ : ℝ ≃o ℝ, (∀ x, φ (x + 2 * π) = φ x + 2 * π) ∧ φ 0 = 0 ∧ ∀ j, φ (α j) = β j := by
  obtain ⟨t, ht, htn, ht0, htα⟩ := exists_turning_angles hα hα'
  obtain ⟨s, hs, hsn, hs0, hsβ⟩ := exists_turning_angles hβ hβ'
  obtain ⟨τ, hτ, hτn⟩ := Planar.exists_orderIso_of_int ht (Nat.succ_pos n) htn
  obtain ⟨τ', hτ', hτn'⟩ := Planar.exists_orderIso_of_int hs (Nat.succ_pos n) hsn
  have key : ∀ m, τ.symm (t m) = m := fun m => by rw [← hτ, τ.symm_apply_apply]
  refine ⟨τ.symm.trans τ', fun x => ?_, ?_, fun j => ?_⟩
  · have : τ.symm (x + 2 * π) = τ.symm x + (n + 1 : ℕ) := by
      rw [τ.symm_apply_eq, hτn, τ.apply_symm_apply]
    rw [OrderIso.trans_apply, this, hτn', OrderIso.trans_apply]
  · rw [OrderIso.trans_apply]
    conv_lhs => rw [← ht0]
    rw [key, hτ', hs0]
  · rw [OrderIso.trans_apply, ← htα, key, hτ', hsβ]

/-! ### Anticlockwise curves -/

/-- The parametrized curve `g` in the open unit disc runs anticlockwise: a homeomorphism of the
plane that moves only points of the open disc carries the circle of radius one half about the origin
to it. -/
def IsAnticlockwise (g : Circle → ℂ) : Prop :=
  ∃ H : ℂ ≃ₜ ℂ, (∀ z, 1 ≤ ‖z‖ → H z = z) ∧ ∀ t : Circle, H ((1 / 2 : ℝ) * t) = g t

/-- Two anticlockwise curves are carried to each other by a homeomorphism of the plane that moves
only points of the open unit disc. -/
theorem IsAnticlockwise.exists_homeomorph {g g' : Circle → ℂ} (h : IsAnticlockwise g)
    (h' : IsAnticlockwise g') :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z, 1 ≤ ‖z‖ → H z = z) ∧ ∀ t, H (g t) = g' t := by
  obtain ⟨H, h₁, h₂⟩ := h
  obtain ⟨H', h₁', h₂'⟩ := h'
  refine ⟨H.symm.trans H', fun z hz => ?_, fun t => ?_⟩
  · rw [Homeomorph.trans_apply, H.symm_apply_eq.2 (h₁ z hz).symm, h₁' z hz]
  · rw [Homeomorph.trans_apply, ← h₂, H.symm_apply_apply, h₂']

/-- A homeomorphism of the plane that moves only points of the open unit disc carries anticlockwise
curves to anticlockwise curves. -/
theorem IsAnticlockwise.comp {g : Circle → ℂ} (h : IsAnticlockwise g) {K : ℂ ≃ₜ ℂ}
    (hK : ∀ z, 1 ≤ ‖z‖ → K z = z) : IsAnticlockwise fun t => K (g t) := by
  obtain ⟨H, h₁, h₂⟩ := h
  exact ⟨H.trans K, fun z hz => by rw [Homeomorph.trans_apply, h₁ z hz, hK z hz],
    fun t => by rw [Homeomorph.trans_apply, h₂]⟩

/-- An anticlockwise curve is still anticlockwise after a change of the parameter that preserves the
orientation of the circle. -/
theorem IsAnticlockwise.comp_turn {g : Circle → ℂ} (h : IsAnticlockwise g) {ψ : Circle ≃ₜ Circle}
    (hψ : IsTurn ψ) : IsAnticlockwise fun t => g (ψ t) := by
  obtain ⟨H, h₁, h₂⟩ := h
  obtain ⟨S, -, -, -, hS, hSt⟩ := hψ.exists_cone (r := 1 / 2) (by norm_num)
  refine ⟨(S 1).trans H, fun z hz => ?_, fun t => ?_⟩
  · rw [Homeomorph.trans_apply, hS 1 z (by linarith), h₁ z hz]
  · rw [Homeomorph.trans_apply, hSt _ ⟨by norm_num, le_rfl⟩, h₂]

/-- A homeomorphism of the plane that preserves the distances from the origin and the orientation of
the circle of radius one half carries anticlockwise curves to anticlockwise curves. -/
theorem IsAnticlockwise.comp_cone {g : Circle → ℂ} (h : IsAnticlockwise g) {T : ℂ ≃ₜ ℂ}
    (hT : ∀ z, ‖T z‖ = ‖z‖) {ψ : Circle ≃ₜ Circle} (hψ : IsTurn ψ)
    (hTψ : ∀ t : Circle, T ((1 / 2 : ℝ) * t) = (1 / 2 : ℝ) * ψ t) :
    IsAnticlockwise fun t => T (g t) := by
  obtain ⟨H, h₁, h₂⟩ := h
  have h : IsAnticlockwise fun t : Circle => T (H (T.symm ((1 / 2 : ℝ) * t))) := by
    refine ⟨T.symm.trans (H.trans T), fun z hz => ?_, fun t => rfl⟩
    have : 1 ≤ ‖T.symm z‖ := by rwa [← hT, T.apply_symm_apply]
    simp only [Homeomorph.trans_apply]
    rw [h₁ _ this, T.apply_symm_apply]
  have h' := h.comp_turn hψ
  simp only [← hTψ, T.symm_apply_apply, h₂] at h'
  exact h'

/-- Round circles in the open unit disc run anticlockwise. -/
theorem isAnticlockwise_circle {m a : ℂ} (ha : a ≠ 0) (hma : ‖m‖ + ‖a‖ < 1) :
    IsAnticlockwise fun t => m + a * t := by
  have hr : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hr1 : ‖a‖ < 1 := by linarith [norm_nonneg m]
  -- the circle about the origin
  have h₁ : IsAnticlockwise fun t : Circle => ((‖a‖ : ℝ) : ℂ) * t := by
    have h0 : ∀ {ρ r : ℝ}, 0 < ρ → radialProfile ρ r 1 0 = 0 := fun hρ => by
      rw [radialProfile_of_le hρ.le, mul_zero]
    have hh : (0 : ℝ) < 1 / 2 := by norm_num
    have hh1 : (1 / 2 : ℝ) < 1 := by norm_num
    refine ⟨Schoenflies.radialHomeo 0 (radialProfile (1 / 2) ‖a‖ 1) (radialProfile ‖a‖ (1 / 2) 1)
      (continuous_radialProfile hh hh1) (continuous_radialProfile hr hr1) (h0 hh) (h0 hr)
      (fun s hs => radialProfile_nonneg hh hh1 hr hr1 hs)
      (fun s hs => radialProfile_nonneg hr hr1 hh hh1 hs)
      (fun s _ => radialProfile_radialProfile hh hh1 hr hr1 s)
      (fun s _ => radialProfile_radialProfile hr hr1 hh hh1 s), fun z hz => ?_, fun t => ?_⟩
    · refine Schoenflies.radialFun_eq_self ?_
      rw [sub_zero]
      exact radialProfile_of_ge hh1 hz
    · have hn : ‖((1 / 2 : ℝ) : ℂ) * t‖ = 1 / 2 := norm_ofReal_mul_circle hh.le t
      show Schoenflies.radialFun 0 (radialProfile (1 / 2) ‖a‖ 1) _ = _
      rw [Schoenflies.radialFun, sub_zero, hn, radialProfile_of_le le_rfl, Complex.real_smul]
      push_cast
      ring
  -- turned
  have h₂ : IsAnticlockwise fun t : Circle => a * t := by
    obtain ⟨u, hu⟩ : ∃ u : Circle, a = (‖a‖ : ℝ) * u :=
      ⟨Circle.exp a.arg, by rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩
    have := h₁.comp_turn (isTurn_mulLeft u)
    simp only [Homeomorph.coe_mulLeft, Circle.coe_mul, ← mul_assoc, ← hu] at this
    exact this
  -- shifted
  set v : ℂ := ((1 - ‖a‖ : ℝ) : ℂ)⁻¹ * m with hv
  have hv1 : ‖v‖ < 1 := by
    rw [hv, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      inv_mul_lt_one₀ (by linarith)]
    linarith
  set f : ℂ → ℂ := fun z => z + (max (1 - ‖z‖) 0 : ℝ) * v with hf
  have hfa : ApproximatesLinearOn f (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) univ ‖v‖₊ := by
    intro z _ w _
    have e : f z - f w - (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) (z - w) =
        ((max (1 - ‖z‖) 0 - max (1 - ‖w‖) 0 : ℝ) : ℂ) * v := by
      simp only [hf, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_real, mul_comm, coe_nnnorm, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs _ _ _).trans ?_) (norm_nonneg v)
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact abs_norm_sub_norm_le z w
  have hv' : Subsingleton ℂ ∨
      ‖v‖₊ < ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    refine Or.inr ?_
    have : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 := by
      rw [← NNReal.coe_inj]
      exact ContinuousLinearMap.norm_id
    rw [this, inv_one, ← NNReal.coe_lt_coe]
    exact hv1
  have h₃ := h₂.comp (K := hfa.toHomeomorph f hv') fun z hz => by
    show z + _ = z
    rw [max_eq_right (by linarith), Complex.ofReal_zero, zero_mul, add_zero]
  convert h₃ using 2 with t
  show m + a * t = a * t + ((max (1 - ‖a * t‖) 0 : ℝ) : ℂ) * v
  rw [norm_mul, Circle.norm_coe, mul_one, max_eq_left (by linarith), hv, mul_inv_cancel_left₀
    (Complex.ofReal_ne_zero.2 (by linarith)), add_comm]

end Jordan
