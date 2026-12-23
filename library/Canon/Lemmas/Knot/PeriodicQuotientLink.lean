/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Knot.AxisPower
import Canon.Lemmas.Knot.PeriodicParameters
import Mathlib.Algebra.Field.ZMod
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The quotient of a link by a rotation of prime order

A link off the vertical axis that a rotation of prime order `p` about the axis carries to itself,
keeping the directions, has as image under `(z, h) ↦ (z ^ p, h)` a link, whose components are the
orbits of components; each component of the link runs `1` or `p` times along its image.

## Main results

* `Knot.exists_iterate_rotZ_eq`: points with one image downstairs differ by a power of the
  rotation.
* `Knot.perm_pow_eq_one_of_rotation`: the permutation of the components has order dividing `p`.
* `Knot.exists_quotient_link`: the quotient link.
-/

open scoped Manifold ContDiff

namespace Knot

variable {n p : ℕ} {θ : ℝ}

/-- The powers of the rotation in the horizontal coordinate. -/
theorem horiz_rotZ_iterate (θ : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    horiz ((rotZ θ)^[m] x) = Complex.exp (θ * Complex.I) ^ m * horiz x ∧
      (rotZ θ)^[m] x 2 = x 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', horiz_rotZ, ih.1, rotZ_apply_two, ih.2, pow_succ', mul_assoc]
    exact ⟨rfl, rfl⟩

/-- The powers of the rotation of order dividing `p` do not change the image downstairs. -/
theorem axisPow_rotZ_iterate (hθ : Complex.exp (θ * Complex.I) ^ p = 1) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) : axisPow p ((rotZ θ)^[m] x) = axisPow p x := by
  obtain ⟨h1, h2⟩ := horiz_rotZ_iterate θ m x
  rw [axisPow, axisPow, h1, h2, mul_pow, ← pow_mul, mul_comm m, pow_mul, hθ, one_pow, one_mul]

/-- Off the axis, points with one image downstairs differ by a power of the rotation of prime
order. -/
theorem exists_iterate_rotZ_eq (hp : p.Prime) (hθ : Complex.exp (θ * Complex.I) ^ p = 1)
    (hθ1 : Complex.exp (θ * Complex.I) ≠ 1) {x y : EuclideanSpace ℝ (Fin 3)} (hx : horiz x ≠ 0)
    (h : axisPow p x = axisPow p y) : ∃ m < p, (rotZ θ)^[m] x = y := by
  have h1 := congrArg horiz h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [horiz_axisPow, axisPow_apply_two] at h1 h2
  have hζ : IsPrimitiveRoot (Complex.exp (θ * Complex.I)) p := by
    have := Fact.mk hp
    have h := orderOf_eq_prime hθ hθ1
    rw [← h]
    exact IsPrimitiveRoot.orderOf _
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨m, hm, hm'⟩ := hζ.eq_pow_of_pow_eq_one (ξ := horiz y / horiz x)
    (by rw [div_pow, ← h1, div_self (pow_ne_zero _ hx)])
  refine ⟨m, hm, ?_⟩
  obtain ⟨g1, g2⟩ := horiz_rotZ_iterate θ m x
  exact eq_of_horiz_eq (by rw [g1, hm', div_mul_cancel₀ _ hx]) (g2.trans h2)

/-- A power of a rotation of prime order that fixes a point off the axis is the identity. -/
theorem dvd_of_iterate_rotZ_eq (hp : p.Prime) (hθ : Complex.exp (θ * Complex.I) ^ p = 1)
    (hθ1 : Complex.exp (θ * Complex.I) ≠ 1) {x : EuclideanSpace ℝ (Fin 3)} (hx : horiz x ≠ 0)
    {m : ℕ} (h : (rotZ θ)^[m] x = x) : p ∣ m := by
  have := Fact.mk hp
  rw [← orderOf_eq_prime hθ hθ1, orderOf_dvd_iff_pow_eq_one]
  have h1 := (horiz_rotZ_iterate θ m x).1
  rw [h] at h1
  exact mul_right_cancel₀ hx (h1.symm.trans (one_mul _).symm)

variable {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {π : Equiv.Perm (Fin n)} {φ : Fin n → ℝ → ℝ}

/-- The powers of a symmetry of a link. -/
theorem exists_iterate_symmetry (hsym : ∀ i t, rotZ θ (L i t) = L (π i) (φ i t))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) (m : ℕ) (i : Fin n) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ t, 0 < deriv Φ t) ∧
      (∀ t, Φ (t + 2 * Real.pi) = Φ t + 2 * Real.pi) ∧
      (π i = i → Φ = (φ i)^[m]) ∧
      ∀ t, (rotZ θ)^[m] (L i t) = L ((⇑π)^[m] i) (Φ t) := by
  induction m with
  | zero => exact ⟨id, contDiff_id, fun t => by simp, fun t => rfl, fun _ => rfl, fun t => rfl⟩
  | succ m ih =>
    obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := ih
    refine ⟨φ ((⇑π)^[m] i) ∘ Φ, (hφ _).comp h1, fun t => ?_, fun t => ?_, fun hi => ?_,
      fun t => ?_⟩
    · rw [deriv_comp t ((hφ _).differentiable (by simp) _) (h1.differentiable (by simp) _)]
      exact mul_pos (hpos _ _) (h2 t)
    · simp only [Function.comp_apply, h3, hper]
    · rw [Function.iterate_fixed hi m, Function.iterate_succ', h4 hi]
    · rw [Function.iterate_succ_apply', h5, hsym, Function.iterate_succ_apply']
      rfl

/-- The permutation of the components has order dividing `p`. -/
theorem perm_pow_eq_one_of_rotation (hθ : Complex.exp (θ * Complex.I) ^ p = 1)
    (hsym : ∀ i t, rotZ θ (L i t) = L (π i) (φ i t))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) : π ^ p = 1 := by
  refine Equiv.ext fun i => ?_
  obtain ⟨Φ, -, -, -, -, h⟩ := exists_iterate_symmetry hsym hφ hpos hper p i
  obtain ⟨h1, h2⟩ := horiz_rotZ_iterate θ p (L i 0)
  rw [hθ, one_mul] at h1
  have h0 := h 0
  rw [eq_of_horiz_eq h1 h2] at h0
  rw [← Equiv.Perm.iterate_eq_pow]
  exact (L.injective h0).1.symm

/-- The parameter of a component in the quotient: a component that is carried to itself runs `p`
times along its image, and one that is not, once. -/
theorem exists_orbit_parameter (hp : p.Prime) (hθ : Complex.exp (θ * Complex.I) ^ p = 1)
    (hθ1 : Complex.exp (θ * Complex.I) ≠ 1) (hL : ∀ i t, horiz (L i t) ≠ 0)
    (hsym : ∀ i t, rotZ θ (L i t) = L (π i) (φ i t))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) (i : Fin n) :
    ∃ (ψ : ℝ → ℝ) (N : ℕ), ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ Function.Surjective ψ ∧
      (∀ t, ψ (t + 2 * Real.pi) = ψ t + N * (2 * Real.pi)) ∧
      ∀ s t, axisPow p (L i s) = axisPow p (L i t) ↔ ∃ e : ℤ, ψ s - ψ t = e * (2 * Real.pi) := by
  have hπp := perm_pow_eq_one_of_rotation hθ hsym hφ hpos hper
  by_cases hi : π i = i
  · obtain ⟨Φ, hΦ1, -, -, hΦ4, hΦ⟩ := exists_iterate_symmetry hsym hφ hpos hper p i
    rw [hΦ4 hi] at hΦ hΦ1
    have hround : ∀ t, L i ((φ i)^[p] t) = L i t := fun t => by
      have h := hΦ t
      obtain ⟨h1, h2⟩ := horiz_rotZ_iterate θ p (L i t)
      rw [hθ, one_mul] at h1
      rw [eq_of_horiz_eq h1 h2, Function.iterate_fixed hi] at h
      exact h.symm
    obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ t, (φ i)^[p] t = t + m * (2 * Real.pi) := by
      set f : ℝ → ℝ := fun t => ((φ i)^[p] t - t) / (2 * Real.pi) with hf
      have hint : ∀ t, f t ∈ Set.range ((↑) : ℤ → ℝ) := fun t => by
        obtain ⟨-, k, hk⟩ := L.injective (hround t)
        exact ⟨k, by rw [hf]; simp only; rw [hk, mul_div_cancel_right₀ _ (by positivity)]⟩
      choose g hg using hint
      have hgc : Continuous g := by
        rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff,
          show ((↑) : ℤ → ℝ) ∘ g = f from funext hg]
        exact (hΦ1.continuous.sub continuous_id).div_const _
      refine ⟨g 0, fun t => ?_⟩
      have hgt := hg t
      rw [PreconnectedSpace.constant inferInstance hgc (y := 0), hf] at hgt
      simp only at hgt
      rw [eq_div_iff (by positivity)] at hgt
      linarith
    obtain ⟨ψ, h1, h2, h3, h4, h5⟩ :=
      exists_sum_parameter (hφ i) (hpos i) (hper i) hp.ne_zero hm
    have hψφ : ∀ (c : ℕ) t, ψ ((φ i)^[c] t) = ψ t + (c * m : ℤ) * (2 * Real.pi) := by
      intro c t
      induction c with
      | zero => simp
      | succ c ih =>
        rw [Function.iterate_succ_apply', h5, ih]
        push_cast
        ring
    have hψz := apply_add_int_period (f := ψ) (n := p) (by exact_mod_cast h4)
    have hrot : ∀ (c : ℕ) t, (rotZ θ)^[c] (L i t) = L i ((φ i)^[c] t) := fun c t => by
      obtain ⟨Ψ, -, -, -, hΨ4, hΨ⟩ := exists_iterate_symmetry hsym hφ hpos hper c i
      rw [hΨ, hΨ4 hi, Function.iterate_fixed hi]
    have hpm : ¬ (p : ℤ) ∣ m := by
      rintro ⟨b, rfl⟩
      have hs := exists_apply_eq_add_of_iterate (strictMono_of_deriv_pos (hpos i)) (hper i)
        hp.ne_zero hm 0
      have h1 := hrot 1 0
      rw [Function.iterate_one, Function.iterate_one, hs, zero_add] at h1
      have h2 := (L.periodic i).int_mul b 0
      rw [zero_add] at h2
      exact hp.not_dvd_one (dvd_of_iterate_rotZ_eq hp hθ hθ1 (hL i 0) (m := 1)
        (by rw [Function.iterate_one, h1, h2]))
    refine ⟨ψ, p, h1, h2, h3, h4, fun s t => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨c, -, hc⟩ := exists_iterate_rotZ_eq hp hθ hθ1 (hL i t) h.symm
      rw [hrot] at hc
      obtain ⟨-, k, hk⟩ := L.injective hc.symm
      refine ⟨c * m + k * p, ?_⟩
      rw [sub_eq_iff_eq_add'.1 hk, hψz, hψφ]
      push_cast
      ring
    · rintro ⟨e, he⟩
      have := Fact.mk hp
      have hm0 : (m : ZMod p) ≠ 0 := fun h => hpm ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).1 h)
      obtain ⟨b, hb⟩ : (p : ℤ) ∣ e - (((e : ZMod p) / (m : ZMod p)).val : ℤ) * m := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hm0, sub_self]
      set c := ((e : ZMod p) / (m : ZMod p)).val
      have hs : s = (φ i)^[c] t + b * (2 * Real.pi) := by
        refine (strictMono_of_deriv_pos h2).injective ?_
        rw [hψz, hψφ, sub_eq_iff_eq_add'.1 he, show e = c * m + p * b by linarith]
        push_cast
        ring
      rw [hs, (L.periodic i).int_mul b, ← hrot, axisPow_rotZ_iterate hθ]
  · refine ⟨id, 1, contDiff_id, fun t => by simp, Function.surjective_id, fun t => by simp,
      fun s t => ⟨fun h => ?_, fun ⟨e, he⟩ => ?_⟩⟩
    · obtain ⟨c, hcp, hc⟩ := exists_iterate_rotZ_eq hp hθ hθ1 (hL i t) h.symm
      obtain ⟨Ψ, -, -, -, -, hΨ⟩ := exists_iterate_symmetry hsym hφ hpos hper c i
      have hci : Function.IsPeriodicPt π c i := (L.injective ((hΨ t).symm.trans hc)).1
      have hpi : Function.IsPeriodicPt π p i := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow, hπp,
          Equiv.Perm.one_apply]
      rcases hp.eq_one_or_self_of_dvd _ hpi.minimalPeriod_dvd with h1 | h1
      · exact absurd (Function.minimalPeriod_eq_one_iff_isFixedPt.1 h1) hi
      · have hd := hci.minimalPeriod_dvd
        rw [h1] at hd
        obtain rfl := Nat.eq_zero_of_dvd_of_lt hd hcp
        exact (L.injective (hc.symm.trans rfl)).2
    · simp only [id_eq] at he
      rw [sub_eq_iff_eq_add'.1 he, (L.periodic i).int_mul e]

/-- **The quotient link.**  The image of a link off the axis with a symmetry of prime order `p`
under `(z, h) ↦ (z ^ p, h)` is a link; its components are the orbits of the components. -/
theorem exists_quotient_link (hp : p.Prime) (hθ : Complex.exp (θ * Complex.I) ^ p = 1)
    (hθ1 : Complex.exp (θ * Complex.I) ≠ 1) (hL : ∀ i t, horiz (L i t) ≠ 0)
    (hsym : ∀ i t, rotZ θ (L i t) = L (π i) (φ i t))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    ∃ (k : ℕ) (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
      (κ : Fin n → Fin k) (ψ : Fin n → ℝ → ℝ),
      Function.Surjective κ ∧ (∀ i, κ (π i) = κ i) ∧
      (∀ i j, κ i = κ j → ∃ m, (⇑π)^[m] i = j) ∧
      (∀ i t, axisPow p (L i t) = L' (κ i) (ψ i t)) ∧
      ∀ i, ContDiff ℝ ∞ (ψ i) ∧ (∀ t, 0 < deriv (ψ i) t) ∧ Function.Surjective (ψ i) ∧
        ∃ N : ℤ, ∀ t, ψ i (t + 2 * Real.pi) = ψ i t + N * (2 * Real.pi) := by
  classical
  choose η N hη1 hη2 hη3 hη4 hη5 using exists_orbit_parameter hp hθ hθ1 hL hsym hφ hpos hper
  let S := Equiv.Perm.SameCycle.setoid π
  let ε := Fintype.equivFin (Quotient S)
  set κ : Fin n → Fin (Fintype.card (Quotient S)) := fun i => ε ⟦i⟧ with hκ
  set r : Fin (Fintype.card (Quotient S)) → Fin n := fun c => (ε.symm c).out with hr
  have hκr : ∀ c, κ (r c) = c := fun c => by simp [hκ, hr]
  have hfib : ∀ i j, κ i = κ j → ∃ m, (⇑π)^[m] i = j := fun i j h => by
    obtain ⟨m, -, hm⟩ := (Quotient.exact (ε.injective h) : π.SameCycle i j).exists_pow_eq'
    exact ⟨m, by rw [Equiv.Perm.iterate_eq_pow, hm]⟩
  set inv : Fin (Fintype.card (Quotient S)) → ℝ → ℝ :=
    fun c => Function.invFun (η (r c)) with hinv
  have hwinv : ∀ c x, η (r c) (inv c x) = x :=
    fun c x => MonotoneInterpolation.apply_invFun (hη3 _ x)
  have hinvd : ∀ c, ContDiff ℝ ∞ (inv c) ∧ ∀ x, 0 < deriv (inv c) x := fun c =>
    ⟨contDiff_iff_contDiffAt.2 fun x =>
      MonotoneInterpolation.contDiffAt_invFun (hη1 _) (hη2 _) (hη3 _ x),
      fun x => MonotoneInterpolation.deriv_invFun_pos (hη1 _) (hη2 _) (hη3 _ x)⟩
  set Γ : Fin (Fintype.card (Quotient S)) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun c x => axisPow p (L (r c) (inv c x)) with hΓ
  have hsm : ∀ c, ContDiff ℝ ∞ (Γ c) := fun c =>
    ((contDiff_axisPow p).comp (L.contDiff _)).comp (hinvd c).1
  have hperΓ : ∀ c, Function.Periodic (Γ c) (2 * Real.pi) := fun c x =>
    (hη5 _ _ _).2 ⟨1, by rw [hwinv, hwinv]; push_cast; ring⟩
  have hne : ∀ c x, deriv (Γ c) x ≠ 0 := fun c x h0 => by
    have h1 := (hasDerivAt_axisPow_comp p (((L.contDiff (r c)).differentiable (by simp)
      (inv c x)).hasDerivAt)).scomp x (((hinvd c).1.differentiable (by simp) x).hasDerivAt)
    rw [show deriv (Γ c) x = _ from h1.deriv, smul_eq_zero] at h0
    exact ofHoriz_axisPow_deriv_ne_zero hp.ne_zero (hL _ _) (L.deriv_ne_zero _ _)
      (h0.resolve_left ((hinvd c).2 x).ne')
  have hinj : ∀ c c' x y, Γ c x = Γ c' y → c = c' ∧ ∃ e : ℤ, x - y = e * (2 * Real.pi) := by
    intro c c' x y h
    obtain ⟨m, -, hm⟩ := exists_iterate_rotZ_eq hp hθ hθ1 (hL _ _) h
    obtain ⟨Ψ, -, -, -, -, hΨ⟩ := exists_iterate_symmetry hsym hφ hpos hper m (r c)
    rw [hΨ] at hm
    have hκm : ∀ (m : ℕ) i, κ ((⇑π)^[m] i) = κ i := fun m i => congrArg ε (Quotient.sound
      (show π.SameCycle ((⇑π)^[m] i) i by
        rw [Equiv.Perm.iterate_eq_pow]
        exact (Equiv.Perm.sameCycle_pow_left).2 (Equiv.Perm.SameCycle.refl _ _)))
    obtain rfl : c = c' := by rw [← hκr c, ← hκm m, (L.injective hm).1, hκr]
    obtain ⟨e, he⟩ := (hη5 _ _ _).1 h
    rw [hwinv, hwinv] at he
    exact ⟨rfl, e, he⟩
  set L' := Link.ofContDiff Γ hsm hperΓ hne hinj
  have hstep : ∀ i, ∃ ψ : ℝ → ℝ, (∀ t, axisPow p (L i t) = L' (κ i) (ψ t)) ∧
      ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ Function.Surjective ψ ∧
      ∃ N : ℤ, ∀ t, ψ (t + 2 * Real.pi) = ψ t + N * (2 * Real.pi) := by
    intro i
    obtain ⟨m, hm⟩ := hfib i (r (κ i)) (hκr _).symm
    obtain ⟨Φ, hΦ1, hΦ2, hΦ3, -, hΦ⟩ := exists_iterate_symmetry hsym hφ hpos hper m i
    refine ⟨η (r (κ i)) ∘ Φ, fun t => ?_, (hη1 _).comp hΦ1, fun t => ?_,
      (hη3 _).comp (surjective_of_add_period hΦ1.continuous one_ne_zero (by simpa using hΦ3)),
      N (r (κ i)), fun t => ?_⟩
    · rw [← axisPow_rotZ_iterate hθ m, hΦ, hm]
      show _ = axisPow p (L _ (inv _ _))
      simp only [Function.comp_apply, hinv]
      rw [MonotoneInterpolation.invFun_apply (hη2 _)]
    · rw [deriv_comp t ((hη1 _).differentiable (by simp) _) (hΦ1.differentiable (by simp) _)]
      exact mul_pos (hη2 _ _) (hΦ2 t)
    · simp only [Function.comp_apply, hΦ3, hη4]
      push_cast
      rfl
  choose ψ hψ hψ' using hstep
  refine ⟨_, L', κ, ψ, fun c => ⟨r c, hκr c⟩, fun i => ?_, hfib, hψ, hψ'⟩
  exact congrArg ε (Quotient.sound (show π.SameCycle (π i) i from
    Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)))

end Knot
