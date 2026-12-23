/-
The recursion of the generating functions of the Jucys–Murphy elements of a tower.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Engine.JucysMurphy
import Canon.Lemmas.KazhdanWenzl.BCD.Engine.Resolvent
import Canon.Lemmas.KazhdanWenzl.BCD.ParamScale

/-!
# The recursion of the generating functions

Let `R`, `R'` be the inverses of `u - jm n` and `u - jm (n + 1)`. If `jm n` acts on `x` by the
number `v` and the expectation of `R` acts on it by `p`, then the expectation of `R'` acts on it
by `(p + shift u) * factor v u - shift u`.

## Main results

* `TubaWenzl.Tower.cond_resolvent_mul`: this, at one number `u`.
* `TubaWenzl.Tower.eventually_cond_gen`: the same for all but finitely many `u`.
-/

open Filter

namespace TubaWenzl

universe u v

variable {k : Type u} [Field k]

namespace Param

variable (P : Param k)

/-- The defining equation of `conj`, cleared of its denominator. -/
theorem mul_one_add_eta_conj {a : k} (ha : 1 + P.eta * a ≠ 0) :
    P.conj a * (1 + P.eta * a) = -(a + P.cst) := by
  rw [conj_eq, div_mul_cancel₀ _ ha]

/-- The scalar identity behind the recursion. -/
theorem scalar_recursion {u v p : k} (hU : 1 + P.eta * u ≠ 0) (hv : 1 + P.eta * v ≠ 0)
    (hden : P.loopDen u ≠ 0) (h1 : u - v ≠ 0) (h2 : u - P.conj v ≠ 0)
    (h3 : u - P.right v ≠ 0) (h4 : u - P.below v ≠ 0) :
    (1 - (1 + P.eta * u) * (1 + P.eta * v) * (u - v)⁻¹ ^ 2) *
        ((p + P.shift u) * P.factor v u - P.shift u) =
      p + (P.r : k) * (u - v)⁻¹ ^ 2 * (1 + P.eta * v) -
        P.eta * P.d * (u - v)⁻¹ ^ 2 * (1 + P.eta * v) -
        (1 + P.eta * P.conj v) * (u - P.conj v)⁻¹ * (u - v)⁻¹ ^ 2 * (1 + P.eta * v) -
        (1 + P.eta * P.conj v) * (u - P.conj v)⁻¹ *
          ((P.r : k)⁻¹ * (u - P.conj v)⁻¹ -
            (1 + P.eta * P.conj v) * (u - P.conj v)⁻¹ * (u - v)⁻¹ +
            p * (1 + P.eta * P.conj v) * (u - P.conj v)⁻¹ - P.eta * (u - v)⁻¹ + P.eta * p) := by
  have hc : P.cst = -(v + P.conj v + P.eta * v * P.conj v) := by
    linear_combination P.mul_one_add_eta_conj hv
  have hs : (P.r : k) - P.eta * P.d = (P.r : k)⁻¹ - P.eta := by
    have h := P.skein
    simp only [eta]
    linear_combination h
  have hF : (1 - (1 + P.eta * u) * (1 + P.eta * v) * (u - v)⁻¹ ^ 2) * P.factor v u =
      1 - (1 + P.eta * u) * (1 + P.eta * P.conj v) * (u - P.conj v)⁻¹ ^ 2 := by
    have e1 : (u - P.right v) * (u - P.below v) =
        (u - v) ^ 2 - (1 + P.eta * u) * (1 + P.eta * v) := by
      rw [P.sub_right_mul_sub_below, scale, scale, mul_comm]
    have e2 : (u - P.right (P.conj v)) * (u - P.below (P.conj v)) =
        (u - P.conj v) ^ 2 - (1 + P.eta * u) * (1 + P.eta * P.conj v) := by
      rw [P.sub_right_mul_sub_below, scale, scale, mul_comm]
    have hne : (u - v) ^ 2 - (1 + P.eta * u) * (1 + P.eta * v) ≠ 0 := e1 ▸ mul_ne_zero h3 h4
    rw [factor, mul_assoc _ (u - P.right (P.conj v)), mul_assoc _ (u - P.right v), e1, e2]
    field_simp
  have hK : (1 + P.eta * u) * (u - P.conj v)⁻¹ * (u - v)⁻¹ *
      ((1 + P.eta * P.conj v) * (u - P.conj v)⁻¹ - (1 + P.eta * v) * (u - v)⁻¹) =
      (1 + P.eta * u) ^ 2 * ((1 + P.eta * P.conj v) * (u - P.conj v)⁻¹ ^ 2 -
        (1 + P.eta * v) * (u - v)⁻¹ ^ 2) / P.loopDen u := by
    rw [eq_div_iff hden, loopDen, show (P.r : k)⁻¹ * (P.d - 1) = P.cst from rfl, hc]
    field_simp
    ring
  have hsU : (1 + P.eta * u) * P.shift u =
      (P.r : k)⁻¹ - (1 + P.eta * u) ^ 2 / P.loopDen u := by
    rw [shift_eq, scale]
    field_simp
  have hb : (1 + P.eta * P.conj v) * (u - P.conj v)⁻¹ + P.eta =
      (1 + P.eta * u) * (u - P.conj v)⁻¹ := by
    field_simp
    ring
  linear_combination (p + P.shift u) * hF +
    ((1 + P.eta * v) * (u - v)⁻¹ ^ 2 - (1 + P.eta * P.conj v) * (u - P.conj v)⁻¹ ^ 2) * hsU -
    (1 + P.eta * v) * (u - v)⁻¹ ^ 2 * hs - hK +
    ((1 + P.eta * P.conj v) * (u - P.conj v)⁻¹ * p -
      (1 + P.eta * P.conj v) * (u - P.conj v)⁻¹ * (u - v)⁻¹ +
      (1 + P.eta * v) * (u - v)⁻¹ ^ 2) * hb

/-- The factor of the left side is not zero. -/
theorem recursion_factor_ne_zero {u v : k} (h1 : u - v ≠ 0) (h3 : u - P.right v ≠ 0)
    (h4 : u - P.below v ≠ 0) :
    1 - (1 + P.eta * u) * (1 + P.eta * v) * (u - v)⁻¹ ^ 2 ≠ 0 := by
  intro h
  apply mul_ne_zero h3 h4
  rw [P.sub_right_mul_sub_below, scale, scale]
  field_simp at h
  linear_combination h

/-- The denominators of the recursion at a step vanish at finitely many numbers only. -/
theorem eventually_recursion_ne [CharZero k] (v : k) :
    ∀ᶠ u : k in cofinite, 1 + P.eta * u ≠ 0 ∧ P.loopDen u ≠ 0 ∧ u - v ≠ 0 ∧
      u - P.conj v ≠ 0 ∧ u - P.right v ≠ 0 ∧ u - P.below v ≠ 0 := by
  have hne : ∀ z : k, ∀ᶠ u : k in cofinite, u - z ≠ 0 := fun z =>
    (Set.finite_singleton z).eventually_cofinite_notMem.mono fun u hu h => hu (sub_eq_zero.mp h)
  have hpoly : ∀ p : Polynomial k, p ≠ 0 → ∀ᶠ u : k in cofinite, p.eval u ≠ 0 := fun p hp =>
    (Polynomial.finite_setOfPred_isRoot hp).eventually_cofinite_notMem
  have hU := hpoly (Polynomial.C 1 + Polynomial.C P.eta * Polynomial.X) (fun h => by
    simpa using congrArg (fun t => Polynomial.coeff t 0) h)
  have hD := hpoly (Polynomial.C 2 * Polynomial.X + Polynomial.C P.eta * Polynomial.X ^ 2 +
    Polynomial.C P.cst) (fun h => by
      simpa using congrArg (fun t => Polynomial.coeff t 1) h)
  filter_upwards [hU, hD, hne v, hne (P.conj v), hne (P.right v), hne (P.below v)]
    with u e1 e2 e3 e4 e5 e6
  exact ⟨by simpa using e1, by simpa [loopDen, cst] using e2, e3, e4, e5, e6⟩

end Param

variable {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)] [∀ n, Algebra k (A n)]
  (T : Tower P A)

namespace Tower

/-- `g R = R' g - R L' R' + ζ S e R` and its mirror image, for the resolvents. -/
theorem g_mul_resolvent (n : ℕ) {u : k} {R S : A (n + 1)} {R' : A (n + 2)}
    (hR : R * (u • 1 - T.jm n) = 1) (hR₂ : (u • 1 - T.jm n) * R = 1)
    (hR' : R' * (u • 1 - T.jm (n + 1)) = 1) (hR'₂ : (u • 1 - T.jm (n + 1)) * R' = 1)
    (hS : S * (u • 1 - T.conjJm n) = 1) (hS₂ : (u • 1 - T.conjJm n) * S = 1) :
    ((T.g n : A (n + 2)) * T.incl (n + 1) R = R' * T.g n -
        T.incl (n + 1) R * (1 + P.eta • T.jm (n + 1)) * R' +
        T.incl (n + 1) ((1 + P.eta • T.conjJm n) * S) * T.e n * T.incl (n + 1) R) ∧
      T.e n * T.incl (n + 1) R * (T.g n : A (n + 2)) = T.e n * T.incl (n + 1)
        ((P.r : k)⁻¹ • S - (1 + P.eta • T.conjJm n) * S * R +
          T.incl n (T.cond n R) * ((1 + P.eta • T.conjJm n) * S)) := by
  set g := (T.g n : A (n + 2))
  set e := T.e n
  set y' := T.jm (n + 1)
  set Y := T.incl (n + 1) (T.jm n)
  set W := T.incl (n + 1) (T.conjJm n)
  set L' := 1 + P.eta • y'
  set Z := T.incl (n + 1) (1 + P.eta • T.conjJm n)
  set Rr := T.incl (n + 1) R
  set Ss := T.incl (n + 1) S
  set Pp := T.incl (n + 1) (T.incl n (T.cond n R))
  have hy : Commute y' Y := T.commute_jm_succ n
  have hyW : Commute y' W := by
    simp only [W, conjJm, map_mul, map_neg, map_add, map_smul, map_one]
    refine ((hy.add_right ((Commute.one_right _).smul_right _)).neg_right).mul_right ?_
    change Commute y'
      ((Units.map (T.incl (n + 1) : A (n + 1) →* A (n + 2)) (T.jmUnit n))⁻¹ : (A (n + 2))ˣ)
    refine Commute.units_inv_right ?_
    rw [Units.coe_map, MonoidHom.coe_coe, coe_jmUnit, map_add, map_one, map_smul]
    exact (Commute.one_right _).add_right (hy.smul_right _)
  have hyR : Commute y' Rr := by
    refine commute_resolvent (u := u) (a := Y) ?_ ?_ hy
    · rw [← map_one (T.incl (n + 1)), ← map_smul, ← map_sub, ← map_mul, hR]
    · rw [← map_one (T.incl (n + 1)), ← map_smul, ← map_sub, ← map_mul, hR₂]
  have hSS : Ss * (u • 1 - W) = 1 := by
    rw [← map_one (T.incl (n + 1)), ← map_smul, ← map_sub, ← map_mul, hS]
  have hSS₂ : (u • 1 - W) * Ss = 1 := by
    rw [← map_one (T.incl (n + 1)), ← map_smul, ← map_sub, ← map_mul, hS₂]
  have hyS : Commute y' Ss := commute_resolvent hSS hSS₂ hyW
  have hy'R' : Commute y' R' := commute_resolvent hR' hR'₂ (Commute.refl y')
  have hRR' : Commute Rr R' := commute_resolvent hR' hR'₂ hyR.symm
  have hZ : Z = 1 + P.eta • W := by simp only [Z, W, map_add, map_one, map_smul]
  have hZR' : Commute Z R' :=
    hZ ▸ commute_resolvent hR' hR'₂ (((Commute.one_right y').add_right (hyW.smul_right _)).symm)
  have hWS : Commute W Ss := commute_resolvent hSS hSS₂ (Commute.refl W)
  have hZS : Commute Z Ss := hZ ▸ (Commute.one_left Ss).add_left (hWS.smul_left _)
  have heR' : e * R' = e * Ss := by
    have h : e * Ss * (u • 1 - y') = e := by
      rw [mul_assoc, ← (((Commute.one_left Ss).smul_left u).sub_left hyS).eq, ← mul_assoc,
        mul_sub, T.e_mul_jm_succ, ← mul_sub, mul_assoc, hSS₂, mul_one]
    calc e * R' = e * Ss * (u • 1 - y') * R' := by rw [h]
      _ = e * Ss := by rw [mul_assoc, hR'₂, mul_one]
  have hR'e : R' * e = Ss * e := by
    have h : (u • 1 - y') * (Ss * e) = e := by
      rw [← mul_assoc, (((Commute.one_left Ss).smul_left u).sub_left hyS).eq, mul_assoc,
        sub_mul, T.jm_succ_mul_e, ← sub_mul, ← mul_assoc, hSS, one_mul]
    calc R' * e = R' * ((u • 1 - y') * (Ss * e)) := by rw [h]
      _ = Ss * e := by rw [← mul_assoc, hR', one_mul]
  have hLR : Commute L' Rr := (Commute.one_left _).add_left (hyR.smul_left _)
  have hLR' : Commute L' R' := (Commute.one_left _).add_left (hy'R'.smul_left _)
  have t1 : (u • 1 - y') * g = g * (u • 1 - Y) - L' + Z * e := by
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, T.g_mul_jm]
    simp only [L', Z, y', g, e]
    abel
  have t2 : (u • 1 - Y) * g = g * (u • 1 - y') + L' - e * Z := by
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, T.jm_mul_g]
    simp only [L', Z, y', g, e]
    abel
  have hRu : (u • 1 - Y) * Rr = 1 := by
    rw [← map_one (T.incl (n + 1)), ← map_smul, ← map_sub, ← map_mul, hR₂]
  have hRu' : Rr * (u • 1 - Y) = 1 := by
    rw [← map_one (T.incl (n + 1)), ← map_smul, ← map_sub, ← map_mul, hR]
  constructor
  · have e1 : R' * L' * Rr = Rr * L' * R' := by
      rw [← hLR'.eq, mul_assoc, ← hRR'.eq, ← mul_assoc, hLR.eq]
    have e2 : R' * (Z * e) = T.incl (n + 1) ((1 + P.eta • T.conjJm n) * S) * e := by
      rw [← mul_assoc, ← hZR'.eq, mul_assoc Z, hR'e, map_mul, ← mul_assoc]
    calc g * Rr = R' * ((u • 1 - y') * g) * Rr := by rw [← mul_assoc R', hR', one_mul]
      _ = R' * g * ((u • 1 - Y) * Rr) - R' * L' * Rr + R' * (Z * e) * Rr := by
          rw [t1]
          generalize u • 1 - Y = D
          simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
      _ = _ := by rw [hRu, mul_one, e1, e2]
  · have e1 : e * g * R' = (P.r : k)⁻¹ • (e * Ss) := by
      rw [T.e_mul_g, smul_mul_assoc, heR']
    have eL : e * L' = e * Z := by
      simp only [L', hZ, mul_add, mul_one, mul_smul_comm, y', W, T.e_mul_jm_succ, e]
    have e2 : e * Rr * L' * R' = e * (Z * Ss * Rr) := by
      rw [mul_assoc e, ← hLR.eq, ← mul_assoc e, eL, mul_assoc (e * Z), hRR'.eq, mul_assoc e,
        ← mul_assoc Z, hZR'.eq, ← mul_assoc, ← mul_assoc e, heR', mul_assoc e, ← hZS.eq,
        mul_assoc e]
    have e3 : e * Rr * e * (Z * R') = e * (Pp * (Z * Ss)) := by
      rw [T.e_mul_mul_e, mul_assoc, hZR'.eq, ← mul_assoc e, heR', mul_assoc e, ← hZS.eq,
        ← mul_assoc, ← (T.commute_e n _).eq, mul_assoc]
    calc e * Rr * g = e * Rr * (g * (u • 1 - y')) * R' := by
          rw [mul_assoc (e * Rr), mul_assoc g, hR'₂, mul_one]
      _ = e * (Rr * (u • 1 - Y)) * g * R' - e * Rr * L' * R' + e * Rr * e * (Z * R') := by
          rw [show g * (u • 1 - y') = (u • 1 - Y) * g - L' + e * Z by rw [t2]; abel]
          generalize u • 1 - Y = D
          simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
      _ = _ := by
          rw [hRu', mul_one, e1, e2, e3]
          simp only [map_add, map_sub, map_smul, map_mul, mul_add, mul_sub, mul_smul_comm, Z, Ss,
            Rr, Pp]

/-- **The recursion of the generating functions at one number.** -/
theorem cond_resolvent_mul (n : ℕ) {u v p : k} {R S x : A (n + 1)} {R' : A (n + 2)}
    (hR : R * (u • 1 - T.jm n) = 1) (hR₂ : (u • 1 - T.jm n) * R = 1)
    (hR' : R' * (u • 1 - T.jm (n + 1)) = 1) (hR'₂ : (u • 1 - T.jm (n + 1)) * R' = 1)
    (hS : S * (u • 1 - T.conjJm n) = 1) (hS₂ : (u • 1 - T.conjJm n) * S = 1)
    (hx : T.jm n * x = v • x) (hp : T.incl n (T.cond n R) * x = p • x)
    (hU : 1 + P.eta * u ≠ 0) (hv : 1 + P.eta * v ≠ 0) (hden : P.loopDen u ≠ 0)
    (h1 : u - v ≠ 0) (h2 : u - P.conj v ≠ 0) (h3 : u - P.right v ≠ 0) (h4 : u - P.below v ≠ 0) :
    T.cond (n + 1) R' * x = ((p + P.shift u) * P.factor v u - P.shift u) • x := by
  obtain ⟨hgR, heRg⟩ := T.g_mul_resolvent n hR hR₂ hR' hR'₂ hS hS₂
  set g := (T.g n : A (n + 2))
  set gi := (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2))
  set e := T.e n
  set y := T.jm n
  set L := 1 + P.eta • y
  set L' := 1 + P.eta • T.jm (n + 1)
  set ζ := 1 + P.eta • T.conjJm n
  set Q := T.cond (n + 1) R'
  set Pi := T.incl n (T.cond n R)
  set Yv := (P.r : k)⁻¹ • S - ζ * S * R + Pi * (ζ * S) - P.eta • R + P.eta • Pi with hYv
  have heRgi : e * T.incl (n + 1) R * gi = e * T.incl (n + 1) Yv := by
    rw [show gi = g - P.eta • (1 - e) from T.g_inv_eq n, mul_sub, mul_smul_comm, mul_sub, mul_one,
      heRg, T.e_mul_mul_e, ← (T.commute_e n _).eq]
    simp only [hYv, Pi, e, map_add, map_sub, map_smul, mul_add, mul_sub, mul_smul_comm, smul_sub]
    abel
  have hy : Commute (T.jm (n + 1)) (T.incl (n + 1) y) := T.commute_jm_succ n
  have hy'R' : Commute (T.jm (n + 1)) R' := commute_resolvent hR' hR'₂ (Commute.refl _)
  have hLR' : Commute L' R' := (Commute.one_left _).add_left (hy'R'.smul_left _)
  have hL'gi : L' * gi = g * T.incl (n + 1) L := by
    simp only [L', L, y, ← coe_jmUnit, coe_jmUnit_succ]
    exact Units.mul_inv_cancel_right _ _
  have h5 : R' * L' * gi = g * T.incl (n + 1) (R * L) +
      T.incl (n + 1) R * (R' * L') * T.incl (n + 1) L -
      T.incl (n + 1) (ζ * S) * e * T.incl (n + 1) (R * L) := by
    have h : R' * g = g * T.incl (n + 1) R + T.incl (n + 1) R * L' * R' -
        T.incl (n + 1) (ζ * S) * e * T.incl (n + 1) R := by rw [hgR]; abel
    rw [mul_assoc, hL'gi, ← mul_assoc, h, map_mul]
    simp only [add_mul, sub_mul, mul_assoc]
    rw [← mul_assoc L' R', hLR'.eq, mul_assoc R' L']
    simp only [map_mul]
  have h6 : g * T.incl (n + 1) R * gi = R' - T.incl (n + 1) R * (R' * L' * gi) +
      T.incl (n + 1) (ζ * S) * e * T.incl (n + 1) Yv := by
    rw [hgR, add_mul, sub_mul, mul_assoc R' g gi, show g * gi = 1 from Units.mul_inv _, mul_one,
      mul_assoc _ L' R', hLR'.eq, mul_assoc _ (R' * L') gi,
      mul_assoc (T.incl (n + 1) (ζ * S) * e), mul_assoc (T.incl (n + 1) (ζ * S)) e, ← mul_assoc e,
      heRgi, ← mul_assoc (T.incl (n + 1) (ζ * S)) e]
  have hcL : T.cond (n + 1) (R' * L') = (1 + P.eta * u) • Q - (P.eta * P.d) • 1 := by
    have e0 : R' * T.jm (n + 1) = u • R' - 1 := by
      rw [← hR', mul_sub, mul_smul_comm, mul_one, sub_sub_cancel]
    rw [mul_add, mul_one, mul_smul_comm, e0, map_add, map_smul, map_sub, map_smul,
      ← map_one (T.incl (n + 1)), T.cond_incl]
    module
  have hce : ∀ a b : A (n + 1),
      T.cond (n + 1) (T.incl (n + 1) a * e * T.incl (n + 1) b) = a * b := fun a b => by
    rw [T.cond_mul_right, T.cond_mul_left, T.cond_e, mul_one]
  have key : Pi = Q - R * ((P.r : k) • (R * L) + R * T.cond (n + 1) (R' * L') * L -
      ζ * S * (R * L)) + ζ * S * Yv := by
    show T.incl n (T.cond n R) = _
    rw [← T.cond_conj n R, h6, h5, map_add, map_sub, hce, T.cond_mul_left, map_sub, map_add,
      hce, T.cond_mul_right, T.cond_g, T.cond_mul_right, T.cond_mul_left, smul_one_mul]
  -- the actions on `x`
  have hLx : L * x = (1 + P.eta * v) • x := by
    rw [add_mul, one_mul, smul_mul_assoc, hx]
    module
  have hRx : R * x = (u - v)⁻¹ • x := resolvent_mul_eq hR hx h1
  have hwx : T.conjJm n * x = P.conj v • x := by
    have e0 : (((T.jmUnit n)⁻¹ : (A (n + 1))ˣ) : A (n + 1)) * x = (1 + P.eta * v)⁻¹ • x := by
      rw [eq_inv_smul_iff₀ hv, ← mul_smul_comm, ← hLx, show L = (T.jmUnit n : A (n + 1)) from
        (T.coe_jmUnit n).symm, Units.inv_mul_cancel_left]
    rw [conjJm, mul_assoc, e0, mul_smul_comm, neg_mul, add_mul, smul_mul_assoc, one_mul,
      show T.jm n * x = v • x from hx, P.conj_eq, div_eq_inv_mul]
    module
  have hζx : ζ * x = (1 + P.eta * P.conj v) • x := by
    rw [add_mul, one_mul, smul_mul_assoc, hwx]
    module
  have hSx : S * x = (u - P.conj v)⁻¹ • x := resolvent_mul_eq hS hwx h2
  have hQy : Commute y Q := by
    show _ * _ = _ * _
    rw [← T.cond_mul_left, ← T.cond_mul_right,
      (commute_resolvent hR' hR'₂ hy.symm).eq]
  have hRQ : R * (Q * x) = (u - v)⁻¹ • (Q * x) := by
    rw [← mul_assoc, ← (commute_resolvent hR hR₂ hQy.symm).eq, mul_assoc, hRx, mul_smul_comm]
  have h := congrArg (fun t => t * x) key
  refine sub_eq_zero.1 ((smul_eq_zero.1 (?_ : (1 - (1 + P.eta * u) * (1 + P.eta * v) * (u - v)⁻¹ ^
    2) •
    (Q * x - ((p + P.shift u) * P.factor v u - P.shift u) • x) = 0)).resolve_left
    (P.recursion_factor_ne_zero h1 h3 h4))
  rw [smul_sub, smul_smul, P.scalar_recursion hU hv hden h1 h2 h3 h4]
  rw [hcL] at h
  simp only [hYv, add_mul, sub_mul, smul_mul_assoc, mul_assoc, mul_add, mul_sub, mul_smul_comm,
    one_mul, mul_one, hp, hRx, hSx, hζx, hLx, hRQ, smul_smul] at h
  linear_combination (norm := module) -h

/-- **The recursion of the generating functions.** -/
theorem eventually_cond_gen [CharZero k] (n : ℕ) [Module.Finite k (A (n + 1))] {v : k}
    {x : A (n + 1)} {f : k → k} (hv : 1 + P.eta * v ≠ 0) (hx : T.jm n * x = v • x)
    (hf : ∀ᶠ u : k in cofinite, ∀ R : A (n + 1), R * (u • 1 - T.jm n) = 1 →
      (u • 1 - T.jm n) * R = 1 → T.incl n (T.cond n R) * x = f u • x) :
    ∀ᶠ u : k in cofinite, ∀ R' : A (n + 2), R' * (u • 1 - T.jm (n + 1)) = 1 →
      (u • 1 - T.jm (n + 1)) * R' = 1 →
        T.cond (n + 1) R' * x = ((f u + P.shift u) * P.factor v u - P.shift u) • x := by
  filter_upwards [hf, eventually_exists_resolvent (T.jm n),
    eventually_exists_resolvent (T.conjJm n), P.eventually_recursion_ne v]
    with u hu ⟨R, hR, hR₂⟩ ⟨S, hS, hS₂⟩ ⟨e1, e2, e3, e4, e5, e6⟩ R' hR' hR'₂
  exact T.cond_resolvent_mul n hR hR₂ hR' hR'₂ hS hS₂ hx (hu R hR hR₂) e1 hv e2 e3 e4 e5 e6

end Tower

end TubaWenzl
