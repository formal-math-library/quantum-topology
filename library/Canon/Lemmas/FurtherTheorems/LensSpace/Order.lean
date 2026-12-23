import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel

/-!
# The order of a lens space is a homotopy invariant

The fundamental group of the lens space `L(p, q)` is cyclic of order `p`, and a homotopy
equivalence induces an isomorphism of fundamental groups.  So `L(p, q)` and `L(p', q')` can only be
homotopy equivalent for `p = p'`.

## Main results

* `FurtherTheorems.LensSpace.card_fundamentalGroup`: the fundamental group of `L(p, q)` has `p`
  elements.
* `FurtherTheorems.LensSpace.eq_of_homotopyEquiv`: homotopy equivalent lens spaces have the same order.
* `FurtherTheorems.LensSpace.exists_modEq_sq_mul_iff`: two forms of the congruence of the homotopy
  classification agree.
-/

open Topology Manifold3

namespace FurtherTheorems.LensSpace

/-- The fundamental group of the lens space `L(p, q)`, for `p` positive and `q` coprime to `p`, has
`p` elements at every base point. -/
theorem card_fundamentalGroup {p : ℕ} (hp : 0 < p) {q : ℤ} (hq : IsCoprime (p : ℤ) q)
    (x : LensSpace p q) : Nat.card (FundamentalGroup (LensSpace p q) x) = p :=
  ComplexSphere.card_fundamentalGroup_of_cyclic (f := LensSpace.mk p q) isQuotientMap_quotient_mk'
    (Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne') hp hq (LensSpace.mk_eq_mk_iff p q) x

/-- Homotopy equivalent lens spaces `L(p, q)` and `L(p', q')` have the same order `p = p'`. -/
theorem eq_of_homotopyEquiv {p p' : ℕ} (hp : 0 < p) (hp' : 0 < p') {q q' : ℤ}
    (hq : IsCoprime (p : ℤ) q) (hq' : IsCoprime (p' : ℤ) q')
    (e : ContinuousMap.HomotopyEquiv (LensSpace p q) (LensSpace p' q')) : p = p' := by
  let x : LensSpace p q := LensSpace.mk p q ComplexSphere.samplePoint
  rw [← card_fundamentalGroup hp hq x, ← card_fundamentalGroup hp' hq' (e x)]
  exact Nat.card_congr (FundamentalGroup.mulEquivOfHomotopyEquiv e x).toEquiv

/-- For `q'` coprime to `p`, the product `q q'` is plus or minus a square modulo `p` exactly when
`q` is plus or minus a square times `q'`. -/
theorem exists_modEq_sq_mul_iff {p : ℕ} {q q' : ℤ} (hq' : IsCoprime (p : ℤ) q') :
    (∃ n : ℤ, q * q' ≡ n ^ 2 [ZMOD p] ∨ q * q' ≡ -n ^ 2 [ZMOD p]) ↔
      ∃ b : ℤ, q ≡ b ^ 2 * q' [ZMOD p] ∨ q ≡ -(b ^ 2 * q') [ZMOD p] := by
  constructor
  · obtain ⟨a, r, har⟩ := hq'
    have hr : q' * r ≡ 1 [ZMOD p] := by
      rw [← har, mul_comm q' r]
      exact (Int.modEq_iff_dvd.2 ⟨a, by ring⟩)
    have key : ∀ {m : ℤ}, q * q' ≡ m [ZMOD p] → q ≡ m * r [ZMOD p] := fun {m} h =>
      calc q = q * 1 := (mul_one q).symm
        _ ≡ q * (q' * r) [ZMOD p] := hr.symm.mul_left q
        _ = q * q' * r := by ring
        _ ≡ m * r [ZMOD p] := h.mul_right r
    have sq : ∀ n : ℤ, n ^ 2 * r ≡ (n * r) ^ 2 * q' [ZMOD p] := fun n =>
      calc n ^ 2 * r = n ^ 2 * r * 1 := (mul_one _).symm
        _ ≡ n ^ 2 * r * (q' * r) [ZMOD p] := hr.symm.mul_left _
        _ = (n * r) ^ 2 * q' := by ring
    rintro ⟨n, h | h⟩
    · exact ⟨n * r, .inl ((key h).trans (sq n))⟩
    · refine ⟨n * r, .inr ((key h).trans ?_)⟩
      rw [neg_mul]
      exact (sq n).neg
  · rintro ⟨b, h | h⟩
    · refine ⟨b * q', .inl ((h.mul_right q').trans ?_)⟩
      rw [show b ^ 2 * q' * q' = (b * q') ^ 2 by ring]
    · refine ⟨b * q', .inr ((h.mul_right q').trans ?_)⟩
      rw [show -(b ^ 2 * q') * q' = -(b * q') ^ 2 by ring]

end FurtherTheorems.LensSpace
