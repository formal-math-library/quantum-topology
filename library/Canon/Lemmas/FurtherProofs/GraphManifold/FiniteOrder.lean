/-
Homeomorphisms of the circle of finite order.
-/
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber

/-!
# Homeomorphisms of the circle of finite order

A homeomorphism of the circle of finite order is conjugate to a rotation: the mean of its powers is
a coordinate in which it is one.  Here this is said of the lifts to the line.

## Main result

* `GraphManifold.exists_eq_conj_of_pow_eq`
-/

open CircleDeg1Lift

namespace FurtherProofs.GraphManifold

/-- **A lift of a homeomorphism of finite order is conjugate to a translation.** -/
theorem exists_eq_conj_of_pow_eq {f : CircleDeg1Liftˣ} {q : ℕ} (hq : 0 < q) {p : ℤ}
    (h : f ^ q = translate (.ofAdd (p : ℝ))) :
    ∃ g : CircleDeg1Liftˣ, f = g * translate (.ofAdd (p / q : ℝ)) * g⁻¹ := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hmono : StrictMono fun x : ℝ => (∑ i ∈ Finset.range q, (f ^ i : CircleDeg1Liftˣ) x) / q :=
    fun x y hxy => div_lt_div_of_pos_right (Finset.sum_lt_sum_of_nonempty
      ⟨0, Finset.mem_range.2 hq⟩ fun i _ => (toOrderIso (f ^ i)).strictMono hxy) hq0
  let k : CircleDeg1Lift := ⟨⟨_, hmono.monotone⟩, fun x => by
    simp only [CircleDeg1Lift.map_add_one, Finset.sum_add_distrib]
    simp [add_div, hq0.ne']⟩
  obtain ⟨g, hg⟩ : IsUnit k := isUnit_iff_bijective.2 ⟨hmono.injective,
    k.continuous_iff_surjective.1 ((continuous_finsetSum _ fun i _ =>
      (toOrderIso (f ^ i)).continuous).div_const _)⟩
  refine ⟨g⁻¹, ?_⟩
  rw [inv_inv, mul_assoc, eq_inv_mul_iff_mul_eq]
  refine Units.ext <| CircleDeg1Lift.ext fun x => ?_
  have h1 : (f ^ q : CircleDeg1Liftˣ) x = p + x := by rw [h, translate_apply]
  change g (f x) = p / q + g x
  rw [hg]
  change (∑ i ∈ Finset.range q, (f ^ i : CircleDeg1Liftˣ) (f x)) / q =
    p / q + (∑ i ∈ Finset.range q, (f ^ i : CircleDeg1Liftˣ) x) / q
  have h2 : ∀ i, (f ^ i : CircleDeg1Liftˣ) (f x) = (f ^ (i + 1) : CircleDeg1Liftˣ) x := fun i => by
    rw [pow_succ]
    rfl
  have h3 := Finset.sum_range_succ' (fun i => (f ^ i : CircleDeg1Liftˣ) x) q
  rw [Finset.sum_range_succ, h1, pow_zero] at h3
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← add_div]
  congr 1
  change _ = _ + x at h3
  linarith

end FurtherProofs.GraphManifold
