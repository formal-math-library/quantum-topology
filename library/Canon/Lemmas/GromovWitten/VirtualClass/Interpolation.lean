/-
Linear forms with given values on the classes of the fixed points of a projective space.
-/
import Canon.Lemmas.GromovWitten.Mumford.EvenRing
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Interpolation

Let `h` and `u` be elements of a commutative algebra and let `m i` be different numbers.  In the
equivariant cohomology of a projective space with the weights `m i`, the product of the
`h - m i • u` with `i ≠ j` is the class of the fixed point `j`.  A linear form on a module over the
algebra which takes `u` to an invertible number is determined by its values on the multiples of
these products, and the value on the multiple of `a` may be any number `L j a` with
`L j (h • a) = m j • L j (u • a)`.

## Main results

* `GromovWitten.existsUnique_interpolation`, and `GromovWitten.existsUnique_interpolation_evenRing`
  for the cohomology of a space.
-/

open Finset AlgebraicTopology StableMappingClass.Moduli

namespace GromovWitten

variable {K R A B ι : Type*} [Field K] [CommRing R] [Algebra K R] [AddCommGroup A] [Module K A]
  [Module R A] [IsScalarTower K R A] [CommRing B] [Algebra K B] [Fintype ι] [DecidableEq ι]
  {m : ι → K}

/-- A linear form that respects an invertible parameter vanishes if it does so on the multiples of
the classes of the points. -/
theorem eq_zero_of_interpolation [Nonempty ι] (hm : Function.Injective m) {t : Bˣ} {u h : R}
    {c : A →ₗ[K] B} (hu : ∀ a, c (u • a) = t * c a)
    (hc : ∀ j a, c ((∏ i ∈ univ.erase j, (h - m i • u)) • a) = 0) : c = 0 := by
  have key : ∀ k ≤ Fintype.card ι - 1, ∀ s : Finset ι, s.card + k = Fintype.card ι - 1 →
      ∀ a, c ((∏ i ∈ s, (h - m i • u)) • a) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ s hs a
      obtain ⟨j, hj⟩ : ∃ j, sᶜ = {j} := card_eq_one.1 (by
        rw [card_compl]
        have := Fintype.card_pos (α := ι)
        omega)
      rw [← compl_compl s, hj, compl_singleton]
      exact hc j a
    | succ k ih =>
      intro hk s hs a
      obtain ⟨i, hi, j, hj, hij⟩ : ∃ i ∈ sᶜ, ∃ j ∈ sᶜ, i ≠ j := one_lt_card.1 (by
        rw [card_compl]
        omega)
      have h1 : ∀ l ∈ sᶜ, c (((h - m l • u) * ∏ i ∈ s, (h - m i • u)) • a) = 0 := fun l hl => by
        have := ih (by omega) (insert l s) (by
          rw [card_insert_of_notMem (mem_compl.1 hl)]
          omega) a
        rwa [prod_insert (mem_compl.1 hl)] at this
      have h2 : (m j - m i) • (t * c ((∏ i ∈ s, (h - m i • u)) • a)) = 0 := by
        rw [← hu, ← map_smul, ← sub_eq_zero.2 ((h1 i hi).trans (h1 j hj).symm), ← map_sub,
          ← sub_smul, ← sub_mul, smul_smul, ← smul_assoc]
        congr 2
        simp only [Algebra.smul_def, map_sub]
        ring
      exact t.isUnit.mul_right_eq_zero.1
        ((smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (hm.ne hij.symm)))
  exact LinearMap.ext fun a => by simpa using key _ le_rfl ∅ (by simp) a

/-- **Interpolation**: there is exactly one linear form that respects the parameter and has given
values on the multiples of the classes of the points. -/
theorem existsUnique_interpolation [Nonempty ι] (hm : Function.Injective m) (t : Bˣ) {u h : R}
    {L : ι → A →ₗ[K] B} (hu : ∀ j a, L j (u • a) = t * L j a)
    (hh : ∀ j a, L j (h • a) = m j • (t * L j a)) :
    ∃! c : A →ₗ[K] B, (∀ a, c (u • a) = t * c a) ∧
      ∀ j a, c ((∏ i ∈ univ.erase j, (h - m i • u)) • a) = L j a := by
  have hL : ∀ (s : Finset ι) k a, L k ((∏ i ∈ s, (h - m i • u)) • a) =
      (∏ i ∈ s, (m k - m i)) • (t ^ s.card * L k a) := fun s k a => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, mul_smul, sub_smul, map_sub, hh,
        smul_assoc, (L k).map_smul, hu, ih]
      simp only [Algebra.smul_def, map_mul, map_sub]
      ring
  refine existsUnique_of_exists_of_unique ⟨∑ k, (∏ i ∈ univ.erase k, (m k - m i))⁻¹ •
    (LinearMap.mulLeft K ((t⁻¹ ^ (Fintype.card ι - 1) : Bˣ) : B)).comp (L k), fun a => ?_,
    fun j a => ?_⟩ fun c c' h h' => sub_eq_zero.1 (eq_zero_of_interpolation hm (t := t) (u := u)
      (h := ‹R›) (fun a => ?_) fun j a => ?_)
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, hu, mul_sum, mul_smul_comm]
    exact sum_congr rfl fun k _ => congrArg _ (mul_left_comm _ _ _)
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, hL, card_erase_of_mem (mem_univ _), card_univ]
    rw [sum_eq_single j (fun k _ hk => by
      rw [prod_eq_zero (mem_erase.2 ⟨hk, mem_univ k⟩) (sub_self _), zero_smul, mul_zero,
        smul_zero]) (fun h => (h (mem_univ j)).elim), mul_smul_comm, smul_smul, inv_mul_cancel₀
      (prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 (hm.ne (ne_of_mem_erase hi).symm)), one_smul,
      ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel,
      Units.val_one, one_mul]
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, h.1, h'.1, mul_sub]
  · rw [LinearMap.sub_apply, h.2, h'.2, sub_self]

/-- **Interpolation on the cohomology of a space.** -/
theorem existsUnique_interpolation_evenRing {X : Type*} [TopologicalSpace X] {m : ι → ℂ}
    [Algebra ℂ B] [Nonempty ι] (hm : Function.Injective m) (t : Bˣ) {u h : evenRing X}
    {L : ι → ComplexCohomology X →ₗ[ℂ] B} (hu : ∀ j a, L j (a * u) = t * L j a)
    (hh : ∀ j a, L j (a * h) = m j • (t * L j a)) :
    ∃! c : ComplexCohomology X →ₗ[ℂ] B, (∀ a, c (a * u) = t * c a) ∧
      ∀ j a, c (a * (∏ i ∈ univ.erase j, (h - m i • u) : evenRing X)) = L j a := by
  have hc : ∀ (x : evenRing X) (a : ComplexCohomology X), a * x = x • a := fun x a =>
    (x.2.commute a).symm
  simp only [hc] at hu hh ⊢
  exact existsUnique_interpolation hm t hu hh

end GromovWitten
