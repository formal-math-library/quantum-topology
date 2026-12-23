import Canon.Lemmas.ShortProofs.GoodLocus.Birational
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Dominant maps that are injective on points

Let `A → B` be an injective homomorphism of finite type between domains of characteristic zero. If
two points of `B` with values in a field agree as soon as they agree on `A`, then `A` and `B` agree
after inverting one element of `A`.

## Main results

* `FockGoncharov.exists_bijective_awayMap`
-/

open TensorProduct

universe u

namespace FockGoncharov

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The values at an element that points with the same restriction to `A` do not separate differ by
a nilpotent element. -/
theorem isNilpotent_map_sub_map {T : Type u} [CommRing T] {b : B}
    (h : ∀ (K : Type u) [Field K] (f g : B →+* K),
      f.comp (algebraMap A B) = g.comp (algebraMap A B) → f b = g b) {f g : B →+* T}
    (hfg : f.comp (algebraMap A B) = g.comp (algebraMap A B)) : IsNilpotent (f b - g b) := by
  refine nilpotent_iff_mem_prime.2 fun P hP ↦ ?_
  let π : T →+* FractionRing (T ⧸ P) := (algebraMap _ _).comp (Ideal.Quotient.mk P)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine IsFractionRing.injective _ (FractionRing (T ⧸ P)) ?_
  rw [map_zero]
  exact (map_sub π _ _).trans (sub_eq_zero.2 (h _ (π.comp f) (π.comp g) (by
    rw [RingHom.comp_assoc, hfg]
    rfl)))

variable [IsDomain A] [CharZero A] [IsDomain B] [FaithfulSMul A B]

/-- An element that points with the same restriction to `A` do not separate is a fraction of
elements of `A`. -/
theorem exists_mul_algebraMap_eq {b : B}
    (h : ∀ (K : Type u) [Field K] (f g : B →+* K),
      f.comp (algebraMap A B) = g.comp (algebraMap A B) → f b = g b) :
    ∃ a c : A, c ≠ 0 ∧ algebraMap A B c * b = algebraMap A B a := by
  let K := FractionRing A
  let L := FractionRing B
  have hj : Function.Injective ((algebraMap B L).comp (algebraMap A B)) :=
    (IsFractionRing.injective B L).comp (FaithfulSMul.algebraMap_injective A B)
  let : Algebra K L := (IsFractionRing.lift hj).toAlgebra
  have hKL (a : A) : algebraMap K L (algebraMap A K a) = algebraMap B L (algebraMap A B a) :=
    IsFractionRing.lift_algebraMap hj a
  have : CharZero K := charZero_of_injective_ringHom (IsFractionRing.injective A K)
  obtain ⟨x, hx⟩ := ShortProofs.GoodLocus.mem_range_of_isNilpotent_tmul_sub (K := K)
    (m := algebraMap B L b) (isNilpotent_map_sub_map h
      (f := (Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := L) (B := L)).toRingHom.comp
        (algebraMap B L))
      (g := (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := L)).toRingHom.comp
        (algebraMap B L)) (RingHom.ext fun a ↦ by
          change algebraMap B L (algebraMap A B a) ⊗ₜ[K] (1 : L) =
            (1 : L) ⊗ₜ[K] algebraMap B L (algebraMap A B a)
          rw [← hKL, Algebra.TensorProduct.tmul_one_eq_one_tmul]))
  obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  have hc' : algebraMap B L (algebraMap A B c) ≠ 0 := by
    rw [← hKL, map_ne_zero]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
  refine ⟨a, c, nonZeroDivisors.ne_zero hc, IsFractionRing.injective B L ?_⟩
  rw [map_mul, ← hx, map_div₀, hKL, hKL, mul_div_cancel₀ _ hc']

/-- **A dominant map that is injective on points is birational.** -/
theorem exists_bijective_awayMap [Algebra.FiniteType A B]
    (h : ∀ (K : Type u) [Field K] (f g : B →+* K),
      f.comp (algebraMap A B) = g.comp (algebraMap A B) → f = g) :
    ∃ c : A, c ≠ 0 ∧ Function.Bijective (Localization.awayMap (algebraMap A B) c) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := B)
  choose a c hc hac using fun b : B ↦ exists_mul_algebraMap_eq (A := A) fun K _ f g e ↦
    congr($(h K f g e) b)
  refine ⟨∏ b ∈ s, c b, Finset.prod_ne_zero_iff.2 fun b _ ↦ hc b,
    Localization.awayMap_injective_iff.2 fun x hx ↦ ⟨0, ?_⟩,
    Localization.awayMap_surjective_iff.2 fun b ↦ ?_⟩
  · rw [FaithfulSMul.algebraMap_injective A B (hx.trans (map_zero _).symm), mul_zero]
  · have hb : b ∈ Algebra.adjoin A (s : Set B) := hs ▸ trivial
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      refine ⟨(∏ y ∈ s.erase x, c y) * a x, 1, ?_⟩
      rw [map_mul, ← hac, ← mul_assoc, ← map_mul, Finset.prod_erase_mul s c hx, pow_one]
    | algebraMap x => exact ⟨x, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', n, hx⟩ := hx
      obtain ⟨y', m, hy⟩ := hy
      exact ⟨(∏ b ∈ s, c b) ^ m * x' + (∏ b ∈ s, c b) ^ n * y', n + m, by
        rw [map_add, map_mul, map_mul, hx, hy, map_pow, map_pow]; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨x', n, hx⟩ := hx
      obtain ⟨y', m, hy⟩ := hy
      exact ⟨x' * y', n + m, by rw [map_mul, hx, hy]; ring⟩

end FockGoncharov
