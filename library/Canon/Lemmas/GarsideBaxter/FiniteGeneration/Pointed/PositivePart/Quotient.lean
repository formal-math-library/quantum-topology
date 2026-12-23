import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.PositivePart.Twist
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.SerreElement
import Mathlib.Algebra.RingQuot

/-!
# The free algebra modulo the Serre elements of a braiding

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.SerreQuotient`: the free algebra modulo the strings
  `adString q i j (e i j)`, `i ≠ j`, with its quotient map `serreMk`.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.eq_zero_of_serreMk_eq_zero`: linear maps that kill all
  multiples of Serre elements kill the kernel.
* `GarsideBaxter.FiniteGeneration.Pointed.serreMk_scaleHom_eq_zero`,
  `serreMk_twist_eq_zero`: scalings and twists respect the kernels.
-/

noncomputable section

open FreeAlgebra

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k] (q : ι → ι → k) (e : ι → ι → ℕ)

/-- The Serre elements are declared zero. -/
def SerreRelation (x y : FreeAlgebra k ι) : Prop :=
  ∃ i j, i ≠ j ∧ x = adString q i j (e i j) ∧ y = 0

/-- The free algebra modulo the Serre elements. -/
abbrev SerreQuotient : Type _ := RingQuot (SerreRelation q e)

/-- The quotient map. -/
def serreMk : FreeAlgebra k ι →ₐ[k] SerreQuotient q e :=
  RingQuot.mkAlgHom k (SerreRelation q e)

/-- The projection is onto. -/
theorem serreMk_surjective : Function.Surjective (serreMk q e) :=
  RingQuot.mkAlgHom_surjective k _

/-- A Serre element vanishes in the quotient. -/
theorem serreMk_adString {i j : ι} (hij : i ≠ j) :
    serreMk q e (adString q i j (e i j)) = 0 :=
  (RingQuot.mkAlgHom_rel k (s := SerreRelation q e) ⟨i, j, hij, rfl, rfl⟩).trans (map_zero _)

variable {q e}

/-- **A linear map that kills all multiples of Serre elements kills the kernel.** -/
theorem eq_zero_of_serreMk_eq_zero {M : Type*} [AddCommGroup M] [Module k M]
    (f : FreeAlgebra k ι →ₗ[k] M)
    (h : ∀ u v i j, i ≠ j → f (u * adString q i j (e i j) * v) = 0) {x : FreeAlgebra k ι}
    (hx : serreMk q e x = 0) : f x = 0 := by
  suffices H : ∀ a b, Relation.EqvGen (RingQuot.Rel (SerreRelation q e)) a b →
      ∀ u v, f (u * a * v) = f (u * b * v) by
    have h0 : (RingQuot.mk (Quot.mk _ x) : SerreQuotient q e) = RingQuot.mk (Quot.mk _ 0) := by
      simpa [serreMk, RingQuot.mkAlgHom_def, RingQuot.mkRingHom_def, ← RingQuot.zero_quot] using hx
    simpa using H x 0 (Quot.eq.1 (congrArg RingQuot.toQuot h0)) 1 1
  intro a b hab
  induction hab with
  | rel a b hab =>
    induction hab with
    | of hxy =>
      obtain ⟨i, j, hij, rfl, rfl⟩ := hxy
      intro u v
      rw [mul_zero, zero_mul, map_zero]
      exact h u v i j hij
    | add_left _ ih => intro u v; simp only [mul_add, add_mul, map_add, ih u v]
    | @mul_left a b c _ ih =>
      intro u v
      simpa only [mul_assoc] using ih u (c * v)
    | @mul_right a b c _ ih =>
      intro u v
      simpa only [mul_assoc] using ih (u * a) v
  | refl => exact fun _ _ => rfl
  | symm _ _ _ ih => exact fun u v => (ih u v).symm
  | trans _ _ _ _ _ ih ih' => exact fun u v => (ih u v).trans (ih' u v)

/-- Scalings respect the kernel. -/
theorem serreMk_scaleHom_eq_zero (c : ι → k) {x : FreeAlgebra k ι} (hx : serreMk q e x = 0) :
    serreMk q e (scaleHom c x) = 0 :=
  eq_zero_of_serreMk_eq_zero ((serreMk q e).toLinearMap ∘ₗ (scaleHom c).toLinearMap)
    (fun u v i j hij => by
      simp [scaleHom_adString, serreMk_adString q e hij]) hx

section Derivations

variable [DecidableEq ι]

/-- The degree of a string. -/
theorem adString_mem_freePiece (q : ι → ι → k) (i j : ι) (n : ℕ) :
    adString q i j n ∈ freePiece k (n • Pi.single i (1 : ℤ) + Pi.single j 1) := by
  induction n with
  | zero => simpa [adString] using ι_mem_freePiece j
  | succ n ih =>
    rw [adString, adL_apply, succ_nsmul, add_right_comm]
    refine sub_mem ?_ (mul_mem_freePiece (scaleHom_mem_freePiece _ ih) (ι_mem_freePiece i))
    have h := mul_mem_freePiece (ι_mem_freePiece i) ih
    rwa [add_comm] at h

variable [Fintype ι] {q' γ : ι → ι → k}

/-- **A twist respects the kernels.** -/
theorem serreMk_twist_eq_zero (h : ∀ a b, q' a b * γ a b = q a b * γ b a) {x : FreeAlgebra k ι}
    (hx : serreMk q e x = 0) : serreMk q' e (twist γ x) = 0 := by
  refine eq_zero_of_serreMk_eq_zero ((serreMk q' e).toLinearMap ∘ₗ twist γ)
    (fun u v i j hij => ?_) hx
  change serreMk q' e (twist γ (u * adString q i j (e i j) * v)) = 0
  induction u using induction_left with
  | one =>
    rw [one_mul, twist_mul_left (adString_mem_freePiece q i j _), twist_adString h, map_mul,
      map_smul, serreMk_adString q' e hij, smul_zero, zero_mul]
  | add a b ha hb => simp only [add_mul, map_add, ha, hb, add_zero]
  | smul r a ha => simp only [smul_mul_assoc, map_smul, ha, smul_zero]
  | mul l w hw =>
    rw [mul_assoc, mul_assoc, twist_ι_mul, map_mul, ← mul_assoc w,
      serreMk_scaleHom_eq_zero _ hw, mul_zero]

end Derivations

end GarsideBaxter.FiniteGeneration.Pointed
