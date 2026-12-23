/-
Traces of primitive idempotents in the block of a diagram.
-/
import Canon.Lemmas.Homfly.AistonMorton
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Primitive idempotents in the block of a diagram

The element `e` of a diagram satisfies `e y e ∈ K e` for every `y` of the Hecke algebra, as its
seminormal matrix has a single non-zero row.  Hence every primitive idempotent in the two-sided
ideal of `e` has the same value as `α⁻¹ e` under every map that does not depend on the order of
two factors, for instance the closure in the annulus.

## Main results

* `HeckeAlgebraB.ContentRep.youngElt_mul_mul_eq_smul`, `Homfly.exists_mul_mul_eq_smul`: the
  compressed algebra of the element is the line of the element.
* `Homfly.map_eq_of_primitive_of_mem_span`: the values of primitive idempotents of the ideal.
-/

open Equiv Finset HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

namespace HeckeAlgebraB.ContentRep

variable {R : Type*} [CommRing R] {t : Rˣ} {m : ℕ} (ht : Admissible t) {P Q : Std (m + 1)}
  (hP : ∀ i j : Fin (m + 1), i < j →
    (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2))
  (hQ : ∀ i j : Fin (m + 1), i < j →
    (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1))
  (hPQ : P.shape = Q.shape) (β : Equiv.Perm (Fin (m + 1)))
  (Y : HeckeAlgebraB R ((t : R) - 1) t (m + 1))

include hP hQ hPQ in
/-- **The compressed algebra of the element is a line.** -/
theorem youngElt_mul_mul_eq_smul (y : HeckeAlgebraB R ((t : R) - 1) t (m + 1)) :
    youngElt t P Q β Y * y * youngElt t P Q β Y =
      seminormalRep ht (m + 1) (youngElt t P Q β Y * y) P P • youngElt t P Q β Y := by
  apply seminormalRep_injective ht
  rw [map_mul, map_smul]
  ext U V
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hU : U = P
  · subst hU
    rw [Finset.sum_eq_single U (fun W _ hW => by
      rw [seminormalRep_youngElt_of_ne ht hP hQ hPQ β Y hW V, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
  · rw [seminormalRep_youngElt_of_ne ht hP hQ hPQ β Y hU V, mul_zero]
    refine Finset.sum_eq_zero fun W _ => ?_
    rw [map_mul, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_eq_zero fun W' _ => by
      rw [seminormalRep_youngElt_of_ne ht hP hQ hPQ β Y hU W', zero_mul, zero_mul]

end HeckeAlgebraB.ContentRep

namespace Homfly

variable {K : Type*} [Field K] (x s : Kˣ) {z : K} (hz : z = (s : K) - ((s⁻¹ : Kˣ) : K))

include hz in
/-- **The compressed algebra of the element of a diagram is a line.** -/
theorem exists_mul_mul_eq_smul (ht : Admissible (s * s)) (μ : YoungDiagram) {n : ℕ}
    (h : μ.cells.card = n) (u : SkeinAlgebra K ((x⁻¹ : Kˣ) : K) z n) :
    ∃ c : K, braidSkeinClass ((x⁻¹ : Kˣ) : K) z n (aistonMortonAt x s μ h) * u *
        braidSkeinClass ((x⁻¹ : Kˣ) : K) z n (aistonMortonAt x s μ h) =
      c • braidSkeinClass ((x⁻¹ : Kˣ) : K) z n (aistonMortonAt x s μ h) := by
  obtain ⟨w, rfl⟩ := (heckeToSkein x s hz n).surjective u
  cases n with
  | zero =>
    obtain ⟨r, rfl⟩ := Induced.eq_algebraMap_of_le_one (Nat.zero_le 1) w
    refine ⟨r, ?_⟩
    rw [aistonMortonAt, braidSkeinClass_aistonMortonAt_zero x s μ h, one_mul, mul_one, AlgEquiv.commutes,
      Algebra.algebraMap_eq_smul_one]
  | succ m =>
    obtain ⟨P, Q, β, Y, -, hPQ, hP, hQ, -, -, he⟩ := exists_youngElt x s hz μ h
    refine ⟨seminormalRep ht (m + 1) (youngElt (s * s) P Q β Y * rev _ _ w) P P, ?_⟩
    rw [aistonMortonAt, ← he, heckeToSkein_apply, ← map_mul, ← map_mul, ← map_smul]
    congr 1
    conv_lhs => arg 1; arg 2; rw [← rev_rev _ _ w]
    rw [← rev_mul, ← rev_mul, ← mul_assoc, youngElt_mul_mul_eq_smul ht hP hQ hPQ, map_smul]

/-- **Primitive idempotents of a block.**  Let `e * e = α • e` with `α ≠ 0` and let every `e y e`
be a multiple of `e`.  A map that does not depend on the order of two factors takes at a primitive
idempotent of the ideal of `e` its value at `α⁻¹ • e`. -/
theorem map_eq_of_primitive_of_mem_span {A M : Type*} [Ring A] [Algebra K A] [AddCommGroup M]
    [Module K M] (τ : A →ₗ[K] M) (hτ : ∀ a b, τ (a * b) = τ (b * a)) {e u : A} {α : K}
    (hα : α ≠ 0) (hee : e * e = α • e) (hline : ∀ y, ∃ c : K, e * y * e = c • e) (hu : u ≠ 0)
    (huu : u * u = u)
    (hprim : ∀ a b, a * a = a → b * b = b → a * b = 0 → b * a = 0 → a + b = u → a = 0 ∨ b = 0)
    (hmem : u ∈ TwoSidedIdeal.span {e}) : τ u = τ (α⁻¹ • e) := by
  -- some compressed product is not zero
  obtain ⟨a, b, hab⟩ : ∃ a b, e * b * u * a * e ≠ 0 := by
    by_contra hcon
    have h0 : ∀ a b, e * b * u * a * e = 0 := fun a b =>
      by_contra fun h => hcon ⟨a, b, h⟩
    have h1 : ∀ a b, e * b * u * a * u = 0 := by
      suffices h : ∀ y ∈ TwoSidedIdeal.span {e}, ∀ a b, e * b * u * a * y = 0 from h u hmem
      intro y hy
      induction hy using TwoSidedIdeal.span_induction with
      | mem y hy => cases hy; exact h0
      | zero => intros; rw [mul_zero]
      | add y y' _ _ hy hy' => intros a b; rw [mul_add, hy, hy', add_zero]
      | neg y _ hy => intros a b; rw [mul_neg, hy, neg_zero]
      | left_absorb c y _ hy => intros a b; rw [← mul_assoc, mul_assoc _ a c, hy]
      | right_absorb c y _ hy => intros a b; rw [← mul_assoc, hy, zero_mul]
    have h2 : ∀ y ∈ TwoSidedIdeal.span {e}, ∀ a b, y * b * u * a * u = 0 := by
      intro y hy
      induction hy using TwoSidedIdeal.span_induction with
      | mem y hy => cases hy; exact h1
      | zero => intros; simp
      | add y y' _ _ hy hy' => intros a b; simp only [add_mul, hy, hy', add_zero]
      | neg y _ hy => intros a b; simp only [neg_mul, hy, neg_zero]
      | left_absorb c y _ hy =>
        intros a b
        have := hy a b
        simp only [mul_assoc] at this ⊢
        rw [this, mul_zero]
      | right_absorb c y _ hy =>
        intros a b
        have := hy a (c * b)
        simp only [mul_assoc] at this ⊢
        exact this
    have h3 := h2 u hmem 1 1
    simp only [mul_one, huu] at h3
    exact hu h3
  obtain ⟨c, hc⟩ := hline (b * u * a)
  have hc0 : c ≠ 0 := fun h => hab (by
    rw [h, zero_smul, ← mul_assoc, ← mul_assoc] at hc
    exact hc)
  set A' := u * a * e with hA
  set B' := e * b * u with hB
  have hBA : B' * A' = c • e := by
    rw [← hc, hA, hB]
    simp only [← mul_assoc]
    rw [mul_assoc (e * b) u u, huu]
  have hAeB : A' * e * B' = α • (A' * B') := by
    rw [hA, mul_assoc (u * a) e e, hee, mul_smul_comm, smul_mul_assoc]
  set f := (c * α)⁻¹ • (A' * B') with hf
  have hAB : (A' * B') * (A' * B') = (c * α) • (A' * B') := by
    rw [mul_assoc A', ← mul_assoc B', hBA, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hAeB,
      smul_smul]
  have hff : f * f = f := by
    rw [hf, smul_mul_smul_comm, hAB, smul_smul]
    congr 1
    field_simp
  have huf : u * f = f := by
    rw [hf, mul_smul_comm, ← mul_assoc]
    congr 2
    rw [hA, ← mul_assoc, ← mul_assoc, huu]
  have hfu : f * u = f := by
    rw [hf, smul_mul_assoc, mul_assoc]
    congr 2
    rw [hB, mul_assoc _ u u, huu]
  have hf0 : f ≠ 0 := fun h => by
    have h0 : A' * B' = 0 := by
      rw [hf, smul_eq_zero] at h
      exact h.resolve_left (inv_ne_zero (mul_ne_zero hc0 hα))
    have h1 : (B' * A') * (B' * A') = 0 := by
      rw [mul_assoc B', ← mul_assoc A', h0, zero_mul, mul_zero]
    rw [hBA, smul_mul_smul_comm, hee, smul_smul, smul_eq_zero] at h1
    have he0 := h1.resolve_left (mul_ne_zero (mul_ne_zero hc0 hc0) hα)
    exact hab (by rw [he0, mul_zero])
  have hfu' : f = u := by
    rcases hprim f (u - f) hff (by rw [sub_mul, mul_sub, mul_sub, huu, huf, hfu, hff]; abel)
      (by rw [mul_sub, hfu, hff, sub_self]) (by rw [sub_mul, huf, hff, sub_self])
      (add_sub_cancel f u) with h | h
    · exact absurd h hf0
    · exact (sub_eq_zero.1 h).symm
  rw [← hfu', hf, map_smul, hτ, hBA, map_smul, map_smul, smul_smul]
  congr 1
  field_simp

end Homfly
