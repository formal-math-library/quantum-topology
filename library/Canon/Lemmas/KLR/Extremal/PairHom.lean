import Canon.Lemmas.KLR.Extremal.CornerMap
import Canon.Lemmas.KLR.Extremal.LastDots
import Canon.Lemmas.KLR.Extremal.Slides

/-!
# The cyclotomic quotient in the block of a cap

For a longest word the diagrams of the block of a cap act on the cyclotomic quotient of the quiver
Hecke algebra, so that those with a strand on the right of the right red end act by zero.

## Main results

* `KLR.Extremal.boxHom_eq_zero`: the cyclotomic ideal vanishes between the red ends.
* `KLR.Extremal.exists_pairHom`: the map to the quotient.
-/

namespace KLR.Extremal

open KLRAlgebra FurtherNotions.Webster QuantumGroup KLR.CupCap FloerLinks.Webster FoamCat.Webster
open FurtherTheory.Webster (between boxHom betweenHom betweenHom_idem betweenHom_dot
  betweenHom_cross mk_dot_pow_between_eq_zero)

variable {I k : Type*} [Field k] {C : CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  [hQ : Fact (IsParameterPolynomials C Q)] {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ}
  {j : Fin (l + 1)} {g : Multiset I}

omit hQ in
/-- The cyclotomic ideal vanishes between the red ends. -/
theorem boxHom_eq_zero {x : KLRAlgebra Q g} (hx : x ∈ cycIdeal Q (lamPlus j.castSucc) g) :
    boxHom lamPlus j g Q x = 0 := by
  refine cycIdeal_induction (p := fun x => boxHom lamPlus j g Q x = 0) (fun a b => ?_) (map_zero _)
    (fun x y hx hy => by rw [map_add, hx, hy, add_zero]) hx
  suffices h : boxHom lamPlus j g Q (firstDots Q (lamPlus j.castSucc) g) = 0 by
    rw [map_mul, map_mul, h, mul_zero, zero_mul]
  rw [firstDots, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rcases Nat.eq_zero_or_pos (Multiset.card g) with h0 | h0
  · rw [label_of_le s h0.le]
    exact map_zero _
  · have h1 := mk_dot_pow_between_eq_zero (Q := Q) (lamPlus := lamPlus) (j := j) s ⟨0, h0⟩ rfl
    rw [(IsSlide.refl s).dot_pow_mul, ← betweenHom_idem, ← map_mul, ← dotAt_val,
      ← dotAt_pow_mul_idem_comm] at h1
    rw [label_of_lt s h0]
    exact h1

variable [Fintype I] [DecidableEq I] {w : List I} (hw : C.IsLongestWord w)
  (hg : (letters (extremalSequence C w fun i => (lamPlus j.castSucc i : ℤ)) : Multiset I) = g)
  (hmu : ∀ i, dualWeight C w (lamPlus j.castSucc) i ≤ lamPlus j.succ i)
include hw hg hmu

/-- **The map to the cyclotomic quotient**: the diagrams between the red ends are themselves, those
with a strand on the right of the right red end are zero. -/
theorem exists_pairHom : ∃ F : TensorProductAlgebra Q (capPair lamPlus j) g →ₐ[k]
    KLRAlgebra Q g ⧸ cycIdeal Q (lamPlus j.castSucc) g,
      (∀ x, F (boxHom lamPlus j g Q x) = Ideal.Quotient.mk _ x) ∧
        ∀ s : StendhalTriple (capPair lamPlus j) g, (s.kappa 1 : ℕ) < Multiset.card g →
          F (TensorProductAlgebra.idem Q _ s) = 0 := by
  obtain ⟨s₀⟩ := Seq.nonempty g
  have h : EntersIn Q (capPair lamPlus j) (· = 1) (cycIdeal Q (lamPlus j.castSucc) g)
      (between lamPlus j s₀).kappa := by
    refine ⟨fun {m s t} h hs => ?_, fun {m s t} h ht => ?_⟩ <;> have h1 := h.kappa_eq <;>
      have h2 := h.strand.isLt <;> have h3 := h.strand_val <;>
      obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · have h0 : (s.kappa 0 : ℕ) = 0 := by rw [hs]; rfl
      rw [if_neg (by decide), h0]
      exact dotAt_pow_mul_idem_mem_cycIdeal ((label_of_lt s.seq (by omega)).trans
        (congrArg (fun a => some (s.seq a)) (Fin.ext (h3.trans h0).symm)))
    · have h0 : (s.kappa 1 : ℕ) = Multiset.card g := by rw [hs]; rfl
      omega
    · have h0 : (t.kappa 0 : ℕ) = 0 := by rw [ht]; rfl
      omega
    · have h0 : (t.kappa 1 : ℕ) = Multiset.card g := by rw [ht]; rfl
      have h4 : (s.kappa 1 : ℕ) = Multiset.card g - 1 := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (hmu (s.seq h.strand))
      rw [if_pos rfl, h4]
      show dotAt Q g (Multiset.card g - 1) ^ lamPlus j.succ (s.seq h.strand) * idem Q s.seq ∈ _
      rw [hm, pow_add, mul_assoc]
      exact Ideal.mul_mem_left _ _ (dotAt_last_pow_mul_idem_mem hw hg
        ((label_of_lt s.seq (by omega)).trans
          (congrArg (fun a => some (s.seq a)) (Fin.ext (h3.trans h4).symm))))
  let f := TensorProductAlgebra.lift Q (capPair lamPlus j) (cornerHom C h) fun s hs =>
    cornerHom_idem_of_ne C h fun e => by
      obtain ⟨a, ha⟩ := hs
      have h1 := ha 0
      rw [e] at h1
      exact Nat.not_lt_zero _ h1
  have hf : ∀ x, f (TensorProductAlgebra.mk Q _ x) = cornerHom C h x :=
    TensorProductAlgebra.lift_mk Q _ _ _
  have hidem : ∀ s, f (boxHom lamPlus j g Q (idem Q s)) = Ideal.Quotient.mk _ (idem Q s) := fun s =>
    (hf _).trans (cornerHom_eq_mk C h ((congrArg _ (betweenHom_idem s)).trans
      (cutRep_idem C Q _ _ _)))
  refine ⟨f, fun x => ?_, fun s hs => (hf _).trans (cornerHom_idem_of_ne C h fun e => ?_)⟩
  · let S : Subalgebra k (KLRAlgebra Q g) :=
      { carrier := {x | f (boxHom lamPlus j g Q x) = Ideal.Quotient.mk _ x}
        mul_mem' := fun {x y} hx hy => by
          show f (boxHom lamPlus j g Q (x * y)) = Ideal.Quotient.mk _ (x * y)
          rw [map_mul, map_mul, map_mul, hx, hy]
        add_mem' := fun {x y} hx hy => by
          show f (boxHom lamPlus j g Q (x + y)) = Ideal.Quotient.mk _ (x + y)
          rw [map_add, map_add, map_add, hx, hy]
        algebraMap_mem' := fun r => by
          show f (boxHom lamPlus j g Q _) = Ideal.Quotient.mkₐ k _ _
          rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, ← sum_idem, map_sum,
            map_sum, map_sum]
          exact congrArg _ (Finset.sum_congr rfl fun s _ => hidem s) }
    exact mem_of_generators Q S hidem
      (fun a s => (hf _).trans (cornerHom_eq_mk C h ((congrArg _ (betweenHom_dot a s)).trans
        (cutRep_dot C Q _ _ _ _))))
      (fun a s => (hf _).trans (cornerHom_eq_mk C h ((congrArg _ (betweenHom_cross a s)).trans
        (cutRep_cross C Q _ _ _ _ _)))) x
  · have h0 : (s.kappa 1 : ℕ) = Multiset.card g := by rw [e]; rfl
    omega

end KLR.Extremal
