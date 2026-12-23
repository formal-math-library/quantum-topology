import Canon.Bridge.Proofs.Braid.Pure
import Canon.Lemmas.LinkPoly.JonesNegOneClosure
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BurauConway

/-!
# The normalised Burau minor and the Alexander polynomial of a closed braid

`Canon.BraidWord.burauValue v w` is a minor of a Burau matrix of the braid word `w`, at `t = v²` and
normalised by the exponent sum. In every field it is a value of the Alexander polynomial
`Burau.alexander` of the closed braid and of its Conway polynomial `Burau.conwayPolynomial`.

## Main results

* `Published2.Links.Braid.burauValue_eq_alexander`: the value at `t = v²` of the Alexander
  polynomial, times `-v` for an even number of components.
* `Published2.Links.Braid.burauValue_eq_conwayPolynomial`: the value at `z = v - v⁻¹` of the Conway
  polynomial.
-/

noncomputable section

open LaurentPolynomial

namespace Published2.Links.Braid

open Burau Canon.BraidWord
open _root_.Braid (BraidGroup)
open _root_.Braid.BraidGroup (mk exponentSum)

variable {n m : ℕ} {R : Type*} [CommRing R]

/-- The Burau matrix of a letter whose strands carry the colour `t` is the inverse of the Burau
matrix with the parameters `t⁻¹` and `1`. -/
private theorem burauLetter_const (t : Rˣ) (l : Fin (n - 1) × Bool) :
    burauLetter (fun _ => t) l =
      ((cond l.2 (gen t⁻¹ 1 l.1) (gen t⁻¹ 1 l.1)⁻¹)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) := by
  obtain ⟨i, b⟩ := l
  have hlo : Canon.BraidGroup.left i = lo i := rfl
  have hhi : Canon.BraidGroup.right i = hi i := rfl
  have hne := lo_ne_hi i
  have ht := t.inv_mul
  ext p q
  cases b
  · simp only [cond_false, inv_inv, gen_val, burauLetter, Matrix.of_apply, hlo, hhi, blockMat,
      block]
    split_ifs <;> simp_all [mul_sub, eq_comm]
  · simp only [cond_true, gen_inv_val, burauLetter, Matrix.of_apply, hlo, hhi, blockMat, blockInv]
    split_ifs <;> simp_all [eq_comm]

/-- The Burau matrix of a word whose strands all carry the colour `t`. -/
private theorem burauMatrix_const (t : Rˣ) (w : List (Fin (n - 1) × Bool)) :
    burauMatrix w (fun _ => t) =
      ((rep t⁻¹ 1 n (mk n (FreeGroup.mk w))⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) :
        Matrix (Fin n) (Fin n) R) := by
  rw [map_inv, rep_mk]
  induction w with
  | nil => simp [burauMatrix]
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons, mul_inv_rev, Units.val_mul, ← ih, ← burauLetter_const]
    rfl

/-- The minor of the Burau matrix of a word whose strands all carry the colour `t`. -/
private theorem burauMinor_const (t : Rˣ) (w : List (Fin (m + 1 - 1) × Bool)) :
    burauMinor w (fun _ => t) = alex t 1 (mk (m + 1) (FreeGroup.mk w)) := by
  rw [burauMinor_eq_adjugate, burauMatrix_const, adjugate_one_sub_rep, alex_comm t,
    alex_eq_mul_alex_inv 1 t]
  simp [fixedVec, Matrix.vecMulVec_apply, mul_comm]

/-- The exponent sums of a braid word agree. -/
private theorem exponentSum_ofWord (w : List (Fin (n - 1) × Bool)) :
    Canon.BraidGroup.exponentSum (Canon.BraidGroup.ofWord w) =
      exponentSum n (mk n (FreeGroup.mk w)) := by
  rw [← _root_.Braid.groupEquiv_mk]
  refine DFunLike.congr_fun (_root_.Braid.BraidGroup.hom_ext
    (φ := Canon.BraidGroup.exponentSum.comp (Bridge.Braid.groupEquiv n).toMonoidHom)
    (ψ := exponentSum n) fun i => ?_) (mk n (FreeGroup.mk w))
  rw [exponentSum, _root_.Braid.BraidGroup.lift_σ]
  exact (congrArg _ (Bridge.Braid.groupEquiv_σ i)).trans (Canon.BraidGroup.exponentSum_σ i)

variable {K : Type*} [Field K] (v : Kˣ) (w : List (Fin (m + 1 - 1) × Bool))

/-- **The normalised Burau minor is a value of the Alexander polynomial.** For a word `w` on `m + 1`
strands with exponent sum `e` it is the value at `t = v²` of the Alexander polynomial of the closure
of the braid, times `-v` if `m - e` is odd. -/
theorem burauValue_eq_alexander :
    burauValue v w =
      (if Even ((m : ℤ) - Multiplicative.toAdd (exponentSum (m + 1) (mk (m + 1) (FreeGroup.mk w))))
        then 1 else -(v : K)) *
        eval₂ (Int.castRingHom K) (v ^ 2) (alexander (mk (m + 1) (FreeGroup.mk w))) := by
  rw [burauValue, burauMinor_const, exponentSum_ofWord, eval₂_alexander, ← mul_assoc]
  congr 1
  show _ = _ * (((v ^ 2) ^ (((m : ℤ) - _) / 2) : Kˣ) : K)
  generalize (m : ℤ) - Multiplicative.toAdd (exponentSum (m + 1) (mk (m + 1) (FreeGroup.mk w))) = z
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' z
  · rw [if_pos (even_two_mul k), one_mul, Int.mul_ediv_cancel_left k two_ne_zero,
      (even_two_mul k).neg_zpow, zpow_mul]
    rfl
  · rw [if_neg (Int.not_even_iff_odd.2 (odd_two_mul_add_one k)), zpow_add_one, zpow_mul,
      even_two.neg_zpow, show (2 * k + 1) / 2 = k by omega, Units.val_mul, mul_comm, Units.val_neg]
    rfl

/-- **The normalised Burau minor is a value of the Conway polynomial** of the closed braid, at
`z = v - v⁻¹`. -/
theorem burauValue_eq_conwayPolynomial :
    burauValue v w = Polynomial.aeval ((v : K) - ((v⁻¹ : Kˣ) : K))
      (conwayPolynomial (mk (m + 1) (FreeGroup.mk w))) := by
  let φ : ℤ[T;T⁻¹] →ₐ[ℤ] K := (eval₂ (Int.castRingHom K) v).toIntAlgHom
  have hT : ∀ k : ℤ, φ (T k) = ((v ^ k : Kˣ) : K) := eval₂_T _ v
  have hz : φ (T 1 - T (-1)) = (v : K) - ((v⁻¹ : Kˣ) : K) := by
    rw [map_sub, hT, hT, zpow_one, zpow_neg_one]
  have h2 : ∀ p, φ (AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) p) =
      eval₂ (Int.castRingHom K) (v ^ 2) p := eval₂_mapDomain_two_mul v
  rw [← hz, Polynomial.aeval_algHom_apply, aeval_conwayPolynomial, burauValue_eq_alexander,
    map_mul, h2, apply_ite φ, map_one, map_neg, hT, zpow_one]
  rfl

end Published2.Links.Braid
