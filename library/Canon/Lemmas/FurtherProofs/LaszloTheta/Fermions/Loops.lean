/-
Loops of traceless matrices on the forms on frames.
-/
import Canon.Lemmas.ConformalBlock.Integrable.VacuumUniversal
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.SeriesFamilies
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.Commutator
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.CrossSum
import Canon.Lemmas.FurtherProofs.LaszloTheta.ThetaForm

/-!
# Loops of matrices on the forms on frames

Traceless matrices of Laurent series multiply the rows of the `r × N` matrices, so they act on the
forms on the frames of such matrices. The scalar by which these actions miss the commutators is `r`
times the residue of the trace of the product of one matrix and the derivative of the other.

## Main results

* `LaszloTheta.isLoopMap_rowsMul`: traceless matrices act on the forms on frames.
* `LaszloTheta.windowCocycle_sub`: the scalar.
-/

noncomputable section

open Function
open scoped TensorProduct
open CFT LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloTheta

variable {N r : ℕ}

theorem rowsMul_apply (A : Matrix (Fin N) (Fin N) (LaurentSeries ℂ))
    (v : Fin r × Fin N → LaurentSeries ℂ) (k : Fin r × Fin N) :
    rowsMul r A v k = ∑ j, A k.2 j * v (k.1, j) :=
  rfl

theorem rowsMul_mul (A B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
    rowsMul r (A * B) = rowsMul r A ∘ₗ rowsMul r B := by
  refine LinearMap.ext fun v => funext fun k => ?_
  simp only [rowsMul_apply, LinearMap.comp_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

theorem rowsMul_sub (A B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
    rowsMul r (A - B) = rowsMul r A - rowsMul r B := by
  refine LinearMap.ext fun v => funext fun k => ?_
  simp only [rowsMul_apply, LinearMap.sub_apply, Pi.sub_apply, Matrix.sub_apply, sub_mul,
    Finset.sum_sub_distrib]

/-- The entries of the action on the standard vectors. -/
theorem coordinate_rowsMul (A : Matrix (Fin N) (Fin N) (LaurentSeries ℂ))
    (k l : ℕ × (Fin r × Fin N)) : coordinate k (rowsMul r A (standardFrame l)) =
      if k.2.1 = l.2.1 then (A k.2.2 l.2.2).coeff (k.1 - l.1) else 0 := by
  change (∑ j, A k.2.2 j * standardFrame l (k.2.1, j)).coeff k.1 = _
  rw [Finset.sum_eq_single l.2.2]
  · split_ifs with h
    · rw [h, standardFrame, Pi.single_eq_same]
      conv_lhs => rw [← sub_add_cancel (k.1 : ℤ) l.1]
      rw [HahnSeries.coeff_mul_single_add, mul_one]
    · rw [standardFrame, Pi.single_apply,
        if_neg fun h' : (k.2.1, l.2.2) = l.2 => h (Prod.ext_iff.1 h').1, mul_zero]
      rfl
  · intro j _ hj
    rw [standardFrame, Pi.single_apply, if_neg fun h' => hj (congrArg Prod.snd h'), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **Traceless matrices of Laurent series act on the forms on frames.** -/
theorem isLoopMap_rowsMul {A : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)} {q : ℕ}
    (hA : ∀ i j, ∀ k < -(q : ℤ), (A i j).coeff k = 0) (htr : A.trace.coeff 0 = 0) :
    IsLoopMap q (rowsMul r A) where
  map_mem n v hv k m hm := by
    rw [rowsMul_apply, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h := Propagation.VanishesBelow.mul (a := -(q : ℤ)) (b := n) (hA k.2 j) (hv (k.1, j))
    exact h m (by omega)
  sum_eq_zero j := by
    simp only [coordinate_rowsMul, if_true, sub_self, Fintype.sum_prod_type_right,
      Finset.sum_const, ← Finset.smul_sum]
    rw [← HahnSeries.coeff_sum]
    exact (congrArg _ htr).trans (smul_zero _)

/-- The scalar of two matrices from the places on the two sides of a power. -/
theorem windowCocycle_rowsMul (A B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) (m q : ℕ) :
    windowCocycle (rowsMul r A) (rowsMul r B) m (m + q) =
      r * ∑ c, ∑ d, crossSum (A c d) (B d c) m q := by
  have hsdiff : window (Fin r × Fin N) (m + q) \ window _ m =
      Finset.Ico m (m + q) ×ˢ Finset.univ := by
    ext l
    simp only [Finset.mem_sdiff, mem_window, Finset.mem_product, Finset.mem_Ico, Finset.mem_univ,
      and_true]
    omega
  have hval : ∀ (i j : ℕ) (x y : Fin r × Fin N),
      coordinate (i, x) (rowsMul r A (standardFrame (j, y))) *
        coordinate (j, y) (rowsMul r B (standardFrame (i, x))) = if x.1 = y.1 then
          (A x.2 y.2).coeff (i - j) * (B y.2 x.2).coeff (j - i) else 0 := fun i j x y => by
    rw [coordinate_rowsMul, coordinate_rowsMul]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact zero_mul _
    · exact zero_mul _
  rw [windowCocycle, hsdiff, window, Finset.sum_product]
  simp only [Finset.sum_product, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, hval,
    Fintype.sum_prod_type_right, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, crossSum]
  refine congrArg _ (Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => ?_))
  rw [Finset.sum_comm (s := Finset.univ)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- The central charge: the scalar of two matrices is `r` times the residue of the trace of their
product. -/
theorem windowCocycle_sub {A B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)} {m q : ℕ} (hm : q ≤ m)
    (hA : ∀ i j, ∀ k < -(q : ℤ), (A i j).coeff k = 0)
    (hB : ∀ i j, ∀ k < -(q : ℤ), (B i j).coeff k = 0) :
    windowCocycle (rowsMul r B) (rowsMul r A) m (m + q) -
      windowCocycle (rowsMul r A) (rowsMul r B) m (m + q) =
        r * ∑ c, ∑ d, LaurentSeries.residuePairing ℂ (A c d) (B d c) := by
  rw [windowCocycle_rowsMul, windowCocycle_rowsMul, ← mul_sub, Finset.sum_comm,
    ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun d _ => crossSum_sub hm (hA c d) (hB d c)

end LaszloTheta

end
