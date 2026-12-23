/-
Links of a lattice gauge theory that have no end in common commute.
-/
import Canon.Lemmas.Hopf.LatticeAlgebra.Basic
import Canon.Lemmas.Hopf.LatticeAlgebra.LocalData
import Canon.Lemmas.Hopf.RMatrix

/-!
# Links without a common end

The braid relation of two links that have no end in common contains the R-matrix of the gauge
algebra in the two link representations. At every vertex one of the two representations is the
counit, so this matrix is the identity and the links commute.

* `Hopf.LatticeAlgebra.braidCoeff_of_apart`: the coefficients are those of the identity.
* `Hopf.LatticeAlgebra.commute_link_of_apart`: the generators of the two links commute.
-/

open TensorProduct Coalgebra

noncomputable section

namespace Hopf.LatticeAlgebra

variable {S L ι : Type*} [Fintype S] [DecidableEq S] {G : S → Type*} [∀ x, Ring (G x)]
  [∀ x, HopfAlgebra ℂ (G x)] {n : ι → Type*} [∀ I, Fintype (n I)] [∀ I, DecidableEq (n I)]
  (Γ : Combinatorics.CiliatedLinkGraph S L) (D : GaugeData G n)

/-- At a vertex away from the ends of `i` the local R-matrix is the identity in the
representations of `i` and of any other link. -/
theorem tensorMatrix_rMatrix_of_ne_left (i j : L) (I J : ι) {x : S}
    (hs : x ≠ Γ.target (Γ.reverse i)) (ht : x ≠ Γ.target i) :
    tensorMatrix (D.edgeRep Γ i I) (D.edgeRep Γ j J)
      (Algebra.TensorProduct.map (PiTensorProduct.singleAlgHom x)
        (PiTensorProduct.singleAlgHom x) (D.rMatrix x)) = 1 := by
  have h : (tensorMatrix (D.edgeRep Γ i I) (D.edgeRep Γ j J)).comp
      (Algebra.TensorProduct.map (PiTensorProduct.singleAlgHom x)
        (PiTensorProduct.singleAlgHom x)) =
      (kronRight.comp ((D.edgeRep Γ j J).comp (PiTensorProduct.singleAlgHom x))).comp
        (counitLeft ℂ (G x)) := by
    refine Algebra.TensorProduct.ext' fun a b => ?_
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, tensorMatrix_tmul,
      D.edgeRep_single_of_ne Γ i I hs ht, counitLeft_tmul, map_smul, kronRight_apply,
      Matrix.smul_kronecker]
  have h' := DFunLike.congr_fun h (D.rMatrix x)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, (D.isUniversal x).counitLeft_eq_one, map_one] at h'
  exact h'

/-- At a vertex away from the ends of `j` the local R-matrix is the identity in the
representations of `j` and of any other link. -/
theorem tensorMatrix_rMatrix_of_ne_right (i j : L) (I J : ι) {x : S}
    (hs : x ≠ Γ.target (Γ.reverse j)) (ht : x ≠ Γ.target j) :
    tensorMatrix (D.edgeRep Γ i I) (D.edgeRep Γ j J)
      (Algebra.TensorProduct.map (PiTensorProduct.singleAlgHom x)
        (PiTensorProduct.singleAlgHom x) (D.rMatrix x)) = 1 := by
  have h : (tensorMatrix (D.edgeRep Γ i I) (D.edgeRep Γ j J)).comp
      (Algebra.TensorProduct.map (PiTensorProduct.singleAlgHom x)
        (PiTensorProduct.singleAlgHom x)) =
      (kronLeft.comp ((D.edgeRep Γ i I).comp (PiTensorProduct.singleAlgHom x))).comp
        (counitRight ℂ (G x)) := by
    refine Algebra.TensorProduct.ext' fun a b => ?_
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, tensorMatrix_tmul,
      D.edgeRep_single_of_ne Γ j J hs ht, counitRight_tmul, map_smul, kronLeft_apply,
      Matrix.kronecker_smul]
  have h' := DFunLike.congr_fun h (D.rMatrix x)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, (D.isUniversal x).counitRight_eq_one, map_one] at h'
  exact h'

/-- The R-matrix of the gauge algebra is the identity in the representations of two links that
have no end in common. -/
theorem braidCoeff_of_apart (i j : L) (htt : Γ.target i ≠ Γ.target j)
    (hts : Γ.target i ≠ Γ.target (Γ.reverse j)) (hst : Γ.target (Γ.reverse i) ≠ Γ.target j)
    (hss : Γ.target (Γ.reverse i) ≠ Γ.target (Γ.reverse j)) (I J : ι) (δ α : n I × n I)
    (γ β : n J × n J) :
    braidCoeff Γ D i j I J δ α γ β = if δ = α ∧ γ = β then 1 else 0 := by
  have h : tensorMatrix (D.edgeRep Γ i I) (D.edgeRep Γ j J) D.univR = 1 := by
    refine (Finset.map_noncommProd _ _ _ _).trans
      ((Finset.noncommProd_eq_pow_card _ _ _ 1 fun x _ => ?_).trans (one_pow _))
    by_cases hi : x = Γ.target i ∨ x = Γ.target (Γ.reverse i)
    · refine tensorMatrix_rMatrix_of_ne_right Γ D i j I J ?_ ?_ <;> rcases hi with rfl | rfl <;>
        assumption
    · exact tensorMatrix_rMatrix_of_ne_left Γ D i j I J (fun h => hi (.inr h))
        fun h => hi (.inl h)
  simp [braidCoeff, h, Matrix.one_apply, Prod.ext_iff]

/-- Two links that have no end in common commute. -/
theorem commute_link_of_apart (hΓ : (∀ i, Γ.target (Γ.reverse i) ≠ Γ.target i) ∧
      Function.Injective fun i => (Γ.target (Γ.reverse i), Γ.target i)) (i j : L)
    (htt : Γ.target i ≠ Γ.target j) (hts : Γ.target i ≠ Γ.target (Γ.reverse j))
    (hst : Γ.target (Γ.reverse i) ≠ Γ.target j)
    (hss : Γ.target (Γ.reverse i) ≠ Γ.target (Γ.reverse j)) (I J : ι) (α : n I × n I)
    (β : n J × n J) : Commute (link Γ hΓ D i I α) (link Γ hΓ D j J β) := by
  refine (link_mul_link_of_apart Γ hΓ D i j htt hts hst hss I J α β).trans ?_
  simp only [braidCoeff_of_apart Γ D i j htt hts hst hss, ite_smul, one_smul, zero_smul, ite_and,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Hopf.LatticeAlgebra
