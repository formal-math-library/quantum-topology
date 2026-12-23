/-
The dual of the Lefschetz operator on the coefficients of forms.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Coefficients

/-!
# The dual Lefschetz operator on coefficients

For a skew endomorphism `A` of `ℝⁿ` the contraction of forms with the bivector of `A` lowers the
degree by two.  Its commutator with the product with a covector is a contraction, it is natural for
orthogonal maps, and for an orthogonal complex structure `J` this gives the pointwise form of the
Kähler identity.

## Main definitions

* `FurtherNotions.WeightFiltration.dualLefschetz A`: the contraction with the bivector of `A`.

## Main results

* `FurtherNotions.WeightFiltration.contraction_pull`: contractions of pulled back forms.
* `FurtherNotions.WeightFiltration.dualLefschetz_pull`: naturality.
* `FurtherNotions.WeightFiltration.pull_dualLefschetz_wedge_sub`: the pointwise Kähler identity.
-/

open Module FormCoeff
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherNotions.WeightFiltration

variable {n : ℕ}

/-- A linear identity for the coefficients of forms may be checked on products of covectors. -/
theorem coeff_induction {P : Coeff n → Prop} (hadd : ∀ u v, P u → P v → P (u + v))
    (hsmul : ∀ (r : ℝ) u, P u → P (r • u)) (h0 : P (algCoeff (monomial ∅)))
    (hw : ∀ a u, P u → P (wedge a u)) (u : Coeff n) : P u := by
  have hm : ∀ S : Finset (Fin n), P (algCoeff (monomial S)) := fun S => by
    induction S using Finset.induction_on_min with
    | empty => exact h0
    | insert a S h ih =>
      rw [monomial_insert h, algCoeff_covector_mul]
      exact hw a _ ih
  have hu : u = ∑ S, u S • algCoeff (monomial S) := by
    ext T
    simp [algCoeff_monomial, Pi.single_apply]
  rw [hu]
  refine Finset.sum_induction _ P hadd ?_ fun S _ => hsmul _ _ (hm S)
  simpa using hsmul 0 _ h0

/-- The pull-back keeps the form of degree zero. -/
theorem pull_monomial_empty (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    pull L (algCoeff (monomial ∅)) = algCoeff (monomial ∅) := by
  show algCoeff (ExteriorAlgebra.map L.toLinearMap.dualMap
    (ofCoeff (algCoeff (monomial ∅)))) = _
  rw [ofCoeff_algCoeff, monomial_empty, map_one]

/-- A contraction kills the form of degree zero. -/
theorem contraction_monomial_empty (a : Fin n) : contraction a (algCoeff (monomial ∅)) = 0 := by
  ext S
  simp [contraction_apply, algCoeff_monomial]

/-- The contraction of a product with a covector. -/
theorem contraction_wedge (a b : Fin n) (u : Coeff n) :
    contraction a (wedge b u) = (if b = a then u else 0) - wedge b (contraction a u) :=
  eq_sub_of_add_eq' (wedge_contraction_add b a u)

/-- **The contraction of a pulled back form.** -/
theorem contraction_pull (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (u : Coeff n) :
    contraction k (pull L u) = ∑ j, L (stdBasis n k) j • pull L (contraction j u) := by
  induction u using coeff_induction with
  | hadd u v hu hv => simp only [map_add, hu, hv, smul_add, Finset.sum_add_distrib]
  | hsmul r u hu =>
    simp only [map_smul, hu, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  | h0 => simp [pull_monomial_empty, contraction_monomial_empty]
  | hw a u hu =>
    simp only [pull_wedge, map_sum, map_smul, contraction_wedge, map_sub, smul_sub,
      Finset.sum_sub_distrib, hu, apply_ite (pull L), map_zero, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- The coefficient of degree zero of a pulled back form. -/
theorem inner_monomial_empty_pull (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (u : Coeff n) : ⟪algCoeff (monomial ∅), pull L u⟫ = ⟪algCoeff (monomial ∅), u⟫ := by
  induction u using coeff_induction with
  | hadd u v hu hv => rw [map_add, inner_add_right, inner_add_right, hu, hv]
  | hsmul r u hu => rw [map_smul, real_inner_smul_right, real_inner_smul_right, hu]
  | h0 => rw [pull_monomial_empty]
  | hw a u _ =>
    have h : ∀ b w, ⟪algCoeff (monomial ∅), wedge b w⟫ = (0 : ℝ) := fun b (w : Coeff n) => by
      rw [real_inner_comm, inner_wedge_left, contraction_monomial_empty, inner_zero_right]
    rw [pull_wedge, inner_sum, h]
    exact Finset.sum_eq_zero fun k _ => by rw [real_inner_smul_right, h, mul_zero]

/-- **The pull-backs along a map and its transpose are adjoint.** -/
theorem inner_pull_left {N T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (h : ∀ i j, N (stdBasis n i) j = T (stdBasis n j) i) (u v : Coeff n) :
    ⟪pull N u, v⟫ = ⟪u, pull T v⟫ := by
  induction u using coeff_induction generalizing v with
  | hadd u v hu hv => rw [map_add, inner_add_left, inner_add_left, hu, hv]
  | hsmul r u hu => rw [map_smul, real_inner_smul_left, real_inner_smul_left, hu]
  | h0 => rw [pull_monomial_empty, inner_monomial_empty_pull]
  | hw a u hu =>
    rw [pull_wedge, sum_inner, inner_wedge_left, contraction_pull, inner_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [real_inner_smul_left, real_inner_smul_right, inner_wedge_left, hu, h]

/-- The contraction with the bivector of a skew endomorphism. -/
def dualLefschetz (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Coeff n →L[ℝ] Coeff n :=
  (1 / 2 : ℝ) • ∑ a, ∑ b, A (stdBasis n b) a • (contraction b).comp (contraction a)

/-- The contraction with a bivector at a form. -/
theorem dualLefschetz_apply (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (u : Coeff n) : dualLefschetz A u =
      (1 / 2 : ℝ) • ∑ a, ∑ b, A (stdBasis n b) a • contraction b (contraction a u) := by
  simp [dualLefschetz]

/-- **The commutator with a product with a covector.** -/
theorem dualLefschetz_wedge {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : ∀ i j, A (stdBasis n i) j = -A (stdBasis n j) i) (k : Fin n) (u : Coeff n) :
    dualLefschetz A (wedge k u) =
      wedge k (dualLefschetz A u) + ∑ b, A (stdBasis n b) k • contraction b u := by
  have h : ∀ a b, A (stdBasis n b) a • contraction b (contraction a (wedge k u)) =
      A (stdBasis n b) a • wedge k (contraction b (contraction a u)) +
        ((if k = a then A (stdBasis n b) a • contraction b u else 0) -
          if k = b then A (stdBasis n b) a • contraction a u else 0) := fun a b => by
    rw [contraction_wedge, map_sub, contraction_wedge]
    split_ifs <;> simp [smul_sub] <;> abel
  simp only [dualLefschetz_apply, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, map_smul,
    map_sum, smul_add]
  congr 1
  rw [Finset.sum_comm (f := fun a b => if k = a then A (stdBasis n b) a • contraction b u else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h2 : ∑ a, A (stdBasis n k) a • contraction a u =
      -∑ a, A (stdBasis n a) k • contraction a u := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [hA k a, neg_smul]
  rw [h2, sub_neg_eq_add]
  module

/-- The rows of an orthogonal matrix are orthonormal. -/
theorem sum_apply_mul_apply {N : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hN : ∀ u v, ⟪N u, N v⟫ = ⟪u, v⟫) (i l : Fin n) :
    ∑ b, N (stdBasis n b) i * N (stdBasis n b) l = if i = l then 1 else 0 := by
  let B := (EuclideanSpace.basisFun (Fin n) ℝ).map
    ((N.toLinearMap.isometryOfInner hN).toLinearIsometryEquiv rfl)
  have h := B.sum_inner_mul_inner (EuclideanSpace.basisFun (Fin n) ℝ i)
    (EuclideanSpace.basisFun (Fin n) ℝ l)
  rw [orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i l] at h
  rw [← h]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : B b = N (stdBasis n b) := by simp [B]
  rw [hb, real_inner_comm (EuclideanSpace.basisFun (Fin n) ℝ l),
    EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_inner]

/-- The coordinates of the image of a vector. -/
theorem sum_apply_stdBasis (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ∑ a, v a * A (stdBasis n a) j = A v j := by
  conv_rhs => rw [← (stdBasis n).sum_repr v]
  simp

/-- **The operator is natural for orthogonal maps.** -/
theorem dualLefschetz_pull
    {A B N : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hN : ∀ u v, ⟪N u, N v⟫ = ⟪u, v⟫) (hB : ∀ v, N (B v) = A (N v)) (u : Coeff n) :
    dualLefschetz B (pull N u) = pull N (dualLefschetz A u) := by
  have hc : ∀ j l, ∑ a, ∑ b, B (stdBasis n b) a * (N (stdBasis n a) j * N (stdBasis n b) l) =
      A (stdBasis n l) j := fun j l => by
    rw [Finset.sum_comm]
    have h1 : ∀ b, ∑ a, B (stdBasis n b) a * (N (stdBasis n a) j * N (stdBasis n b) l) =
        ∑ i, A (stdBasis n i) j * (N (stdBasis n b) i * N (stdBasis n b) l) := fun b => by
      simp only [← mul_assoc, ← Finset.sum_mul, sum_apply_stdBasis, hB]
      rw [← sum_apply_stdBasis A]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp only [h1]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_apply_mul_apply hN]
    simp
  have h2 : ∀ a b, contraction b (contraction a (pull N u)) = ∑ j, ∑ l,
      (N (stdBasis n a) j * N (stdBasis n b) l) • pull N (contraction l (contraction j u)) :=
    fun a b => by
      simp only [contraction_pull, map_sum, map_smul, Finset.smul_sum, smul_smul]
  simp only [dualLefschetz_apply, h2, map_smul, map_sum, Finset.smul_sum, smul_smul, ← hc,
    Finset.sum_smul]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]

/-- **The pointwise Kähler identity.** -/
theorem pull_dualLefschetz_wedge_sub
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : ∀ i j, J (stdBasis n i) j = -J (stdBasis n j) i) (k : Fin n) (u : Coeff n) :
    pull J (dualLefschetz J (wedge k u) - wedge k (dualLefschetz J u)) =
      -contraction k (pull J u) := by
  rw [dualLefschetz_wedge hA, add_sub_cancel_left, contraction_pull, map_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hA j k, neg_smul]

end FurtherNotions.WeightFiltration

end
