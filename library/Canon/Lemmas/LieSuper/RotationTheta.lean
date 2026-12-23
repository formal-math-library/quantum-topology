import Canon.Lemmas.LieSuper.RotationEnveloping
import Canon.Lemmas.LieSuper.StateSum
import Canon.Lemmas.Jacobi.StateSumValues

/-!
# The theta graph of the rotation algebra with minus the dot product

With all degrees even and a multiple `c` of the identity matrix on the edges, the signed state
sum of a diagram is `c` to the number of its edges times the plain state sum over the colourings
of the edges. Minus the dot product metrizes the rotation algebra, and the tensor of the theta
graph for this form is `6`: the three edges carry the coefficient `-1` and the two vertices the
alternating tensor.
-/

namespace Jacobi

namespace Diagram

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- With all degrees even and `c` times the identity matrix on the edges, the weight of a
labelling of the half-edges is `c` to the number of edges if the two ends of every edge have
the same label, and `0` otherwise. -/
theorem edgeWeight_zero_diag (c : R) {n m : ℕ} (D : Diagram (Fin n) (Fin m))
    (l : HalfEdge (Fin n) (Fin m) → ι) :
    edgeWeight (fun _ => (0 : ZMod 2)) (fun i j => if i = j then c else 0) rank D.pair l =
      if D.IsColoring l then
        c ^ (Finset.univ.filter fun x => rank x < rank (D.pair x)).card else 0 := by
  have hcs : koszul R (edgeRank rank D.pair) rank
      (fun x => (fun _ : ι => (0 : ZMod 2)) (l x)) = 1 := by
    unfold koszul
    refine Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun y _ => ?_
    rw [if_neg]
    simp
  unfold edgeWeight
  rw [hcs, one_mul]
  beta_reduce
  split_ifs with hc
  · rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_congr rfl fun x _ => if_pos (hc x).symm, Finset.prod_const]
  · obtain ⟨x, hx⟩ := not_forall.mp hc
    rcases lt_or_gt_of_ne (fun e => D.pair_ne x (rank_injective n m e)) with hlt | hlt
    · refine Finset.prod_eq_zero (Finset.mem_univ (D.pair x)) ?_
      rw [D.pair_pair, if_pos hlt, if_neg hx]
    · refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      rw [if_pos hlt, if_neg (Ne.symm hx)]

/-- With all degrees even and `c` times the identity matrix on the edges, the signed state sum
is `c` to the number of edges times the plain state sum over the colourings of the edges. -/
theorem superStateSum_zero_diag (c : R) (F : ι → ι → ι → R) {n m : ℕ}
    (D : Diagram (Fin n) (Fin m)) (a : Fin m → ι) :
    superStateSum (fun _ => (0 : ZMod 2)) (fun i j => if i = j then c else 0) F D a =
      c ^ (Finset.univ.filter fun x : HalfEdge (Fin n) (Fin m) =>
        rank x < rank (D.pair x)).card * D.stateSum F a := by
  unfold superStateSum stateSum
  rw [Finset.mul_sum,
    ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin n × Fin 3) (Fin m) ι).symm,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [edgeWeight_zero_diag]
    have e : (Equiv.sumArrowEquivProdArrow (Fin n × Fin 3) (Fin m) ι).symm (s, a) =
        Sum.elim s a := rfl
    rw [e]
    by_cases hc : D.IsColoring (Sum.elim s a)
    · rw [if_pos hc, if_pos ⟨hc, fun _ => rfl⟩]
      rfl
    · rw [if_neg hc, if_neg (fun h => hc h.1), zero_mul, mul_zero]
  · intro c' _ hca
    rw [if_neg (by rintro ⟨_, h⟩; exact hca (funext h)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

end Diagram

end Jacobi

namespace LieSuperalgebraB

namespace Witness

open Matrix Jacobi Jacobi.Diagram

/-- The rotation algebra is metrized by minus the dot product. -/
theorem isMetrized_rotation_neg_dotForm : rotation.IsMetrized (-dotForm) := by
  have h := isMetrized_rotation_dotForm
  refine ⟨⟨fun x hx => h.nondegenerate.1 x fun y => ?_,
    fun y hy => h.nondegenerate.2 y fun x => ?_⟩,
    fun x hx y hy => ?_, fun i j x y hx hy => ?_, fun x y z => ?_⟩
  · have h1 := hx y
    rwa [LinearMap.neg_apply, LinearMap.neg_apply, neg_eq_zero] at h1
  · have h1 := hy x
    rwa [LinearMap.neg_apply, LinearMap.neg_apply, neg_eq_zero] at h1
  · have h1 := h.even x hx y hy
    simp [h1.1, h1.2]
  · have h1 := h.supersymmetric i j x y hx hy
    simp only [LinearMap.neg_apply]
    rw [h1]
    ring
  · have h1 := h.invariant x y z
    simp only [LinearMap.neg_apply]
    rw [h1]

/-- For the rotation algebra with minus the dot product, the tensor of the theta graph is `6`:
a factor `-1` for each of the three edges, and the alternating tensor at the two vertices. -/
theorem tensorCoeff_neg_dotForm_theta (a : Fin 0 → Fin 3) :
    rotation.tensorCoeff (-dotForm) rotationBasis
      (theta.relabelLegs (Equiv.equivOfIsEmpty Empty (Fin 0))) a = 6 := by
  have h1 : rotationBasis.degree = fun _ => 0 := funext rotationBasis_degree
  have h2 : casimirMatrix (-dotForm) rotationBasis.basis =
      fun i j => if i = j then (-1 : ℚ) else 0 := by
    funext i j
    exact casimirMatrix_neg_dotForm_rotationBasis i j
  have h3 : (fun i j k => -(-dotForm) (rotation.bracket (rotationBasis.basis i)
      (rotationBasis.basis j)) (rotationBasis.basis k)) =
      fun i j k => Int.castRingHom ℚ (epsilonInt i j k) := by
    funext i j k
    rw [rotationBasis_basis, LinearMap.neg_apply, LinearMap.neg_apply, neg_neg, rotation_bracket,
      dotForm_apply, Pi.basisFun_apply, Pi.basisFun_apply, Pi.basisFun_apply, dotProduct_single,
      mul_one, cross_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [epsilonInt]
  have hcard : (Finset.univ.filter fun x : HalfEdge (Fin 2) (Fin 0) =>
      rank x < rank ((theta.relabelLegs (Equiv.equivOfIsEmpty Empty (Fin 0))).pair x)).card =
      3 := by decide
  unfold tensorCoeff
  rw [h1, h2, h3, superStateSum_zero_diag, stateSum_ringHom, stateSum_relabelLegs,
    stateSum_epsilonInt_theta, hcard]
  norm_num

end Witness

end LieSuperalgebraB
