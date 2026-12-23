/-
Diagram tensors as state sums.
-/
import Canon.Lemmas.Jacobi.StateSum
import Canon.LieSuper.DiagramTensor

/-!
# Diagram tensors as state sums
-/

namespace Jacobi

namespace Diagram

section Even

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- With all degrees even and the identity matrix on the edges, the weight of a labelling of the
half-edges is `1` if the two ends of every edge have the same label, and `0` otherwise. -/
theorem edgeWeight_zero_one {n m : ℕ} (D : Diagram (Fin n) (Fin m))
    (l : HalfEdge (Fin n) (Fin m) → ι) :
    edgeWeight (fun _ => (0 : ZMod 2)) (fun i j => if i = j then (1 : R) else 0) rank D.pair l =
      if D.IsColoring l then 1 else 0 := by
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
  · refine Finset.prod_eq_one fun x _ => ?_
    rw [if_pos (hc x).symm, ite_self]
  · obtain ⟨x, hx⟩ := not_forall.mp hc
    rcases lt_or_gt_of_ne (fun e => D.pair_ne x (rank_injective n m e)) with hlt | hlt
    · refine Finset.prod_eq_zero (Finset.mem_univ (D.pair x)) ?_
      rw [D.pair_pair, if_pos hlt, if_neg hx]
    · refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      rw [if_pos hlt, if_neg (Ne.symm hx)]

/-- With all degrees even and the identity matrix on the edges, the signed state sum
is the plain state sum over the colourings of the edges. -/
theorem superStateSum_zero_one (F : ι → ι → ι → R) {n m : ℕ} (D : Diagram (Fin n) (Fin m))
    (a : Fin m → ι) :
    superStateSum (fun _ => (0 : ZMod 2)) (fun i j => if i = j then (1 : R) else 0) F D a =
      D.stateSum F a := by
  unfold superStateSum stateSum
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin n × Fin 3) (Fin m) ι).symm,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [edgeWeight_zero_one]
    have e : (Equiv.sumArrowEquivProdArrow (Fin n × Fin 3) (Fin m) ι).symm (s, a) =
        Sum.elim s a := rfl
    rw [e]
    by_cases hc : D.IsColoring (Sum.elim s a)
    · rw [if_pos hc, if_pos ⟨hc, fun _ => rfl⟩, one_mul]
      rfl
    · rw [if_neg hc, if_neg (fun h => hc h.1), zero_mul]
  · intro c _ hca
    rw [if_neg]
    rintro ⟨_, h⟩
    exact hca (funext h)
  · intro h
    exact absurd (Finset.mem_univ a) h

end Even

end Diagram

end Jacobi

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram

section Even

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {L : Type*} [AddCommGroup L] [Module R L]

/-- For a Lie algebra (all basis vectors even) with an orthonormal basis, the
coefficients of the tensor of a diagram are the plain state sums of the structure constants
`-B([b i, b j], b k)` over the colourings of the edges: the tensor of a Lie algebra. -/
theorem tensorCoeff_eq_stateSum (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L)
    (b : g.HomogeneousBasis ι) (hp : ∀ i, b.degree i = 0)
    (hB : ∀ i j, B (b.basis i) (b.basis j) = if i = j then 1 else 0) {n m : ℕ}
    (D : Diagram (Fin n) (Fin m)) (a : Fin m → ι) :
    g.tensorCoeff B b D a =
      D.stateSum (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k)) a := by
  have h1 : b.degree = fun _ => 0 := funext hp
  have h2 : casimirMatrix B b.basis = fun i j => if i = j then (1 : R) else 0 := by
    have h3 : LinearMap.BilinForm.toMatrix b.basis B = 1 := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply, hB, Matrix.one_apply]
    unfold casimirMatrix
    rw [h3, inv_one]
    ext i j
    rw [Matrix.one_apply]
  unfold tensorCoeff
  rw [h1, h2]
  exact superStateSum_zero_one _ D a

end Even

section General

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a metrized Lie superalgebra over a field and a homogeneous basis, the tensor
is defined on the space of diagrams modulo AS and IHX: the tensor of the class of a diagram has
the state sums of the diagram as its coefficients. -/
theorem diagramTensor_of_isMetrized (k : Type*) [CommRing k] [Algebra k K]
    {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) {n m : ℕ} (D : Diagram (Fin n) (Fin m)) :
    g.diagramTensor k B b m (Space.of k n D) = g.tensorCoeff B b D := by
  unfold diagramTensor
  rw [dif_pos h]
  exact Space.lift_of _ _ _ _ n D

end General

end LieSuperalgebraB
