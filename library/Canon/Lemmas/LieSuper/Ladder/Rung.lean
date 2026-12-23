import Canon.Lemmas.LieSuper.Ladder.RungCubic
import Canon.Lemmas.LieSuper.Ladder.Basic
import Canon.Lemmas.LieSuper.Ladder.Chain
import Canon.Lemmas.LieSuper.Ladder.Crossings
import Canon.Lemmas.LieSuper.SuperTriangle
import Canon.LieSuper.DiagramTensor

/-!
# One rung of the ladder

The tensor of the ladder with three legs in a metrized Lie superalgebra is a sum over the labels
of the half-edges of a product of structure constants, one for each vertex, and of Casimir
coefficients, one for each edge. This file sums out the labels of one rung: the vector entering
the lower rail is bracketed with a dual vector, and the endomorphism carried by the upper rail is
composed with the map `ad` of the corresponding basis vector. By induction the sum over all
labels is the ladder operator.

## Main definitions

* `LieSuperalgebraB.ladderTop`: the coefficients of the endomorphism carried by the upper rail.
* `LieSuperalgebraB.rungWeight`, `LieSuperalgebraB.railWeight`: the weights of a rung and of the
  edges between two rungs.

## Main results

* `LieSuperalgebraB.sum_rungWeight_mul_railWeight`: summing out one rung.
* `LieSuperalgebraB.sum_chainSum_rungWeight`: the sum over the labels of all rungs is the ladder
  operator.
-/

noncomputable section

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram

section Vertices

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {w : Module.Basis ι K L}

/-- The coefficients of an endomorphism `X` placed at the top of a ladder: the matrix of the form
`-B (X ·) ·` in a basis, with its first index raised. -/
def ladderTop (B : LinearMap.BilinForm K L) (w : Module.Basis ι K L) (X : Module.End K L)
    (c μ : ι) : K :=
  ∑ α, casimirMatrix B w μ α * -B (X (w α)) (w c)

variable (hG : IsUnit (LinearMap.BilinForm.toMatrix w B).det)

include hG in
/-- The coordinates of a vector are its pairings with the basis, contracted with the Casimir
coefficients. -/
theorem sum_form_mul_casimirMatrix (Z : L) (p : ι) :
    ∑ s, B Z (w s) * casimirMatrix B w s p = w.repr Z p := by
  rw [repr_eq_form_dualVec hG]
  simp only [dualVec, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

include hG in
/-- A lower vertex of the ladder: the vector coming from the left is bracketed with the vector
of the rung. -/
theorem sum_repr_mul_structure_mul_casimirMatrix (y : L) (i p : ι) :
    ∑ j, ∑ k, w.repr y j * -B (g.bracket (w i) (w j)) (w k) * casimirMatrix B w k p =
      -w.repr (g.bracket (w i) y) p := by
  rw [Finset.sum_comm]
  have h1 : ∀ k, ∑ j, w.repr y j * -B (g.bracket (w i) (w j)) (w k) * casimirMatrix B w k p =
      -(B (g.bracket (w i) y) (w k) * casimirMatrix B w k p) := by
    intro k
    conv_rhs => rw [← w.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [h1]
  rw [Finset.sum_neg_distrib, sum_form_mul_casimirMatrix hG]

include hG in
/-- The coefficients of the top endomorphism contracted with a vector. -/
theorem sum_ladderTop_mul_form (X : Module.End K L) (c : ι) (Y : L) :
    ∑ k, ladderTop B w X c k * -B Y (w k) = B (X Y) (w c) := by
  unfold ladderTop
  have h1 : ∀ k, (∑ α, casimirMatrix B w k α * -B (X (w α)) (w c)) * -B Y (w k) =
      ∑ α, B Y (w k) * casimirMatrix B w k α * B (X (w α)) (w c) := by
    intro k
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ => by ring
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_form_mul_casimirMatrix hG]
  conv_rhs => rw [← w.sum_repr Y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

include hG in
/-- An upper vertex of the ladder: the top endomorphism is composed with the map `ad` of the
vector of the rung. -/
theorem sum_ladderTop_mul_structure_mul_casimirMatrix (X : Module.End K L) (c i p : ι) :
    ∑ j, ∑ k, ladderTop B w X c k * -B (g.bracket (w i) (w j)) (w k) * casimirMatrix B w p j =
      -ladderTop B w (X ∘ₗ g.bracket (w i)) c p := by
  have h1 : ∀ j, ∑ k, ladderTop B w X c k * -B (g.bracket (w i) (w j)) (w k) *
      casimirMatrix B w p j = casimirMatrix B w p j * B (X (g.bracket (w i) (w j))) (w c) := by
    intro j
    rw [← Finset.sum_mul, sum_ladderTop_mul_form hG, mul_comm]
  simp only [h1]
  unfold ladderTop
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.comp_apply]; ring

include hG in
/-- The last upper vertex of the ladder: its free end is contracted with the top vertex. -/
theorem sum_ladderTop_mul_structure_mul_casimirMatrix_last (X : Module.End K L) (c i : ι) :
    ∑ j, ∑ k, ladderTop B w X c k * -B (g.bracket (w i) (w j)) (w k) * casimirMatrix B w j c =
      B (X (g.bracket (w i) (dualVec B w c))) (w c) := by
  have h1 : ∀ j, ∑ k, ladderTop B w X c k * -B (g.bracket (w i) (w j)) (w k) *
      casimirMatrix B w j c = casimirMatrix B w j c * B (X (g.bracket (w i) (w j))) (w c) := by
    intro j
    rw [← Finset.sum_mul, sum_ladderTop_mul_form hG, mul_comm]
  simp only [h1]
  simp only [dualVec, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- A rung of the ladder: the Casimir coefficients turn the vector at its lower end into the
dual vector of the index at its upper end. -/
theorem sum_casimirMatrix_mul_repr_bracket (y : L) (p e : ι) :
    ∑ i, casimirMatrix B w i e * w.repr (g.bracket (w i) y) p =
      w.repr (g.bracket (dualVec B w e) y) p := by
  simp only [dualVec, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

omit [DecidableEq ι] in
/-- A sum over two labellings of three points is a sum over six indices, the labels of the first
points of the two labellings first. -/
theorem sum_prod_fin_three {M : Type*} [AddCommMonoid M] (f : ι → ι → ι → ι → ι → ι → M) :
    ∑ x : (Fin 3 → ι) × (Fin 3 → ι), f (x.1 0) (x.1 1) (x.1 2) (x.2 0) (x.2 1) (x.2 2) =
      ∑ i, ∑ i', ∑ j, ∑ k, ∑ j', ∑ k', f i j k i' j' k' := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ s : Fin 3 → ι, ∑ t : Fin 3 → ι, f (s 0) (s 1) (s 2) (t 0) (t 1) (t 2) =
      ∑ i', ∑ j', ∑ k', f (s 0) (s 1) (s 2) i' j' k' := fun s => sum_fin_three _
  simp only [h1]
  rw [sum_fin_three (fun i j k => ∑ i', ∑ j', ∑ k', f i j k i' j' k')]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ∀ j, ∑ k, ∑ i', ∑ j', ∑ k', f i j k i' j' k' =
      ∑ i', ∑ k, ∑ j', ∑ k', f i j k i' j' k' := fun j => Finset.sum_comm
  simp only [h2]
  exact Finset.sum_comm

omit [DecidableEq ι] in
/-- A product of a scalar and two double sums as a sum over four indices. -/
theorem mul_sum_sum_mul_sum_sum (a : K) (A C : ι → ι → K) :
    a * (∑ j, ∑ k, A j k) * (∑ j', ∑ k', C j' k') = ∑ j, ∑ k, ∑ j', ∑ k', a * A j k * C j' k' := by
  rw [Finset.mul_sum _ _ a, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum _ _ a, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.mul_sum]

/-- The weight of a rung of the ladder with the labels `x.1` at its lower vertex and `x.2` at
its upper vertex: the Casimir coefficient of the rung and the structure constants of the two
vertices. -/
def rungWeight (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L) (w : Module.Basis ι K L)
    (x : (Fin 3 → ι) × (Fin 3 → ι)) : K :=
  casimirMatrix B w (x.1 0) (x.2 0) * -B (g.bracket (w (x.1 0)) (w (x.1 1))) (w (x.1 2)) *
    -B (g.bracket (w (x.2 0)) (w (x.2 1))) (w (x.2 2))

/-- The weight of the two edges of the rails between consecutive rungs of the ladder with labels
`x` and `y`: their Casimir coefficients. -/
def railWeight (B : LinearMap.BilinForm K L) (w : Module.Basis ι K L)
    (x y : (Fin 3 → ι) × (Fin 3 → ι)) : K :=
  casimirMatrix B w (x.1 2) (y.1 1) * casimirMatrix B w (y.2 2) (x.2 1)

include hG in
/-- **One rung of the ladder.** Summing out the labels of the first rung replaces the vector `y`
entering the lower rail by its brackets with the dual vectors, and the endomorphism `X` at the
top by its composites with the maps `ad` of the basis vectors. -/
theorem sum_rungWeight_mul_railWeight (X : Module.End K L) (y : L) (c : ι)
    (x' : (Fin 3 → ι) × (Fin 3 → ι)) :
    ∑ x : (Fin 3 → ι) × (Fin 3 → ι),
        w.repr y (x.1 1) * ladderTop B w X c (x.2 2) * rungWeight g B w x * railWeight B w x x' =
      ∑ e, w.repr (g.bracket (dualVec B w e) y) (x'.1 1) *
        ladderTop B w (X ∘ₗ g.bracket (w e)) c (x'.2 2) := by
  unfold rungWeight railWeight
  rw [sum_prod_fin_three (fun i j k i' j' k' => w.repr y j * ladderTop B w X c k' *
    (casimirMatrix B w i i' * -B (g.bracket (w i) (w j)) (w k) *
      -B (g.bracket (w i') (w j')) (w k')) *
    (casimirMatrix B w k (x'.1 1) * casimirMatrix B w (x'.2 2) j'))]
  have h1 : ∀ i i', ∑ j, ∑ k, ∑ j', ∑ k', w.repr y j * ladderTop B w X c k' *
      (casimirMatrix B w i i' * -B (g.bracket (w i) (w j)) (w k) *
        -B (g.bracket (w i') (w j')) (w k')) *
      (casimirMatrix B w k (x'.1 1) * casimirMatrix B w (x'.2 2) j') =
      casimirMatrix B w i i' * w.repr (g.bracket (w i) y) (x'.1 1) *
        ladderTop B w (X ∘ₗ g.bracket (w i')) c (x'.2 2) := by
    intro i i'
    have h2 := mul_sum_sum_mul_sum_sum (casimirMatrix B w i i')
      (fun j k => w.repr y j * -B (g.bracket (w i) (w j)) (w k) * casimirMatrix B w k (x'.1 1))
      (fun j' k' => ladderTop B w X c k' * -B (g.bracket (w i') (w j')) (w k') *
        casimirMatrix B w (x'.2 2) j')
    rw [sum_repr_mul_structure_mul_casimirMatrix hG,
      sum_ladderTop_mul_structure_mul_casimirMatrix hG] at h2
    rw [show casimirMatrix B w i i' * w.repr (g.bracket (w i) y) (x'.1 1) *
        ladderTop B w (X ∘ₗ g.bracket (w i')) c (x'.2 2) =
      casimirMatrix B w i i' * -w.repr (g.bracket (w i) y) (x'.1 1) *
        -ladderTop B w (X ∘ₗ g.bracket (w i')) c (x'.2 2) by ring, h2]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun k' _ => ?_
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← sum_casimirMatrix_mul_repr_bracket, Finset.sum_mul]

end Vertices

section Induction

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- The supertrace of an endomorphism through the form: the sum of its matrix coefficients
between the dual vectors and the vectors of a homogeneous basis. -/
theorem sum_form_apply_dualVec_basis (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (Y : Module.End K L) :
    ∑ c, B (Y (dualVec B b.basis c)) (b.basis c) = g.supertrace Y := by
  have key := RungCalc.sum_dual_symm h b (B ∘ₗ Y) (fun _ => 1)
  simp only [one_mul, LinearMap.comp_apply, smul_eq_mul] at key
  rw [key, RungCalc.supertrace_eq_sum h b]

/-- The ladder with one rung: the sum over the labels of the rung and over the label of the
edge that closes the upper rail. -/
theorem sum_rungWeight_eq (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) (X : Module.End K L)
    (y : L) (a₁ : ι) :
    ∑ c, ∑ x : (Fin 3 → ι) × (Fin 3 → ι),
        b.basis.repr y (x.1 1) * ladderTop B b.basis X c (x.2 2) * rungWeight g B b.basis x *
          (casimirMatrix B b.basis (x.1 2) a₁ * casimirMatrix B b.basis (x.2 1) c) =
      -B (ladderOp g B b 1 X y) (dualVec B b.basis a₁) := by
  have hG := h.isUnit_det_toMatrix b.basis
  set w := b.basis with hw
  have h1 : ∀ c, ∑ x : (Fin 3 → ι) × (Fin 3 → ι),
        w.repr y (x.1 1) * ladderTop B w X c (x.2 2) * rungWeight g B w x *
          (casimirMatrix B w (x.1 2) a₁ * casimirMatrix B w (x.2 1) c) =
      ∑ i, ∑ i', casimirMatrix B w i i' * -w.repr (g.bracket (w i) y) a₁ *
        B (X (g.bracket (w i') (dualVec B w c))) (w c) := by
    intro c
    unfold rungWeight
    rw [sum_prod_fin_three (fun i j k i' j' k' => w.repr y j * ladderTop B w X c k' *
      (casimirMatrix B w i i' * -B (g.bracket (w i) (w j)) (w k) *
        -B (g.bracket (w i') (w j')) (w k')) *
      (casimirMatrix B w k a₁ * casimirMatrix B w j' c))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    have h2 := mul_sum_sum_mul_sum_sum (casimirMatrix B w i i')
      (fun j k => w.repr y j * -B (g.bracket (w i) (w j)) (w k) * casimirMatrix B w k a₁)
      (fun j' k' => ladderTop B w X c k' * -B (g.bracket (w i') (w j')) (w k') *
        casimirMatrix B w j' c)
    rw [sum_repr_mul_structure_mul_casimirMatrix hG,
      sum_ladderTop_mul_structure_mul_casimirMatrix_last hG] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun k' _ => ?_
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  have h3 : ∀ i, ∑ c, ∑ i', casimirMatrix B w i i' * -w.repr (g.bracket (w i) y) a₁ *
        B (X (g.bracket (w i') (dualVec B w c))) (w c) =
      ∑ i', casimirMatrix B w i i' * -w.repr (g.bracket (w i) y) a₁ *
        g.supertrace (X ∘ₗ g.bracket (w i')) := by
    intro i
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [← Finset.mul_sum, ← sum_form_apply_dualVec_basis h b (X ∘ₗ g.bracket (w i'))]
    rfl
  simp only [h3]
  rw [Finset.sum_comm]
  have h4 : ladderOp g B b 1 X y =
      ∑ e, g.supertrace (X ∘ₗ g.bracket (w e)) • g.bracket (dualVec B w e) y := by
    simp only [ladderOp, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, ← hw]
  rw [h4, map_sum, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← repr_eq_form_dualVec hG,
    ← sum_casimirMatrix_mul_repr_bracket, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The ladder operator as a sum over the labels of the rungs.** The sum over the labels of
`m + 1` rungs, with the vector `y` entering the lower rail, the endomorphism `X` on the upper
rail closed by a contraction, and the lower rail leaving with the label `a₁`, is a matrix
coefficient of the ladder operator with `m + 1` rungs. -/
theorem sum_chainSum_rungWeight (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) (m : ℕ)
    (X : Module.End K L) (y : L) (a₁ : ι) :
    ∑ c, chainSum (rungWeight g B b.basis) (railWeight B b.basis) m
        (fun x => b.basis.repr y (x.1 1) * ladderTop B b.basis X c (x.2 2))
        (fun x => casimirMatrix B b.basis (x.1 2) a₁ * casimirMatrix B b.basis (x.2 1) c) =
      -B (ladderOp g B b (m + 1) X y) (dualVec B b.basis a₁) := by
  have hG := h.isUnit_det_toMatrix b.basis
  induction m generalizing X y with
  | zero =>
    simp only [chainSum_zero]
    exact sum_rungWeight_eq h b X y a₁
  | succ m ih =>
    simp only [chainSum_succ, sum_rungWeight_mul_railWeight hG, chainSum_sum_left]
    rw [Finset.sum_comm]
    simp only [ih]
    rw [Finset.sum_neg_distrib]
    congr 1
    conv_rhs => rw [ladderOp]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]

end Induction

end LieSuperalgebraB
