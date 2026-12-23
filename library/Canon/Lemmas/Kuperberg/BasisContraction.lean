/-
Full contraction of a multilinear form on the dual with a multilinear form, computed in a basis.
-/
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Contraction of two multilinear forms in a basis

Let `V` be a module with a finite basis `b`, and `X` a finite index set. For a function `F` of
`X`-tuples of linear forms on `V` and a function `G` of `X`-tuples of vectors of `V`, the
*contraction in the basis `b`* is the sum over all ways `a` of attaching a basis index to every
element of `X` of `F (b^{a x})_x * G (b_{a x})_x`, where `b^i` is the coordinate form dual to
the basis vector `b_i`.

When `F` and `G` are multilinear this is the canonical pairing of the two tensors: it does not
depend on the basis, a linear endomorphism applied in any slot can be moved from one side to the
other, and an expansion of one side into products of evaluations turns the contraction into a
finite sum of values of the other side.
-/

open Function Module

namespace Kuperberg

variable {k : Type*} [CommSemiring k] {V : Type*} [AddCommMonoid V] [Module k V]
variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- The contraction in the basis `b` of a function `F` of `X`-tuples of linear forms with a
function `G` of `X`-tuples of vectors: the sum over all assignments `a : X → ι` of basis indices
of `F (fun x => b.coord (a x)) * G (fun x => b (a x))`. -/
noncomputable def basisContraction (b : Basis ι k V) (F : (X → Dual k V) → k)
    (G : (X → V) → k) : k :=
  ∑ a : X → ι, F (fun x => b.coord (a x)) * G (fun x => b (a x))

/-- Expansion of a multilinear form in a basis: its value on any tuple of vectors is the sum over
index assignments of the product of the coordinates times its value on basis vectors. -/
theorem multilinear_eq_sum_coord [DecidableEq ι] (b : Basis ι k V)
    (G : MultilinearMap k (fun _ : X => V) k) (v : X → V) :
    G v = ∑ a : X → ι, (∏ x, b.coord (a x) (v x)) * G (fun x => b (a x)) := by
  conv_lhs => rw [show v = fun x => ∑ i, b.coord i (v x) • b i from
    funext fun x => by simp [b.sum_repr]]
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]

/-- Expansion of a multilinear form on the dual in the dual of a basis: its value on any tuple
of linear forms is the sum over index assignments of the product of their values on basis
vectors times its value on coordinate forms. -/
theorem multilinear_dual_eq_sum_apply [DecidableEq ι] (b : Basis ι k V)
    (F : MultilinearMap k (fun _ : X => Dual k V) k) (f : X → Dual k V) :
    F f = ∑ a : X → ι, (∏ x, f x (b (a x))) * F (fun x => b.coord (a x)) := by
  conv_lhs => rw [show f = fun x => ∑ i, f x (b i) • b.coord i from
    funext fun x => (b.sum_dual_apply_smul_coord (f x)).symm]
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]

/-- If `F` is, on coordinate forms, a finite sum of products of evaluations at vectors `w t x`
with coefficients `c t`, then its contraction with a multilinear `G` is the sum of the values
`c t * G (w t)`. -/
theorem basisContraction_eq_sum_of_left [DecidableEq ι] (b : Basis ι k V)
    {F : (X → Dual k V) → k} (G : MultilinearMap k (fun _ : X => V) k)
    {S : Type*} (s : Finset S) (c : S → k) (w : S → X → V)
    (hF : ∀ a : X → ι, F (fun x => b.coord (a x)) = ∑ t ∈ s, c t * ∏ x, b.coord (a x) (w t x)) :
    basisContraction b F G = ∑ t ∈ s, c t * G (w t) := by
  unfold basisContraction
  simp_rw [hF, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [multilinear_eq_sum_coord b G (w t), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- If `G` is, on basis vectors, a finite sum of products of values of linear forms `φ t x` with
coefficients `c t`, then its contraction with a multilinear `F` is the sum of the values
`c t * F (φ t)`. -/
theorem basisContraction_eq_sum_of_right [DecidableEq ι] (b : Basis ι k V)
    (F : MultilinearMap k (fun _ : X => Dual k V) k) {G : (X → V) → k}
    {S : Type*} (s : Finset S) (c : S → k) (φ : S → X → Dual k V)
    (hG : ∀ a : X → ι, G (fun x => b (a x)) = ∑ t ∈ s, c t * ∏ x, φ t x (b (a x))) :
    basisContraction b F G = ∑ t ∈ s, c t * F (φ t) := by
  unfold basisContraction
  simp_rw [hG, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [multilinear_dual_eq_sum_apply b F (φ t), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The contraction of two multilinear forms does not depend on the basis. -/
theorem basisContraction_eq_of_basis [DecidableEq ι] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (b : Basis ι k V) (b' : Basis ι' k V)
    (F : MultilinearMap k (fun _ : X => Dual k V) k) (G : MultilinearMap k (fun _ : X => V) k) :
    basisContraction b (⇑F) (⇑G) = basisContraction b' (⇑F) (⇑G) := by
  rw [basisContraction_eq_sum_of_left b G Finset.univ
    (fun a' : X → ι' => F (fun x => b'.coord (a' x))) (fun a' x => b' (a' x))]
  · rfl
  · intro a
    rw [multilinear_dual_eq_sum_apply b' F]
    refine Finset.sum_congr rfl fun a' _ => ?_
    ring

/-- A linear endomorphism in every slot can be moved across the contraction: transposes acting
on the forms fed to `F` give the same number as the endomorphisms acting on the vectors fed to
`G`. -/
theorem basisContraction_comp [DecidableEq ι] (b : Basis ι k V)
    (F : MultilinearMap k (fun _ : X => Dual k V) k) (G : MultilinearMap k (fun _ : X => V) k)
    (T : X → V →ₗ[k] V) :
    basisContraction b (fun f => F fun x => f x ∘ₗ T x) (⇑G) =
      basisContraction b (⇑F) (fun h => G fun x => T x (h x)) := by
  rw [basisContraction_eq_sum_of_left b G Finset.univ
    (fun a' : X → ι => F (fun x => b.coord (a' x))) (fun a' x => T x (b (a' x)))]
  · rfl
  · intro a
    rw [multilinear_dual_eq_sum_apply b F]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp [mul_comm]

section Expansion

open TensorProduct

/-- Expansion of a vector in a basis under a linear form: `∑ i, b.coord i v * L (b i) = L v`. -/
theorem sum_coord_mul_apply (b : Basis ι k V) (v : V) (L : V →ₗ[k] k) :
    ∑ i, b.coord i v * L (b i) = L v := by
  have h : L v = L (∑ i, b.repr v i • b i) := by rw [b.sum_repr]
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, Basis.coord_apply]

/-- Expansion of two vectors in a basis under a bilinear form. -/
theorem sum_coord_mul_coord_mul_apply (b : Basis ι k V) (v w : V) (B : V →ₗ[k] V →ₗ[k] k) :
    ∑ i, ∑ j, b.coord i v * b.coord j w * B (b i) (b j) = B v w := by
  have h : ∀ i, ∑ j, b.coord i v * b.coord j w * B (b i) (b j) = b.coord i v * B (b i) w := by
    intro i
    rw [← sum_coord_mul_apply b w (B (b i)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h]
  exact sum_coord_mul_apply b v (B.flip w)

/-- Expansion of a tensor in a basis under a bilinear form: the sum over pairs of basis vectors of
the coordinates of `t` times `B` is `B` applied to `t`. -/
theorem sum_coord_coord_mul_apply (b : Basis ι k V) (t : V ⊗[k] V) (B : V →ₗ[k] V →ₗ[k] k) :
    ∑ i, ∑ j, LinearMap.mul' k k (TensorProduct.map (b.coord i) (b.coord j) t) * B (b i) (b j) =
      TensorProduct.lift B t := by
  induction t with
  | zero => simp
  | tmul v w =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, TensorProduct.lift.tmul]
    exact sum_coord_mul_coord_mul_apply b v w B
  | add s t hs ht =>
    simp only [map_add, add_mul, Finset.sum_add_distrib, hs, ht]

/-- A sum over functions on `Fin 1` is a sum over their values. -/
theorem sum_fin_one_arrow {M : Type*} [AddCommMonoid M] (F : ι → M) :
    ∑ a : Fin 1 → ι, F (a 0) = ∑ i, F i := by
  rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
  simp

/-- A sum over functions on `Fin 2` is a double sum over their two values. -/
theorem sum_fin_two_arrow {M : Type*} [AddCommMonoid M] (F : ι → ι → M) :
    ∑ a : Fin 2 → ι, F (a 0) (a 1) = ∑ i, ∑ j, F i j := by
  rw [← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  simp

end Expansion

end Kuperberg
