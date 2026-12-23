import Canon.Lemmas.LieSuper.EnvelopingValue
import Canon.Lemmas.LieSuper.SuperTriangle
import Canon.Lemmas.LieSuper.RotationTripod

/-!
# The tensor of a diagram with its factors permuted without signs

For a Lie algebra the factors of the Casimir tensors of a diagram are brought into their places
by a plain permutation. For a Lie superalgebra this is a mistake: two factors of odd degree that
change their order must give a sign. This file studies the result of the mistake, the sum in
which every basis vector is given the degree `0`, so that it can be told apart from the tensor
of the diagram. It does not depend on the basis, an algebra map may be applied to it factor by
factor, and on the tripod it is a sum over the structure constants.

## Main definitions

* `LieSuperalgebraB.plainValue`: the image of the tensor of a numbered diagram, with the factors
  permuted without signs, under a linear map to an algebra.

## Main statements

* `LieSuperalgebraB.plainValue_eq_of_basis`: independence of the basis.
* `LieSuperalgebraB.algHom_plainValue`: the image under a homomorphism of algebras.
* `LieSuperalgebraB.plainValue_tripod`, `LieSuperalgebraB.plainValue_tripod_map`: the value on
  the tripod.
-/

noncomputable section

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram LieSuper

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {A : Type*} [Semiring A] [Algebra K A]

/-- The image under a linear map `f` to an algebra of the tensor of a diagram with numbered
vertices and legs, computed in a basis `b` with **all basis vectors taken of degree `0`**: the
sum, over the labellings `a` of the legs, of the state sum without Koszul signs times the product
`f (b (a 0)) * ⋯ * f (b (a (m - 1)))`. For a Lie superalgebra with a nonzero odd part this is
not the image of the tensor of the diagram. -/
def plainValue (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (b : Module.Basis ι K L) (f : L →ₗ[K] A) {n m : ℕ} (D : Diagram (Fin n) (Fin m)) : A :=
  ∑ a : Fin m → ι, superStateSum (fun _ => (0 : ZMod 2)) (fun i j => casimirMatrix B b i j)
      (fun i j k => -B (g.bracket (b i) (b j)) (b k)) D a •
    (List.ofFn fun i => f (b (a i))).prod

/-- The sum without signs does not depend on the basis in which it is computed; the two bases
may be indexed by different types, and nothing is asked of the form. -/
theorem plainValue_eq_of_basis (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (b : Module.Basis ι K L) (b' : Module.Basis ι' K L) (f : L →ₗ[K] A) {n m : ℕ}
    (D : Diagram (Fin n) (Fin m)) :
    g.plainValue B b' f D = g.plainValue B b f D := by
  unfold plainValue
  have h1 : ∀ a' : Fin m → ι', superStateSum (fun _ => (0 : ZMod 2)) (fun i j => casimirMatrix B b' i j)
      (fun i j k => -B (g.bracket (b' i) (b' j)) (b' k)) D a' •
      (List.ofFn fun i => f (b' (a' i))).prod =
      ∑ a : Fin m → ι, (superStateSum (fun _ => (0 : ZMod 2)) (fun i j => casimirMatrix B b' i j)
        (fun i j k => -B (g.bracket (b' i) (b' j)) (b' k)) D a' *
        ∏ l : Fin m, b.repr (b' (a' l)) (a l)) •
        (List.ofFn fun i => f (b (a i))).prod := by
    intro a'
    rw [prod_ofFn_map_basis_eq_sum b b' f a', Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul]
  rw [Finset.sum_congr rfl fun a' _ => h1 a', Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← sum_superStateSum_mul_prod (fun _ => (0 : ZMod 2)) (fun _ => (0 : ZMod 2))
    (fun i j => casimirMatrix B b i j) (fun i j => casimirMatrix B b' i j)
    (fun i' i => b.repr (b' i') i) _ _
    (fun _ _ _ => rfl) (casimirMatrix_eq_sum B b b')
    (fun i' j' k' => neg_form_bracket_eq_sum g B b (b' i') (b' j') (b' k')) D a,
    Finset.sum_smul]

/-- A homomorphism of algebras sends the sum without signs for a linear map `f` to the sum
without signs for the composition with `f`. -/
theorem algHom_plainValue {A' : Type*} [Semiring A'] [Algebra K A'] (Φ : A →ₐ[K] A')
    (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L) (b : Module.Basis ι K L)
    (f : L →ₗ[K] A) {n m : ℕ} (D : Diagram (Fin n) (Fin m)) :
    Φ (g.plainValue B b f D) = g.plainValue B b (Φ.toLinearMap ∘ₗ f) D := by
  unfold plainValue
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_list_prod, List.map_ofFn]
  rfl

omit [DecidableEq ι] in
/-- Two triple sums over the same index type may change their order. -/
private theorem sum_triple_comm {M : Type*} [AddCommMonoid M] (T : ι → ι → ι → ι → ι → ι → M) :
    ∑ x, ∑ y, ∑ z, ∑ i, ∑ j, ∑ k, T x y z i j k = ∑ i, ∑ j, ∑ k, ∑ x, ∑ y, ∑ z, T x y z i j k := by
  have h := Finset.sum_comm (s := (Finset.univ : Finset (ι × ι × ι)))
    (t := (Finset.univ : Finset (ι × ι × ι)))
    (f := fun p q => T p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2)
  simpa only [Fintype.sum_prod_type] using h

omit [DecidableEq ι] in
/-- The product of three linear combinations of the images of the basis vectors, expanded. -/
private theorem sum_smul_mul_three (f : L →ₗ[K] A) (b : Module.Basis ι K L) (p q r : ι → K) :
    (∑ x, p x • f (b x)) * ((∑ y, q y • f (b y)) * ∑ z, r z • f (b z)) =
      ∑ x, ∑ y, ∑ z, (p x * q y * r z) • (f (b x) * (f (b y) * f (b z))) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul,
    smul_smul, mul_right_comm]

/-- The sum without signs on the tripod: the sum over the triples of indices of the structure
constant `-B ([b i, b j], b k)` times the product of the images of the three vectors
`∑ x, Ω i x • b x`, where `Ω` are the Casimir coefficients of the form in the basis `b`. -/
theorem plainValue_tripod (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (b : Module.Basis ι K L) (f : L →ₗ[K] A) :
    g.plainValue B b f tripod =
      ∑ i, ∑ j, ∑ k, (-B (g.bracket (b i) (b j)) (b k)) •
        ((∑ x, casimirMatrix B b i x • f (b x)) *
          ((∑ y, casimirMatrix B b j y • f (b y)) * ∑ z, casimirMatrix B b k z • f (b z))) := by
  unfold plainValue
  have h1 : ∀ a : Fin 3 → ι, superStateSum (fun _ => (0 : ZMod 2))
      (fun i j => casimirMatrix B b i j) (fun i j k => -B (g.bracket (b i) (b j)) (b k)) tripod a =
      ∑ i, ∑ j, ∑ k, casimirMatrix B b i (a 0) * casimirMatrix B b j (a 1) *
        casimirMatrix B b k (a 2) * -B (g.bracket (b i) (b j)) (b k) := by
    intro a
    rw [superStateSum_tripod (R := K) (fun _ : ι => (0 : ZMod 2)) _ _ (fun _ _ h => absurd rfl h) a]
    simp only [ksgn_zero_right, one_mul]
  simp only [h1, prod_ofFn_three]
  rw [sum_fin_three_arrow_add fun x y z =>
    (∑ i, ∑ j, ∑ k, casimirMatrix B b i x * casimirMatrix B b j y * casimirMatrix B b k z *
      -B (g.bracket (b i) (b j)) (b k)) • (f (b x) * (f (b y) * f (b z)))]
  simp only [Finset.sum_smul]
  rw [sum_triple_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [sum_smul_mul_three, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [smul_smul, mul_comm]

/-- The sum without signs on the tripod of a closed diagram, for any numbering of its vertex and
the numbering of its legs along the Wilson loop. -/
theorem plainValue_tripod_map (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (b : Module.Basis ι K L) (f : L →ₗ[K] A) {n : ℕ} (e : SmallDiagram.tripod.V ≃ Fin n) :
    g.plainValue B b f (SmallDiagram.tripod.graph.map
        (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3))) SmallDiagram.tripod.legIndex)) =
      ∑ i, ∑ j, ∑ k, (-B (g.bracket (b i) (b j)) (b k)) •
        ((∑ x, casimirMatrix B b i x • f (b x)) *
          ((∑ y, casimirMatrix B b j y • f (b y)) * ∑ z, casimirMatrix B b k z • f (b z))) := by
  obtain rfl : n = 1 := by
    have h := Fintype.card_congr e
    rw [Fintype.card_fin] at h
    exact h.symm
  rw [Witness.tripod_map_refl e]
  exact plainValue_tripod g B b f

end LieSuperalgebraB
