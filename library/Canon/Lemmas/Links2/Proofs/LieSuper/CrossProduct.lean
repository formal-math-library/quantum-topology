/-
The weight of the cross product on open diagrams as a coefficient of the official tensor.
-/
import Canon.Lemmas.Links2.Proofs.JacobiDiagrams.CrossProductWeight
import Canon.Lemmas.Links2.Proofs.LieSuper.JacobiTensor
import Canon.Other.Proofs.Lemmas.FiniteType.CrossProduct.Weight
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The weight of the cross product on diagrams with legs

The proofs tell open diagrams apart by a number: the edges are labelled by three basis vectors, the
legs all by the first one, and the structure constants of the cross product are put at the vertices.
Up to a sign for every leg this is a coefficient of the official tensor of the diagram for the
three-dimensional Lie algebra with the cross product and the dot product: the coefficient at the
tensor power of the first basis vector.

## Main statements

* `Published2.Links.JacobiTensor.crossProductWeight_eq_tensorCoeff`: the weight of a diagram.
* `Published2.Links.JacobiTensor.crossProductFunctional_mk_eq_diagramTensor`: the linear form on the
  classes of diagrams.
* `Published2.Links.JacobiTensor.crossProductFunctional_mk_eq_rotation`: the rotation algebra.
-/

noncomputable section

open Canon.FiniteType (JacobiModule Skeleton crossProductFunctional)
open Jacobi (Diagram Space epsilon epsilonInt)

namespace Published2.Links.JacobiTensor

variable {X : Skeleton} {C : Type*} (D : Canon.FiniteType.JacobiDiagram X C) {m : ℕ}
  (o : Fin m ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs)

/-- The weight of a diagram is the state sum of the diagram with numbered legs for the alternating
tensor, where all legs have the first colour. -/
theorem crossProductWeight_eq_stateSum :
    D.crossProductWeight = (numbered D o).stateSum epsilonInt fun _ => 0 := by
  let e : Jacobi.HalfEdge (Fin D.numVertices) (Fin m) ≃ D.Ends := (Equiv.refl _).sumCongr o
  refine (Fintype.sum_equiv (e.arrowCongr (Equiv.refl (Fin 3))) _ _ fun σ => ?_).symm
  have h : ∀ x, e.arrowCongr (Equiv.refl (Fin 3)) σ (e x) = σ x :=
    fun x => congrArg σ (e.symm_apply_apply x)
  generalize e.arrowCongr (Equiv.refl (Fin 3)) σ = τ at h
  have hp : ∀ x, D.mate (e x) = e ((numbered D o).pair x) := fun x =>
    (e.apply_symm_apply _).symm
  have h₁ : ((∀ a, τ (D.mate a) = τ a) ∧ ∀ b, τ (.inr b) = 0) ↔
      (numbered D o).IsColoring σ ∧ ∀ l, σ (.inr l) = 0 := by
    refine and_congr ⟨fun hτ x => ?_, fun hσ a => ?_⟩ (o.forall_congr fun l => ?_).symm
    · rw [← h, ← h, ← hp, hτ]
    · obtain ⟨x, rfl⟩ := e.surjective a
      rw [hp, h, h, hσ]
    · rw [← h]
      rfl
  have h₂ : ∏ w, D.vertexSign τ w = Diagram.vertexProd epsilonInt σ :=
    Finset.prod_congr rfl fun v _ => by
      rw [← JacobiDiagrams.cycSign_eq_epsilonInt, ← h, ← h, ← h]
      rfl
  rw [Canon.FiniteType.JacobiDiagram.labelWeight, h₂]
  by_cases hc : (numbered D o).IsColoring σ ∧ ∀ l, σ (.inr l) = 0
  · rw [if_pos hc, if_pos (h₁.2 hc)]
  · rw [if_neg hc, if_neg (mt h₁.1 hc)]

/-- For the negative of a tensor the state sum of a diagram changes by a sign for every leg, as the
number of trivalent vertices and legs together is even. -/
theorem stateSum_neg {R : Type*} [CommRing R] (f : Fin 3 → Fin 3 → Fin 3 → R) {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (D : Diagram V E) (c : E → Fin 3) :
    D.stateSum (fun a b c => -f a b c) c = (-1) ^ Fintype.card E * D.stateSum f c := by
  have hn : (-1 : R) ^ Fintype.card V = (-1) ^ Fintype.card E := by
    have h := Equiv.Perm.two_dvd_card_support (σ := D.pair) (by ext x; simp [pow_two])
    rw [show D.pair.support = Finset.univ by ext x; simp [D.pair_ne], Finset.card_univ,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)
  rw [Diagram.stateSum, Diagram.stateSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_ite, mul_zero]
  refine if_congr Iff.rfl ?_ rfl
  rw [Diagram.vertexProd, Finset.prod_neg, Finset.card_univ, hn]
  rfl

section Coefficient

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]

/-- **The weight of the cross product** of a diagram with `m` legs is, up to the sign `(-1) ^ m`,
the coefficient of the official tensor of the diagram at the tensor power of the first basis vector,
for every Lie algebra with an orthonormal basis in which the bracket is the cross product and for
every numbering of the legs. -/
theorem crossProductWeight_eq_tensorCoeff (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L)
    (b : g.HomogeneousBasis (Fin 3)) (hp : ∀ i, b.degree i = 0)
    (hB : ∀ i j, B (b.basis i) (b.basis j) = if i = j then 1 else 0)
    (hb : ∀ i j l, B (g.bracket (b.basis i) (b.basis j)) (b.basis l) = epsilon R i j l) :
    (D.crossProductWeight : R) = (-1) ^ m * g.tensorCoeff B b (numbered D o) fun _ => 0 := by
  rw [LieSuperalgebraB.tensorCoeff_eq_stateSum g B b hp hB, crossProductWeight_eq_stateSum D o]
  simp only [hb]
  rw [stateSum_neg, Fintype.card_fin, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul]
  exact (Diagram.stateSum_ringHom (Int.castRingHom R) epsilonInt _ _).symm

end Coefficient

variable {D : Canon.FiniteType.JacobiDiagram (Skeleton.circles 0) C} (hD : D.HasNoClosedComponent)
  (o : Fin m ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs) (k : Type*) [CommRing k] {K : Type*}
  [Field K] [Algebra k K] {L : Type*} [AddCommGroup L] [Module K L]

/-- **The linear form of the cross product** on open diagrams modulo AS and IHX takes the class of a
diagram with `m` legs to the coefficient of its official tensor at the tensor power of the first
basis vector, times `(-1) ^ m`. These classes span the space of open diagrams. -/
theorem crossProductFunctional_mk_eq_diagramTensor {g : LieSuperalgebraB K L}
    {B : LinearMap.BilinForm K L} (h : g.IsMetrized B) (b : g.HomogeneousBasis (Fin 3))
    (hp : ∀ i, b.degree i = 0)
    (hB : ∀ i j, B (b.basis i) (b.basis j) = if i = j then 1 else 0)
    (hb : ∀ i j l, B (g.bracket (b.basis i) (b.basis j)) (b.basis l) = epsilon K i j l) :
    algebraMap k K (crossProductFunctional k C (JacobiModule.mk D hD)) =
      (-1) ^ m * g.diagramTensor k B b m (Space.of k D.numVertices (numbered D o)) fun _ => 0 := by
  rw [Canon.FiniteType.crossProductFunctional_mk, map_intCast,
    crossProductWeight_eq_tensorCoeff D o g B b hp hB hb,
    LieSuperalgebraB.diagramTensor_of_isMetrized k h]

open LieSuperalgebraB.Witness in
/-- Over the integers the linear form of the cross product is given by the tensors for the rotation
algebra, `ℚ³` with the cross product and the dot product. -/
theorem crossProductFunctional_mk_eq_rotation :
    (crossProductFunctional ℤ C (JacobiModule.mk D hD) : ℚ) = (-1) ^ m *
      rotation.diagramTensor ℤ dotForm rotationBasis m
        (Space.of ℤ D.numVertices (numbered D o)) fun _ => 0 := by
  refine (crossProductFunctional_mk_eq_diagramTensor hD o ℤ isMetrized_rotation_dotForm
    rotationBasis rotationBasis_degree (fun i j => ?_) (fun i j l => ?_))
  · rw [rotationBasis_basis, dotForm_apply, Pi.basisFun_apply, Pi.basisFun_apply,
      single_dotProduct, one_mul, Pi.single_apply]
  · rw [rotationBasis_basis, dotForm_apply, rotation_bracket]
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [cross_apply, epsilon, epsilonInt]

end Published2.Links.JacobiTensor
