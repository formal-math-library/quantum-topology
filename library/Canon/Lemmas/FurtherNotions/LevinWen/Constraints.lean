import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.LocalCommute
import Canon.Lemmas.Supplements.Quantum.PositiveGroundSpace

/-!
# The constraints of the Levin–Wen model

The Hamiltonian of the Levin–Wen model is a sum of terms `1 - P`, where `P` runs through the
constraints: the spin of a vertex has the labels of the links there, and the operator of a
plaquette. These are commuting orthogonal projections.

## Main definitions

* `FurtherNotions.LevinWen.constraint`: the matrices of the constraints.

## Main results

* `Supplements.LevinWen.hamiltonianMatrix_eq`: the Hamiltonian.
* `FurtherNotions.LevinWen.isStarProjection_constraint`, `FurtherNotions.LevinWen.commute_constraint`:
  the constraints are commuting orthogonal projections.
* `Supplements.LevinWen.hamiltonianMatrix_mulVec_eq_zero_iff`: the states of energy zero.
-/

universe v u

namespace FurtherNotions.LevinWen

open CategoryTheory MonoidalCategory TensorCat DaggerCategory StringNet FurtherTheory.StringNet
  Supplements.LevinWen
open scoped Classical Matrix ComplexOrder

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitarySphericalFusion C]
  {D V E F : Type} [Fintype D] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

/-- The constraints of the Levin–Wen model: the spin of a vertex has the labels there, and the
operator of a plaquette. -/
noncomputable def constraint : V ⊕ F → Matrix (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s)
    (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) ℂ
  | Sum.inl v => Matrix.diagonal fun c => if IsStable c v then 1 else 0
  | Sum.inr p => Matrix.of fun c' c => plaquetteEntry B p c c'

/-- The matrix elements of the constraint of a vertex. -/
theorem constraint_vertex_apply (v : V) (c c' : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s)
    [Decidable (c' = c ∧ IsStable c v)] :
    constraint B (Sum.inl v : V ⊕ F) c' c = if c' = c ∧ IsStable c v then 1 else 0 := by
  refine (Matrix.diagonal_apply _ _ _).trans ?_
  by_cases h : c' = c
  · simp [h]
  · simp [h]

/-- The Hamiltonian is the sum of the projections onto the states that violate a constraint. -/
theorem _root_.Supplements.LevinWen.hamiltonianMatrix_eq [Fintype F] :
    hamiltonianMatrix Γ o first B = ∑ i, (1 - constraint B i) :=
  (Fintype.sum_sum_type fun i : V ⊕ F => 1 - constraint B i).symm

/-- The operator of the Hamiltonian matrix. -/
theorem _root_.Supplements.LevinWen.latticeHamiltonian_apply [Fintype F]
    (ψ : EuclideanSpace ℂ (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s)) :
    (latticeHamiltonian Γ o first B false ψ).ofLp = hamiltonianMatrix Γ o first B *ᵥ ψ :=
  rfl

/-- The matrix elements of the Hamiltonian. -/
theorem latticeHamiltonian_single_apply [Fintype F]
    [dec : DecidableEq (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s)]
    (c c' : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) :
    (latticeHamiltonian Γ o first B false (EuclideanSpace.single c 1)) c' =
      ∑ v, ((if c' = c then 1 else 0) - if c' = c ∧ IsStable c v then 1 else 0) +
        ∑ p, ((if c' = c then 1 else 0) - plaquetteEntry B p c c') := by
  have hp (p : F) : constraint B (Sum.inr p) c' c = plaquetteEntry B p c c' := rfl
  rw [latticeHamiltonian_apply, PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col_apply,
    hamiltonianMatrix_eq, Matrix.sum_apply, Fintype.sum_sum_type]
  simp only [Matrix.sub_apply, Matrix.one_apply, constraint_vertex_apply, hp]
  congr!

/-- **The constraints are orthogonal projections.** -/
theorem isStarProjection_constraint [Fintype F] (i : V ⊕ F) :
    IsStarProjection (constraint (o := o) (first := first) B i) := by
  rcases i with v | p
  · exact ⟨by simp [constraint, IsIdempotentElem, Matrix.diagonal_mul_diagonal],
      (Matrix.diagonal_conjTranspose _).trans (congrArg _ (funext fun c => by
        simp only [Pi.star_apply]
        split_ifs <;> simp))⟩
  · refine ⟨Matrix.ext fun c'' c => ?_, Matrix.ext fun c' c => conj_plaquetteEntry B p _ _⟩
    rw [Matrix.mul_apply]
    exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans
      (sum_plaquetteEntry_mul_self B p c c'')

/-- **The constraints commute.** -/
theorem commute_constraint [Fintype F] (i j : V ⊕ F) :
    Commute (constraint (o := o) (first := first) B i) (constraint B j) := by
  have hv (v : V) (p : F) : Commute (constraint (o := o) (first := first) B (Sum.inl v))
      (constraint B (Sum.inr p)) := Matrix.ext fun c' c => by
    refine (Matrix.diagonal_mul _ _ _ _).trans (Eq.trans ?_ (Matrix.mul_diagonal _ _ _ _).symm)
    rw [mul_comm]
    by_cases h : plaquetteEntry B p c c' = 0
    · exact (mul_eq_zero_of_left h _).trans (mul_eq_zero_of_left h _).symm
    · exact congrArg _ (if_congr (isStable_iff_of_locallyRelated (locallyRelated_of_ne_zero B h) v)
        rfl rfl)
  rcases i with v | p <;> rcases j with w | q
  · exact Matrix.commute_diagonal _ _
  · exact hv v q
  · exact (hv w p).symm
  · refine Matrix.ext fun c'' c => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans
      ((sum_plaquetteEntry_mul_comm B q p c c'').trans
        (Finset.sum_congr rfl fun _ _ => mul_comm _ _))

/-- The projection onto the states that violate a constraint is positive. -/
theorem _root_.Supplements.LevinWen.posSemidef_one_sub_constraint [Fintype F] (i : V ⊕ F) :
    (1 - constraint (o := o) (first := first) B i).PosSemidef := by
  have h := (isStarProjection_constraint (o := o) (first := first) B i).one_sub
  rw [← h.isIdempotentElem.eq]
  nth_rw 1 [← h.isSelfAdjoint.star_eq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The Hamiltonian is positive. -/
theorem _root_.Supplements.LevinWen.posSemidef_hamiltonianMatrix [Fintype F] :
    (hamiltonianMatrix Γ o first B).PosSemidef := by
  rw [hamiltonianMatrix_eq]
  exact Matrix.posSemidef_sum _ fun i _ => posSemidef_one_sub_constraint B i

/-- The states of energy zero are those that satisfy all constraints. -/
theorem _root_.Supplements.LevinWen.hamiltonianMatrix_mulVec_eq_zero_iff [Fintype F]
    (ψ : (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) → ℂ) :
    hamiltonianMatrix Γ o first B *ᵥ ψ = 0 ↔ ∀ i, constraint B i *ᵥ ψ = ψ := by
  rw [hamiltonianMatrix_eq,
    Supplements.Quantum.sum_mulVec_eq_zero_iff fun i => posSemidef_one_sub_constraint B i]
  refine forall_congr' fun i => ?_
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

end FurtherNotions.LevinWen
