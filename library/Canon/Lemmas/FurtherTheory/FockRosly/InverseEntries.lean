/-
The matrix of the entries of a holonomy is invertible.
-/
import Canon.Lemmas.FockRosly.GraphMod
import Canon.Lemmas.Hadic.InvSqrt

/-!
# The inverse of a holonomy

The evaluation of forms on a representation `W` is a morphism `W* ⊗ W ⟶ 1`. So the entries of an
edge in `W*` give a left inverse of the matrix of its entries in `W`, up to crossings, which are
trivial modulo `X`. The graph algebra is commutative modulo `X`, and a matrix over its completion is
invertible if it is modulo `X`.

## Main results

* `FurtherTheory.FockRosly.evaluation W`: the evaluation.
* `FurtherTheory.FockRosly.isUnit_entryArray`: the matrix of the entries is invertible.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct Combinatorics QuantumGroup
  QuantumGroup.HadicWeightRep FockRoslyModel

open Combinatorics.CiliatedGraph (RelationAlgebra)

noncomputable section

namespace FurtherTheory.FockRosly

theorem sum_dualDistrib_eval {R M n : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype n]
    (b : Module.Basis n R M) : ∑ k, TensorProduct.dualDistrib R (Module.Dual R M) M
      (Module.Dual.eval R M (b k) ⊗ₜ b.coord k) = contractLeft R M :=
  TensorProduct.ext' fun φ v => by
    rw [LinearMap.sum_apply, contractLeft_apply]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans ((map_sum φ _ _).symm.trans
      (congrArg φ (b.sum_repr v)))
    exact (mul_comm _ _).trans (map_smul φ _ _).symm

section Evaluation

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The evaluation of forms on a representation, a morphism to the trivial representation. -/
def evaluation (W : HadicWeightRep Λ B α) : dual W ⊗ W ⟶ 𝟙_ (HadicWeightRep Λ B α) where
  hom := contractLeft ℂ⟦X⟧ W.M
  comm_H x := TensorProduct.ext' fun (φ : Module.Dual ℂ⟦X⟧ W.M) v => by
    change -φ (W.H x v) + φ (W.H x v) = 0
    exact neg_add_cancel _
  comm_E i := TensorProduct.ext' fun (φ : Module.Dual ℂ⟦X⟧ W.M) v => by
    change -φ (W.E i (W.K (-α i) (W.K (α i) v))) + φ (W.E i v) = 0
    rw [← Module.End.mul_apply (W.K (-α i)), ← K_add, neg_add_cancel, K_zero,
      Module.End.one_apply, neg_add_cancel]
  comm_F i := TensorProduct.ext' fun (φ : Module.Dual ℂ⟦X⟧ W.M) v => by
    change -φ (W.K (α i) (W.F i v)) + φ (W.K (- -α i) (W.F i v)) = 0
    rw [neg_neg, neg_add_cancel]

end Evaluation

variable {V H : Type} [Finite V] [Finite H] {Γ : CiliatedGraph V H}
  {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)] {S : Set H}
  {n : Type*} [Fintype n]

/-- The matrix of the entries of `e` in `W`, in a basis of `W`. -/
def entryArray (e : S) (W : HadicWeightRep Λ B α) (b : Module.Basis n ℂ⟦X⟧ W.M) :
    Matrix n n (RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) :=
  Matrix.of fun i j => gaEntry Γ S e W (b.coord i ⊗ₜ b j)

/-- The transposed matrix of the entries of `e` in the dual of `W`. -/
def dualArray (e : S) (W : HadicWeightRep Λ B α) (b : Module.Basis n ℂ⟦X⟧ W.M) :
    Matrix n n (RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) :=
  Matrix.of fun i j => gaEntry Γ S e (dual W) (Module.Dual.eval ℂ⟦X⟧ W.M (b j) ⊗ₜ b.coord i)

variable [DecidableEq n]

/-- Modulo `X` the entries in the dual of a representation give a left inverse. -/
theorem mapMatrix_dualArray_mul (hflat : FlatCrossings Λ B α) (e : S) (W : HadicWeightRep Λ B α)
    (b : Module.Basis n ℂ⟦X⟧ W.M) :
    modMap.mapMatrix (dualArray (Γ := Γ) e W b * entryArray e W b) = 1 := by
  let ω (k : n) : (dual (dual W ⊗ W)).M := TensorProduct.dualDistrib ℂ⟦X⟧ (dual W).M W.M
    (Module.Dual.eval ℂ⟦X⟧ W.M (b k) ⊗ₜ b.coord k)
  let ω₀ : (dual (dual W ⊗ W)).M :=
    LinearMap.dualMap (evaluation W).hom (LinearMap.id : ℂ⟦X⟧ →ₗ[ℂ⟦X⟧] ℂ⟦X⟧)
  have hω : ∑ k, ω k = ω₀ := sum_dualDistrib_eval b
  refine Matrix.ext fun i j => ?_
  let L : (dual (dual W ⊗ W)).M →ₗ[ℂ⟦X⟧] RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S :=
    gaEntry Γ S e (dual W ⊗ W) ∘ₗ (TensorProduct.mk ℂ⟦X⟧ (dual (dual W ⊗ W)).M
      (dual W ⊗ W).M).flip (b.coord i ⊗ₜ[ℂ⟦X⟧] b j)
  have h (k : n) : modMap (dualArray (Γ := Γ) e W b i k * entryArray e W b k j) =
      modMap (L (ω k)) :=
    (map_mul _ _ _).trans (modMap_mul_self hflat e (dual W) W _ _ _ _)
  have h₁ : L (∑ k, ω k) = algebraMap ℂ⟦X⟧ _ (b.coord i (b j)) := by
    rw [hω]
    exact (gaEntry_natural Γ S e (evaluation W) LinearMap.id (b.coord i ⊗ₜ[ℂ⟦X⟧] b j)).trans
      (gaEntry_trivial Γ S e _ _)
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, map_sum,
    Finset.sum_congr rfl fun k _ => h k, ← map_sum, ← map_sum, h₁, Module.Basis.coord_apply,
    Module.Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]
  simp only [eq_comm (a := j)]
  split_ifs
  · rw [map_one, map_one]
  · rw [map_zero, map_zero]

/-- The map on matrices to the completion. -/
abbrev arrayCompletion (Γ : CiliatedGraph V H) (S : Set H) (n : Type*) [Fintype n]
    [DecidableEq n] : Matrix n n (RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) →+*
      Matrix n n (Hadic.completion ℂ (RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S)) :=
  (Hadic.toCompletion ℂ (RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S)).toRingHom.mapMatrix

/-- A matrix that is one modulo `X` is invertible over the completion. -/
theorem isUnit_arrayCompletion {M : Matrix n n (RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S)}
    (h : modMap.mapMatrix M = 1) : IsUnit (arrayCompletion Γ S n M) := by
  have h₁ (i j : n) : ∃ t, (X : ℂ⟦X⟧) • t = (M - 1) i j := by
    refine modMap_eq_zero.1 ?_
    have h₂ : modMap.mapMatrix (M - 1) = 0 := by rw [map_sub, h, map_one, sub_self]
    exact congrFun (congrFun h₂ i) j
  choose t ht using h₁
  let A := Hadic.completion ℂ (RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S)
  have : IsAdicComplete (Ideal.span {(X : ℂ⟦X⟧)}) (Matrix n n A) :=
    haveI : IsAdicComplete (Ideal.span {(X : ℂ⟦X⟧)}) (n → A) :=
      Hadic.isAdicComplete_pi (X : ℂ⟦X⟧) (M := A) n
    Hadic.isAdicComplete_pi (X : ℂ⟦X⟧) (M := n → A) n
  have h₂ : M = 1 + (X : ℂ⟦X⟧) • Matrix.of t :=
    (add_sub_cancel 1 M).symm.trans (congrArg (1 + ·) (Matrix.ext fun i j => (ht i j).symm))
  have h₃ : arrayCompletion Γ S n M =
      1 + (X : ℂ⟦X⟧) • Matrix.of fun i j => Hadic.toCompletion ℂ _ (t i j) := by
    refine (congrArg _ h₂).trans ((map_add _ _ _).trans ?_)
    rw [map_one]
    exact congrArg (1 + ·) (Matrix.ext fun i j =>
      map_smul (Hadic.toCompletion ℂ (RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S)) _ (t i j))
  rw [h₃]
  exact Hadic.isUnit_one_add_X_smul _

/-- The matrix of the entries of an edge is invertible over the completed graph algebra. -/
theorem isUnit_entryArray (hflat : FlatCrossings Λ B α) (e : S) (W : HadicWeightRep Λ B α)
    (b : Module.Basis n ℂ⟦X⟧ W.M) : IsUnit (arrayCompletion Γ S n (entryArray e W b)) := by
  have h₁ := mapMatrix_dualArray_mul (Γ := Γ) (S := S) hflat e W b
  have h₂ : modMap.mapMatrix (entryArray (Γ := Γ) e W b * dualArray e W b) = 1 := by
    let _ : CommRing (gaMod (Λ := Λ) (B := B) (α := α) Γ S) :=
      { (inferInstance : Ring (gaMod (Λ := Λ) (B := B) (α := α) Γ S)) with
        mul_comm := fun x y => by
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
          exact modMap_comm hflat x y }
    have h : modMap.mapMatrix (dualArray (Γ := Γ) e W b) * modMap.mapMatrix (entryArray e W b) =
        1 := (map_mul modMap.mapMatrix _ _).symm.trans h₁
    exact (map_mul modMap.mapMatrix _ _).trans (mul_eq_one_comm.1 h)
  obtain ⟨u, hu⟩ := isUnit_arrayCompletion h₁
  obtain ⟨v, hv⟩ := isUnit_arrayCompletion h₂
  rw [map_mul] at hu hv
  exact isUnit_iff_exists_and_exists.2
    ⟨⟨_, (mul_assoc _ _ _).symm.trans ((congrArg (· * _) hv.symm).trans v.mul_inv)⟩,
      ⟨_, (mul_assoc _ _ _).trans ((congrArg (_ * ·) hu.symm).trans u.inv_mul)⟩⟩

end FurtherTheory.FockRosly
