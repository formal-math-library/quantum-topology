/-
The weight system of a sum of representations with one summand chosen for every circle.
-/
import Canon.Lemmas.ChordDiagram.LieStateSum
import Canon.Lemmas.Jacobi.TensorColours.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Idempotents

/-!
# A sum of representations and the projections onto its summands

Representations of a Lie algebra by matrices give one on the sum of their spaces, with which the
projections onto the summands commute.  The weight system of the structure tensor with one
representation chosen for every circle is the state sum in the sum of the representations, the
projection onto the chosen summand put into the trace along every circle.

## Main definitions and results

* `Jacobi.blockRep ρ`, `Jacobi.blockProjection`
* `Jacobi.completeOrthogonalIdempotents_blockProjection`, `Jacobi.commute_blockProjection`
* `Jacobi.isTensorFamily_of_lie`: representations give families.
* `Jacobi.tensorChordWeight_eq_sum_blockRep`
-/

noncomputable section

namespace Jacobi

open Finset ChordDiagram

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [CommRing K] {g : Type*} [LieRing g] [LieAlgebra K g]
  {J : Type*} [Fintype J] [DecidableEq J] {N : J → Type*} [∀ j, Fintype (N j)]
  [∀ j, DecidableEq (N j)] (ρ : ∀ j, g →ₗ⁅K⁆ Matrix (N j) (N j) K)

/-- The endomorphism of the sum of the spaces given by one matrix for every summand. -/
def blockEnd : (∀ j, Matrix (N j) (N j) K) →+* Module.End K ((Σ j, N j) → K) :=
  (Matrix.toLinAlgEquiv' (R := K) (n := Σ j, N j)).toRingEquiv.toRingHom.comp
    (Matrix.blockDiagonal'RingHom N K)

/-- The sum of representations by matrices. -/
def blockRep : g →ₗ⁅K⁆ Module.End K ((Σ j, N j) → K) where
  toFun x := blockEnd fun j => ρ j x
  map_add' x y := by
    rw [← map_add]
    exact congrArg _ (funext fun j => map_add (ρ j) x y)
  map_smul' c x := by
    change Matrix.toLinAlgEquiv' (Matrix.blockDiagonal' fun j => ρ j (c • x)) = _
    simp only [map_smul, RingHom.id_apply]
    exact (congrArg _ (Matrix.blockDiagonal'_smul c fun j => ρ j x)).trans (map_smul _ _ _)
  map_lie' {x y} := by
    simp only [LieRing.of_associative_ring_bracket, ← map_mul, ← map_sub]
    exact congrArg _ (funext fun j => (LieHom.map_lie (ρ j) x y).trans
      (LieRing.of_associative_ring_bracket _ _))

/-- The projection onto one summand. -/
def blockProjection (j : J) : Module.End K ((Σ j, N j) → K) :=
  blockEnd (Pi.single j 1)

/-- The projections are complete orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_blockProjection :
    CompleteOrthogonalIdempotents (blockProjection (K := K) (N := N)) :=
  (CompleteOrthogonalIdempotents.single fun j => Matrix (N j) (N j) K).map
    (blockEnd (K := K) (N := N))

/-- The projections commute with the sum of the representations. -/
theorem commute_blockProjection (j : J) (x : g) :
    Commute (blockRep ρ x) (blockProjection j) :=
  Commute.map (f := blockEnd) (by
    funext i
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h])

/-- The trace of a projection times a block endomorphism is the trace of the block. -/
theorem trace_blockProjection_mul (j : J) (A : ∀ j, Matrix (N j) (N j) K) :
    LinearMap.trace K _ (blockProjection j * blockEnd A) = Matrix.trace (A j) := by
  rw [blockProjection, ← map_mul]
  change LinearMap.trace K _ (Matrix.toLin' (Matrix.blockDiagonal' (Pi.single j 1 * A))) = _
  rw [Matrix.trace_toLin'_eq, Matrix.trace_blockDiagonal', Fintype.sum_eq_single j fun i hi => by
    simp [hi]]
  simp

variable {ι : Type*} [Fintype ι] {f : ι → ι → ι → K} (v : ι → g)

omit [Fintype J] [DecidableEq J] in
/-- Representations of a Lie algebra give a family for a tensor that gives the brackets of some
of its elements. -/
theorem isTensorFamily_of_lie {S : Type} [Fintype S] (κ : S → J)
    (hv : ∀ a b, ∑ e, f e b a • v e = ⁅v a, v b⁆) :
    IsTensorFamily f fun s i => ρ (κ s) (v i) := by
  intro s a b
  simp only [← map_smul, ← map_sum, hv, LieHom.map_lie]
  rfl

variable [DecidableEq ι] (hf : IsStructureTensor f) {m : ℕ} (κ : Fin m → J)

/-- **The weight with one representation for every circle** is the state sum in the sum of the
representations with the projections onto the chosen summands. -/
theorem tensorChordWeight_eq_sum_blockRep
    (hX : IsTensorFamily f fun (c : Fin m) i => ρ (κ c) (v i))
    (u : Fin m → List ℕ) (hu : IsCode u) :
    tensorChordWeight hf hX (ChordDiagram.Space.of K (OnCircles.mk u hu)) =
      ∑ σ : ↥(flat u).toFinset → ι, ∏ c, LinearMap.trace K _
        (blockProjection (κ c) * (stateOps v (blockRep ρ) u σ c).prod) := by
  rw [tensorChordWeight_of hf hX hu rfl]
  refine sum_congr rfl fun σ _ => prod_congr rfl fun c _ => ?_
  have h : (stateOps v (blockRep ρ) u σ c).prod = blockEnd
      ((u c).map fun a j => if h : a ∈ (flat u).toFinset then ρ j (v (σ ⟨a, h⟩)) else 1).prod := by
    rw [map_list_prod, List.map_map, stateOps]
    refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
    simp only [Function.comp_apply]
    split_ifs
    · rfl
    · exact (map_one blockEnd).symm
  rw [h, trace_blockProjection_mul, Pi.list_prod_apply, List.map_map, stateFamily]
  refine congrArg _ (congrArg List.prod (List.map_congr_left fun a _ => ?_))
  rfl

end Jacobi

end
