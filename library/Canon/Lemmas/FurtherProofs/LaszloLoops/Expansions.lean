/-
Expansions of matrices of functions, and those of words of monomial loops.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Expansion
import Canon.Lemmas.FurtherProofs.LaszloLoops.Words

/-!
# Expansions of matrices of functions

The expansions of the entries of matrices of functions are compatible with products, determinants
and adjugates.  The matrix of a word of monomial loops is the expansion of its loop.

## Main definitions

* `LaszloLoops.IsMatrixExpansion`: a matrix of series expands a matrix of functions.

## Main results

* `LaszloLoops.isMatrixExpansion_loopMatrix`: words of monomial loops.
-/

noncomputable section

open Filter Topology
open QuantumRep.SUn

namespace LaszloLoops

variable {N : ℕ}

/-- The entries of `M` are the expansions at `0` of those of `F`. -/
def IsMatrixExpansion (M : Matrix (Fin N) (Fin N) (LaurentSeries ℂ))
    (F : ℂ → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ i j, (M i j).IsExpansionAtZero fun s => F s i j

/-- The series paired with the functions that they expand. -/
def expansionPairs : Subring (LaurentSeries ℂ × (ℂ → ℂ)) where
  carrier := {q | q.1.IsExpansionAtZero q.2}
  mul_mem' := fun h h' => h.mul_series h'
  one_mem' := (LaurentSeries.isExpansionAtZero_monomial 0 1).of_eventuallyEq
    (.of_forall fun s => by simp)
  add_mem' := fun h h' => h.add_series h'
  zero_mem' := show LaurentSeries.IsExpansionAtZero 0 0 from .of_forall fun s => by simp
  neg_mem' := fun {q} h => by
    have h' := h.smul_series (-1)
    rwa [neg_one_smul ℂ q.1, neg_one_smul ℂ q.2] at h'

namespace IsMatrixExpansion

variable {M M' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
  {F F' : ℂ → Matrix (Fin N) (Fin N) ℂ}

/-- The pairs of the entries. -/
def pairs (h : IsMatrixExpansion M F) : Matrix (Fin N) (Fin N) expansionPairs :=
  fun i j => ⟨(M i j, fun s => F s i j), h i j⟩

/-- Determinants expand determinants. -/
theorem det (h : IsMatrixExpansion M F) : M.det.IsExpansionAtZero fun s => (F s).det := by
  have h1 : _ = M.det := RingHom.map_det ((RingHom.fst _ _).comp expansionPairs.subtype) h.pairs
  have h2 : ∀ s, _ = (F s).det := fun s => RingHom.map_det ((Pi.evalRingHom _ s).comp
    ((RingHom.snd _ _).comp expansionPairs.subtype)) h.pairs
  have h3 := h.pairs.det.2
  rw [← h1, ← funext h2]
  exact h3

/-- Adjugates expand adjugates. -/
theorem adjugate (h : IsMatrixExpansion M F) :
    IsMatrixExpansion M.adjugate fun s => (F s).adjugate := by
  have h1 : _ = M.adjugate :=
    RingHom.map_adjugate ((RingHom.fst _ _).comp expansionPairs.subtype) h.pairs
  have h2 : ∀ s, _ = (F s).adjugate := fun s => RingHom.map_adjugate ((Pi.evalRingHom _ s).comp
    ((RingHom.snd _ _).comp expansionPairs.subtype)) h.pairs
  have h3 := fun i j => (h.pairs.adjugate i j).2
  intro i j
  rw [← h1]
  simp only [← h2]
  exact h3 i j

/-- Products expand products. -/
theorem mul (h : IsMatrixExpansion M F) (h' : IsMatrixExpansion M' F') :
    IsMatrixExpansion (M * M') fun s => F s * F' s := by
  have h1 : _ = M * M' :=
    RingHom.map_mul ((RingHom.fst _ _).comp expansionPairs.subtype).mapMatrix h.pairs h'.pairs
  have h2 : ∀ s, _ = F s * F' s := fun s => RingHom.map_mul ((Pi.evalRingHom _ s).comp
    ((RingHom.snd _ _).comp expansionPairs.subtype)).mapMatrix h.pairs h'.pairs
  intro i j
  rw [← h1]
  simp only [← h2]
  exact ((h.pairs * h'.pairs) i j).2

end IsMatrixExpansion

/-- **The matrix of a word of monomial loops is the expansion of its loop.** -/
theorem isMatrixExpansion_loopMatrix (w : List (RootFactor N)) :
    IsMatrixExpansion (seriesMatrix (w.map monomialFactor)).1 (loopMatrix w) := by
  have hone : (1 : LaurentSeries ℂ).IsExpansionAtZero fun _ => 1 := expansionPairs.one_mem
  have hzero : (0 : LaurentSeries ℂ).IsExpansionAtZero fun _ => 0 := expansionPairs.zero_mem
  have h1 : ∀ i j : Fin N, ((1 : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) i j).IsExpansionAtZero
      fun _ => (1 : Matrix (Fin N) (Fin N) ℂ) i j := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · simpa only [Matrix.one_apply_eq] using hone
    · simpa only [Matrix.one_apply_ne hij] using hzero
  induction w with
  | nil => exact h1
  | cons f w ih =>
    refine IsMatrixExpansion.mul (M := Matrix.transvection f.1.1.1 f.1.1.2 (monomialFactor f).2)
      (F := fun s => 1 + Matrix.single f.1.1.1 f.1.1.2 (f.2.2 * s ^ f.2.1)) (fun i j => ?_) ih
    refine (h1 i j).add_series ?_
    simp only [Matrix.single_apply]
    split_ifs
    · exact LaurentSeries.isExpansionAtZero_monomial _ _
    · exact hzero

end LaszloLoops
