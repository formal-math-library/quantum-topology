import Canon.Lemmas.RepresentationTheory.CellAction.Weights
import Canon.RepresentationTheory.Coxeter.Realization

/-!
# Matrices with diagonal two

The matrices with diagonal two that the proofs about cell modules start from are the Cartan matrices
of the realizations of a Coxeter matrix whose entries off the diagonal are all infinite.
-/

open Module

namespace Published2.Links.CellAction

variable {k S : Type*} [CommRing k]

/-- The Coxeter matrix without relations between different simple reflections: all entries off the
diagonal are infinite, that is `0`. -/
def freeMatrix (S : Type*) [DecidableEq S] : CoxeterMatrix S where
  M := 1
  isSymm := Matrix.isSymm_one
  diagonal _ := Matrix.one_apply_eq _
  off_diagonal _ _ h := by rw [Matrix.one_apply_ne h]; exact zero_ne_one

/-- A reflection is its own inverse. -/
private theorem preReflection_mul_self {V : Type*} [AddCommGroup V] [Module k V] {x : V}
    {f : Dual k V} (h : f x = 2) : preReflection x f * preReflection x f = 1 :=
  LinearMap.ext fun v => involutive_preReflection h v

variable [Finite S] [DecidableEq S]

/-- The realization with a given Cartan matrix with diagonal two whose coroots are a basis. -/
noncomputable def realization (Ω : CellAction.Weights k S) :
    (freeMatrix S).Realization k (S →₀ k) where
  coroot s := Finsupp.single s 1
  root t := Finsupp.linearCombination k fun s => Ω.entry s t
  root_coroot s := by simp [Ω.entry_self]
  isLiftable s t := by
    by_cases h : s = t
    · subst h
      have h1 : freeMatrix S s s = 1 := Matrix.one_apply_eq _
      rw [h1, pow_one]
      exact preReflection_mul_self (by simp [Ω.entry_self])
    · have h0 : freeMatrix S s t = 0 := Matrix.one_apply_ne h
      rw [h0, pow_zero]
  twoColorQuantum_eq_zero s t h h0 := absurd (Matrix.one_apply_ne h) h0

/-- The Cartan matrix of this realization is the given matrix. -/
theorem cartanMatrix_realization (Ω : CellAction.Weights k S) :
    (realization Ω).cartanMatrix = Matrix.of Ω.entry := by
  ext s t
  simp [CoxeterMatrix.Realization.cartanMatrix, realization]

/-- **Matrices with diagonal two are Cartan matrices.** The matrices that the proofs start from are
exactly the Cartan matrices of the Coxeter matrix without relations between different simple
reflections. -/
theorem isCartanMatrix_iff (A : Matrix S S k) :
    (freeMatrix S).IsCartanMatrix A ↔ ∃ Ω : CellAction.Weights k S, Matrix.of Ω.entry = A := by
  constructor
  · rintro ⟨P, -, rfl⟩
    exact ⟨⟨fun s t => P.root t (P.coroot s), P.root_coroot⟩, rfl⟩
  · rintro ⟨Ω, rfl⟩
    exact ⟨realization Ω, fun _ => rfl, cartanMatrix_realization Ω⟩

end Published2.Links.CellAction
