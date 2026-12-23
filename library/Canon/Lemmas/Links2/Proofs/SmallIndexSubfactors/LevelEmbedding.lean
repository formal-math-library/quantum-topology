import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.PermutationAction
import Canon.Lemmas.SmallIndexSubfactors.GroupModel.KernelMatrices

/-!
# Matrices on functions as operators of a finite volume

In a quantum lattice system with `n` levels at each of the sites `0, 1, 2, …`, a configuration on
the first `l` sites is a function `Fin l → Fin n`.  So a matrix on these functions is an operator of
the volume `{0, …, l - 1}`.
-/

open Quantum.Lattice SmallIndexSubfactors

namespace Published2.Links.SmallIndexSubfactors

variable {n : ℕ} {A : Type*} [CStarAlgebra A]
  {κ : ∀ X : Finset ℕ, VolumeOp (fun _ ↦ n) X →⋆ₐ[ℂ] A}

/-- **The matrices on functions are the operators of the first sites.**  In every quasi-local
algebra with `n` levels at the sites `0, 1, 2, …`, the proof's embedding of the matrices on the
functions `Fin l → Fin n` is the official embedding of the operators of the volume `{0, …, l - 1}`,
a function being read as a configuration on this volume. -/
theorem localEmbedding_levelHom (hκ : IsQuasiLocalAlgebra (fun _ ↦ n) κ) (l : ℕ)
    (M : Matrix (Fin l → Fin n) (Fin l → Fin n) ℂ) :
    localEmbedding hκ (levelHom n l M) = κ (Finset.range l)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (M.reindex (funConfigEquiv n l) (funConfigEquiv n l))) :=
  rfl

end Published2.Links.SmallIndexSubfactors
