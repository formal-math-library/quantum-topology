import Canon.Lemmas.KnotContact.Augments
import Canon.Lemmas.Links2.Proofs.KnotContact.KnotAlgebra
import Canon.Published2.KnotDGA.GeneratorMatrix

/-!
# The algebras of cords and generators and their matrices

The proof that knot contact homology is an invariant works with the free algebras `NgDGA.CordAlg` on
the cords and `NgDGA.Alg` on all generators, and with matrices of cords and of generators whose
entries carry a weight `NgDGA.Weight`.  This file compares them with the official algebras and with
the official matrices `B`, `B̂`, `C`, `D`, `E` and `F`, which have the weights `NgDGA.augWeight`.

* `cordAlg_eq`: the algebra of cords is the official one.
* `map_algEquiv_homog`: the algebra on all generators is the official one, with its grading.
* `map_gB_augWeight`, `map_gBH_augWeight`: the matrices of the generators `b`.
* `map_generatorMatrices`: the matrices of the other generators.
-/

noncomputable section

open NgDGA KnotContact Published2.KnotDGA

namespace Published2.Links.KnotContact

variable (R : Type*) [CommRing R] (ι : Type*)

/-- **The algebra of cords** that the proofs use is the official one, for every ring of coefficients
and every set of strands. -/
theorem cordAlg_eq : CordAlg R ι = Published2.KnotDGA.CordAlgebra R ι :=
  rfl

variable {R ι}

/-- **The algebra on all generators**: the isomorphism that renames the generators carries the
elements of each degree onto those of this degree in the official algebra. -/
theorem map_algEquiv_homog (k : ℕ) :
    (homog R (Gen.deg (ι := ι)) k).map (algEquiv ι (1 : Rˣ)).toLinearMap =
      Published2.KnotDGA.grading R ι k := by
  refine le_antisymm ?_ fun p hp => ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact algEquiv_mem_homog 1 hp
  · refine ⟨rename R (genEquiv ι).symm p, rename_mem_homog (fun g => ?_) hp, ?_⟩
    · rw [← degree_genEquiv, Equiv.apply_symm_apply]
    · refine (algEquiv_one _).trans ?_
      simp

/-- **The matrix `B`** is the official one. -/
theorem map_gB_augWeight (μ U V : R) (n : ℕ) :
    (augWeight μ U V n).gB.map (rename R (genEquiv (Fin n))) = matrixB n μ V := by
  ext i j
  by_cases h : i = j <;> by_cases h' : i < j <;>
    simp [Weight.gB, weighted, matrixB, h, h', augWeight, genEquiv]

/-- **The matrix `B̂`** is the official one. -/
theorem map_gBH_augWeight (μ U V : R) (n : ℕ) :
    (augWeight μ U V n).gBH.map (rename R (genEquiv (Fin n))) = hatMatrixB n μ U := by
  ext i j
  by_cases h : i = j <;> by_cases h' : i < j <;>
    simp [Weight.gBH, weighted, hatMatrixB, h, h', augWeight, genEquiv]

/-- **The matrices `C`, `D`, `E` and `F`** are the official ones, for every set of strands. -/
theorem map_generatorMatrices :
    (gC : Matrix ι ι (Alg R ι)).map (rename R (genEquiv ι)) = generatorMatrix R .c ∧
      (gD : Matrix ι ι (Alg R ι)).map (rename R (genEquiv ι)) = generatorMatrix R .d ∧
      (gE : Matrix ι ι (Alg R ι)).map (rename R (genEquiv ι)) = generatorMatrix R .e ∧
      (gF : Matrix ι ι (Alg R ι)).map (rename R (genEquiv ι)) = generatorMatrix R .f := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> exact rename_ι _ _

end Published2.Links.KnotContact
