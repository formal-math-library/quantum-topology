/-
The first page of the spectral sequence of a height of generators.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HeightPage
import Canon.Published2.SpectralSequence.PageOne

/-!
# The first page of the spectral sequence of a height of generators

A height of the generators of a complex filters it.  The proofs about Floer homology identify the
first page of its spectral sequence with the homology of the generators of one height.  This is the
official isomorphism with the homology of the graded piece, in which the generators of this height
are a basis.

## Main results

* `Published2.Links.HeightPage.exists_linearEquiv`: the two isomorphisms agree.
-/

open FilteredComplex FloerAnalysis HeegaardFloer FloerAnalysis.HeightPage

namespace Published2.Links.HeightPage

variable {X : Type*} {h : X → ℤ} {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
  (hh : ∀ q, step h q ≤ (step h q).comap d)

/-- **The first page.**  The isomorphism of the proofs is the official isomorphism of the first page
with the homology of the graded piece, followed by an isomorphism with the homology of the
generators of height `q`, which sends the class of `z` to that of the part of height `q` of `z`. -/
theorem exists_linearEquiv (q : ℤ) :
    ∃ e : (LinearMap.ker (Published2.SpectralSequence.gradedMap d hh q) ⧸
        (LinearMap.range (Published2.SpectralSequence.gradedMap d hh q)).submoduleOf
          (LinearMap.ker (Published2.SpectralSequence.gradedMap d hh q))) ≃ₗ[ZMod 2]
        differentialHomology (block h d q q),
      (∀ (z : step h q) (hz : Submodule.Quotient.mk z ∈
          LinearMap.ker (Published2.SpectralSequence.gradedMap d hh q))
        (hz' : restrict h q z ∈ LinearMap.ker (block h d q q)),
        e (Submodule.Quotient.mk ⟨_, hz⟩) = homologyMk _ ⟨_, hz'⟩) ∧
      HeightPage.pageOneEquiv h d hh q =
        (Published2.SpectralSequence.pageOneEquiv d d hh hh q).trans e := by
  refine ⟨(Published2.SpectralSequence.pageOneEquiv d d hh hh q).symm.trans
    (HeightPage.pageOneEquiv h d hh q), fun z hz hz' => ?_, ?_⟩
  · have hdz : d z ∈ step h (q + 1) := mem_step_succ (hh q z.2) <| by
      rw [restrict_apply hh z.2]
      exact hz'
    let c : page d d (step h) (step h) (step h) 1 q := Submodule.Quotient.mk ⟨z, z.2, hdz⟩
    have h1 : (Published2.SpectralSequence.pageOneEquiv d d hh hh q).symm
        (Submodule.Quotient.mk ⟨_, hz⟩) = c := (LinearEquiv.symm_apply_eq _).2 rfl
    rw [LinearEquiv.trans_apply, h1]
    rfl
  · rw [← LinearEquiv.trans_assoc, LinearEquiv.self_trans_symm, LinearEquiv.refl_trans]

end Published2.Links.HeightPage
