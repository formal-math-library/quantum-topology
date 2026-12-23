import Canon.Lemmas.FloerAnalysis.ALG.CubeEndgame
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.HeightPage

/-!
# The reduced Khovanov chains as the first page

When the homology of the generators of each height is the group of the reduced Khovanov chains in
that degree, the proofs about branched double covers read the first page of the spectral sequence of
the height as these chains. This is the official isomorphism of the first page with the homology of
the graded piece, followed by the given identification.

## Main results

* `Published2.Links.HeightPage.exists_chainsEquiv_eq`: the two isomorphisms agree.
-/

open FilteredComplex FloerAnalysis FloerAnalysis.HeightPage HeegaardFloer KhovanovB Diagram

namespace Published2.Links.HeightPage

variable {X : Type} {h : X → ℤ} {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
  (hh : ∀ q, step h q ≤ (step h q).comap d) {D : PD} {p : D.Edge}
  (φ : ∀ q, differentialHomology (block h d q q) ≃ₗ[ZMod 2] reducedChains (ZMod 2) D p q)

/-- Let `φ` identify the homology of the generators of each height with the reduced Khovanov chains.
The isomorphism `FloerAnalysis.CubeEndgame.chainsEquiv` is the official isomorphism of the first
page with the homology of the graded piece, followed by the map that sends the class of `z` to the
value of `φ` at the class of the part of height `q` of `z`. -/
theorem exists_chainsEquiv_eq (q : ℤ) :
    ∃ e : (LinearMap.ker (Published2.SpectralSequence.gradedMap d hh q) ⧸
        (LinearMap.range (Published2.SpectralSequence.gradedMap d hh q)).submoduleOf
          (LinearMap.ker (Published2.SpectralSequence.gradedMap d hh q))) ≃ₗ[ZMod 2]
        reducedChains (ZMod 2) D p q,
      (∀ (z : step h q) (hz : Submodule.Quotient.mk z ∈
          LinearMap.ker (Published2.SpectralSequence.gradedMap d hh q))
        (hz' : restrict h q z ∈ LinearMap.ker (block h d q q)),
        e (Submodule.Quotient.mk ⟨_, hz⟩) = φ q (homologyMk _ ⟨_, hz'⟩)) ∧
      CubeEndgame.chainsEquiv hh φ q =
        (Published2.SpectralSequence.pageOneEquiv d d hh hh q).trans e := by
  obtain ⟨e, he, h⟩ := exists_linearEquiv hh q
  refine ⟨e.trans (φ q), fun z hz hz' => congrArg (φ q) (he z hz hz'), ?_⟩
  rw [CubeEndgame.chainsEquiv, h, LinearEquiv.trans_assoc]

end Published2.Links.HeightPage
