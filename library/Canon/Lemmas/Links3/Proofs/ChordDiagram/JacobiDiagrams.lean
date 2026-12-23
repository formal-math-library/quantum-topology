import Canon.Published3.ChordDiagram.CompletedJacobiEquiv

/-!
# Chord diagrams read as Jacobi diagrams

The maps between the algebra of chord diagrams on strands and the algebra of Jacobi diagrams on
strands that are used in the proofs are the official ones.

## Main results

* `Published3.Links.JacobiDiagrams.turnAll_eq`, `turnAllEquiv_eq`: turning all strands.
* `Published3.Links.JacobiDiagrams.downEquiv_eq`, `downAlgEquiv_eq`, `completedDownEquiv_eq`: the
  isomorphism of the two algebras and of their completions.
* `Published3.Links.JacobiDiagrams.chordClass_eq`: the resolution of all vertices off the strands
  is its inverse, followed by the reversal of all strands.
-/

open FiniteTypeFoundations Jacobi Jacobi.StrandResolution Published3.ChordDiagram StrandChord

namespace Published3.Links.JacobiDiagrams

/-- Turning every strand is the official reversal of all strands, as a linear map. -/
theorem turnAll_eq (k : Type*) [CommRing k] (X : Type) [DecidableEq X] :
    (turnAll : ChordAlgebra k X →ₗ[k] ChordAlgebra k X) = (reverseStrands k X).toLinearMap := rfl

/-- Turning every strand is the official reversal of all strands, as a linear bijection. -/
theorem turnAllEquiv_eq (k : Type*) [CommRing k] (X : Type) [DecidableEq X] :
    turnAllEquiv k X = reverseStrands k X := rfl

variable (k : Type*) [CommRing k] (X : Type) [Fintype X] [DecidableEq X]

/-- The linear bijection of chord diagrams and Jacobi diagrams on strands is the official one. -/
theorem downEquiv_eq : downEquiv k X = (jacobiEquiv k X).toLinearEquiv := rfl

/-- The isomorphism of the algebras of chord diagrams and of Jacobi diagrams on strands is the
official one. -/
theorem downAlgEquiv_eq : downAlgEquiv k X = jacobiEquiv k X := rfl

/-- The isomorphism of the completed algebras is the official one. -/
theorem completedDownEquiv_eq : completedDownEquiv k X = completedJacobiEquiv k X := rfl

variable {X}

/-- The combination of chord diagrams obtained from a Jacobi diagram on strands by resolving all
its vertices off the strands is the image of the diagram under the inverse of the official
isomorphism, with all strands reversed. -/
theorem chordClass_eq (D : TangleDiagram X) :
    chordClass k D = reverseStrands k X ((jacobiEquiv k X).symm (TangleSpace.of k _ D)) := by
  have hκ : ∀ x : X, skeletonKinds (fun _ : X => false) x = SiteKind.interval := fun _ => rfl
  let ρ : TangleSpace k (skeletonKinds fun _ : X => false) →ₗ[k] ChordAlgebra k X :=
    TangleSpace.lift (chordClass k) (fun D E h => chordClass_iso hκ h)
      (fun D v i j hij => chordClass_swapSlots D v hij) (fun D v w hD hvw => chordClass_ihx D hD hvw)
      (fun D s l₁ l₂ p q hpq _ hl => chordClass_fuse D hpq hl)
      (fun D s ℓ hs => absurd ((hκ s).symm.trans hs) (by decide))
  have hρ : ∀ E, ρ (TangleSpace.of k _ E) = chordClass k E := fun E => by
    change Submodule.liftQ _ _ _ (Submodule.Quotient.mk (Finsupp.single E 1)) = _
    rw [Submodule.liftQ_apply, Finsupp.lift_apply, Finsupp.sum_single_index] <;> simp
  have hinv : ρ.comp (chordsToJacobi k fun _ : X => false) = LinearMap.id := by
    refine LinearMap.ext_on_range (ChordAlgebra.span_range_of k (ι := X)) fun E => ?_
    rw [LinearMap.comp_apply, chordsToJacobi_of, hρ, chordClass_chordTangle, LinearMap.id_apply]
  obtain ⟨a, ha⟩ := (chordsToJacobi_bijective (X := X) k).2 (TangleSpace.of k _ D)
  have h1 : chordClass k D = a := by
    rw [← hρ, ← ha]
    exact LinearMap.congr_fun hinv a
  have h2 : jacobiEquiv k X (reverseStrands k X a) = TangleSpace.of k _ D := by
    refine Eq.trans ?_ ha
    exact congrArg (chordsToJacobi k fun _ : X => false) (turnAll_turnAll a)
  rw [h1, ← h2, AlgEquiv.symm_apply_apply]
  exact (turnAll_turnAll a).symm

end Published3.Links.JacobiDiagrams
