import Canon.Bridge.Proofs.CGP.Torsion.EulerCopy
import Canon.Lemmas.Links2.Proofs.HomologyOrientation.Graded

/-!
# Homology orientations of a space

`Canon.HomologyOrientation X` orients the sum of the real homology groups of `X` with forms in the
numbers below its dimension, `AlgebraicTopology.HomologyOrientation X` the sum of the homology
groups relative to the empty set with forms in the pairs of a degree and a place.  For spaces whose
total real homology is finite dimensional the two types are in bijection, and corresponding
orientations are determined by the same graded bases, listed by increasing degree.

## Main definitions

* `Published2.Links.HomologyOrientation.homologyEquiv`: the real homology of a space in one degree.
* `Published2.Links.HomologyOrientation.orientationEquiv`: the bijection of homology orientations.

## Main results

* `Published2.Links.HomologyOrientation.isPositive_orientationEquiv_iff`: the graded bases that
  determine an orientation agree.
-/

open AlgebraicTopology DirectSum Module

noncomputable section

namespace Published2.Links.HomologyOrientation

variable (X : Type) [TopologicalSpace X]

/-- The real homology of a space in one degree: the class of a cycle goes to the class of the same
chain relative to the empty set. -/
def homologyEquiv (i : ℕ) : (Canon.singularChainsOver ℝ X).homology i ≃ₗ[ℝ]
    relativeHomology ℝ (Set.univ : Set X) ∅ (Set.subset_univ ∅) i :=
  (homologyCopy ℝ (Homeomorph.refl X) i).trans (HomologyOrientation.absoluteEquiv X i)

/-- The homology orientations of a space with finite dimensional total real homology are the same in
both parts of the library. -/
def orientationEquiv [FiniteDimensional ℝ (Canon.TotalRealHomology X)] :
    Canon.HomologyOrientation X ≃ HomologyOrientation X :=
  gradedEquiv (homologyEquiv X)

/-- The bijection respects the passage to the opposite homology orientation. -/
theorem orientationEquiv_neg [FiniteDimensional ℝ (Canon.TotalRealHomology X)]
    (η : Canon.HomologyOrientation X) : orientationEquiv X (-η) = -orientationEquiv X η :=
  gradedEquiv_neg _ η

variable {X}

/-- A graded basis of the real homology determines a homology orientation in the official sense
exactly when its vectors, listed by increasing degree, form a basis with that orientation. -/
theorem isPositive_orientationEquiv_iff [FiniteDimensional ℝ (Canon.TotalRealHomology X)]
    (η : Canon.HomologyOrientation X)
    (b : Basis (Fin (finrank ℝ (Canon.TotalRealHomology X))) ℝ (Canon.TotalRealHomology X))
    {k : ℕ → ℕ} (g : ∀ i, Basis (Fin (k i)) ℝ ((Canon.singularChainsOver ℝ X).homology i))
    (ε : (Σ i, Fin (k i)) ≃ Fin (finrank ℝ (Canon.TotalRealHomology X)))
    (hε : ∀ i j, (ε ⟨i, j⟩ : ℕ) = ∑ l ∈ Finset.range i, k l + j)
    (hb : ∀ i j, b (ε ⟨i, j⟩) =
      DirectSum.of (fun n => ((Canon.singularChainsOver ℝ X).homology n : Type)) i (g i j)) :
    (orientationEquiv X η).IsPositive (fun i => (g i).map (homologyCopy ℝ (Homeomorph.refl X) i)) ↔
      b.orientation = η := by
  classical
  have hk : ∀ i, k i = finrank ℝ ((Canon.singularChainsOver ℝ X).homology i) := fun i => by
    rw [Module.finrank_eq_card_basis (g i), Fintype.card_fin]
  have hk' : ∀ i, k i =
      finrank ℝ (relativeHomology ℝ (Set.univ : Set X) ∅ (Set.subset_univ ∅) i) := fun i =>
    (hk i).trans (homologyEquiv X i).finrank_eq
  let _ : Fintype (Σ i, Fin (finrank ℝ
      (relativeHomology ℝ (Set.univ : Set X) ∅ (Set.subset_univ ∅) i))) :=
    Fintype.ofEquiv _ (ε.symm.trans (Equiv.sigmaCongrRight fun i => finCongr (hk' i)))
  have key : (orientationEquiv X b.orientation).IsPositive
      (fun i => (g i).map (homologyCopy ℝ (Homeomorph.refl X) i)) := by
    have : FiniteDimensional ℝ (⨁ i, ((Canon.singularChainsOver ℝ X).homology i : Type)) :=
      ‹FiniteDimensional ℝ (Canon.TotalRealHomology X)›
    refine ⟨hk', inferInstance, ?_⟩
    refine (gradedEquiv_orientation (homologyEquiv X) b _ hk' fun i j => ?_).symm
    refine Eq.trans (congrArg b (Fin.ext ?_)) ((hb i j).trans (congrArg _ ?_))
    · rw [val_listing, hε]
      simp only [hk]
      rfl
    · exact ((homologyEquiv X i).symm_apply_apply (g i j)).symm
  exact ⟨fun h => (orientationEquiv X).injective (key.unique h), fun h => h ▸ key⟩

end Published2.Links.HomologyOrientation
