/-
The fundamental class modulo two of a closed surface glued from triangles.
-/
import Canon.Lemmas.InstantonFloer.Admissible.Dual.FundamentalChain
import Canon.Lemmas.Links5.Proofs.FlagChain
import Canon.Lemmas.Links5.Proofs.FlagChart
import Canon.Lemmas.Surface.ClosedSmoothStructure

/-!
# Closed surfaces of flags

The space glued from the triangles of the flags of a closed surface has a smooth structure, and the
sum of its triangles represents the fundamental class modulo two.

## Main results

* `InstantonFloer.Admissible.exists_isManifold_flagSpace`
* `InstantonFloer.Admissible.isModTwoFundamentalChain_flagChain`
-/

open FlagSurface Links5 Set
open scoped Manifold ContDiff

namespace InstantonFloer.Admissible

variable {Φ : Type} [Fintype Φ] {r₀ r₁ r₂ : Equiv.Perm Φ}

/-- The space of the flags of a closed surface has a smooth structure. -/
theorem exists_isManifold_flagSpace (h : IsFlagSurface r₀ r₁ r₂) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (FlagSpace ![r₀, r₁, r₂]),
      IsManifold (𝓡 2) ∞ (FlagSpace ![r₀, r₁, r₂]) :=
  Surface.exists_chartedSpace_isManifold_of_isClosedManifold <|
    TopManifold.isClosedManifold_of_compactSpace fun p => by
      obtain ⟨e, he⟩ := exists_chart_flagSpace h p
      let r : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
      exact ⟨e.trans r.toOpenPartialHomeomorph, by simpa using he⟩

/-- **The sum of the triangles of the flags of a closed surface represents the fundamental class
modulo two.** -/
theorem isModTwoFundamentalChain_flagChain (h : IsFlagSurface r₀ r₁ r₂) :
    IsModTwoFundamentalChain (FlagSpace.flagChain ![r₀, r₁, r₂]) := by
  obtain ⟨_, _⟩ := exists_isManifold_flagSpace h
  have : SecondCountableTopology (FlagSpace ![r₀, r₁, r₂]) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _
  have hs : ∀ (i : Fin 3) x, ![r₀, r₁, r₂] i (![r₀, r₁, r₂] i x) = x :=
    Fin.forall_fin_succ.2 ⟨h.invol₀, Fin.forall_fin_two.2 ⟨h.invol₁, h.invol₂⟩⟩
  have hne : ∀ (i : Fin 3) x, ![r₀, r₁, r₂] i x ≠ x :=
    Fin.forall_fin_succ.2 ⟨h.ne₀, Fin.forall_fin_two.2 ⟨h.ne₁, h.ne₂⟩⟩
  exact ⟨FlagSpace.isModTwoCycle_flagChain hs hne _, FlagSpace.modTwoClass_flagChain_ne_zero
    (TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace (n := 2)) hs hne⟩

end InstantonFloer.Admissible
