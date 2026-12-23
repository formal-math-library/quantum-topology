/-
Naturality maps are unique when some vertex has genus zero.
-/
import Canon.Lemmas.HeegaardFloer.GenusZeroVertex
import Canon.Lemmas.HeegaardFloer.TorsionChernClass
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.FurtherProofs.FloerNaturality.CanonicalSystem.Proofs.AllLinked
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionFlavours.Proofs.MinusNaturality
import Canon.Lemmas.FurtherProofs.LightFloer.HeegaardFloer.SphereRationalHomology

/-!
# Naturality on the three-sphere

The naturality maps of a torsion structure are homotopy equivalences, and they are unique in every
flavour as soon as they are in the minus flavour.  A manifold with a vertex of genus zero is the
three-sphere.  There every minus complex is homotopy equivalent to that of the vertex of genus zero,
which has one generator and no differential, so that the identity is its one automorphism.  So
naturality maps are unique.

## Main results

* `FurtherProofs.FloerNaturality.exists_isHomotopyInverse_of_isNaturalityMap`: the inverses.
* `FurtherProofs.FloerNaturality.areHomotopic_of_minus`: uniqueness from the minus flavour.
* `FurtherProofs.FloerNaturality.areHomotopic_of_exists_genus_eq_zero`: uniqueness on the
  three-sphere.
-/

open FloerAnalysis HeegaardFloer StatementNotions
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n n' : FloerVertex X f s}
  {φ ψ : n.Chains →ₗ[ZMod 2] n'.Chains}

section Torsion

variable (ht : HasTorsionChernClass X.orientation s)
include ht

/-- **Naturality maps are homotopy equivalences** for a torsion structure. -/
theorem exists_isHomotopyInverse_of_isNaturalityMap (h : IsNaturalityMap n n' φ) :
    ∃ χ, n.IsHomotopyInverse n' φ χ := by
  obtain ⟨ψ, -, ⟨χ, hχ⟩, hφ⟩ := exists_isNaturalityMap_minus ht h
  exact HasHomotopyInverse.of_homotopic ⟨_, isHomotopyInverse_inFlavour ht hχ⟩ hφ.symm

/-- **Uniqueness in the minus flavour is enough** for a torsion structure. -/
theorem areHomotopic_of_minus
    (H : ∀ {m m' : FloerVertex X .minus s} {φ ψ : m.Chains →ₗ[ZMod 2] m'.Chains},
      IsNaturalityMap m m' φ → IsNaturalityMap m m' ψ → m.AreHomotopic m' φ ψ)
    (hφ : IsNaturalityMap n n' φ) (hψ : IsNaturalityMap n n' ψ) : n.AreHomotopic n' φ ψ := by
  obtain ⟨φ', hφ', -, eφ⟩ := exists_isNaturalityMap_minus ht hφ
  obtain ⟨ψ', hψ', -, eψ⟩ := exists_isNaturalityMap_minus ht hψ
  exact (eφ.trans (areHomotopic_inFlavour ht (H hφ' hψ'))).trans eψ.symm

end Torsion

/-- The manifold of a vertex of genus zero has only torsion structures. -/
theorem hasTorsionChernClass_of_genus_eq_zero {D : AnalyticDiagram X.orientation}
    (h0 : D.genus = 0) : HasTorsionChernClass X.orientation s := by
  have hs := D.isDiagram.complexStructure.isHeegaardSplitting
  rw [h0] at hs
  obtain ⟨G⟩ := hs.nonempty_homeomorph_sphere
  exact hasTorsionChernClass_of_isRationalHomologySphere _
    (isRationalHomologySphere_of_homeomorph_sphere' G) s

/-- A homotopy equivalence of a vertex of genus zero to itself is the identity in the minus
flavour. -/
theorem eq_id_of_isHomotopyInverse {m : FloerVertex X .minus s} (h0 : m.diagram.genus = 0)
    {φ ψ : m.Chains →ₗ[ZMod 2] m.Chains} (h : m.IsHomotopyInverse m φ ψ) : φ = LinearMap.id := by
  have hsub : ∀ k, k = 0 → Subsingleton (SymmetricProductSpace m.diagram.Surface k) := by
    rintro _ rfl
    exact SphereDiagram.subsingleton_symmetricProduct _
  have : Subsingleton m.diagram.Generator :=
    ⟨fun x y => Subtype.ext ((hsub _ h0).elim _ _)⟩
  have hδ : m.chainDifferential = 0 :=
    SphereDiagram.levelDifferential_levelCount_eq_zero _ h0 _ _ _
  obtain ⟨hφ, hψ, ⟨-, -, K, -, hK⟩, -⟩ := h
  rw [hδ, LinearMap.zero_comp, LinearMap.comp_zero, add_zero, sub_eq_zero] at hK
  exact eq_id_of_comp_eq_id (G := m.diagram.spinGenerators s) hφ.1 hψ.1 hK

/-- **Naturality maps are unique when some vertex has genus zero.** -/
theorem areHomotopic_of_exists_genus_eq_zero {n₀ : FloerVertex X f s} (h0 : n₀.diagram.genus = 0)
    (hφ : IsNaturalityMap n n' φ) (hψ : IsNaturalityMap n n' ψ) : n.AreHomotopic n' φ ψ := by
  have ht : HasTorsionChernClass X.orientation s := hasTorsionChernClass_of_genus_eq_zero h0
  refine areHomotopic_of_minus ht (fun {m m' φ ψ} hφ hψ => ?_) hφ hψ
  obtain ⟨a, ha⟩ := exists_isNaturalityMap (minusVertex ht n₀) m
  obtain ⟨b, hb⟩ := exists_isNaturalityMap m' (minusVertex ht n₀)
  obtain ⟨a', ha'⟩ := exists_isHomotopyInverse_of_isNaturalityMap ht ha
  obtain ⟨b', hb'⟩ := exists_isHomotopyInverse_of_isNaturalityMap ht hb
  have key : ∀ {χ : m.Chains →ₗ[ZMod 2] m'.Chains}, IsNaturalityMap m m' χ →
      m.AreHomotopic m' χ (b' ∘ₗ a') := fun {χ} hχ => by
    obtain ⟨η, hη⟩ := exists_isHomotopyInverse_of_isNaturalityMap ht hχ
    have e : b ∘ₗ χ ∘ₗ a = LinearMap.id :=
      eq_id_of_isHomotopyInverse (m := minusVertex ht n₀) h0 ((ha'.comp hη).comp hb')
    have h₁ : m.AreHomotopic m' χ ((b' ∘ₗ b) ∘ₗ χ) := hb'.2.2.1.symm.comp_right hη.1
    have h₂ : m.AreHomotopic m' ((b' ∘ₗ b) ∘ₗ χ) (((b' ∘ₗ b) ∘ₗ χ) ∘ₗ a ∘ₗ a') :=
      ha'.2.2.2.symm.comp_left h₁.2.1
    have h₃ : ((b' ∘ₗ b) ∘ₗ χ) ∘ₗ a ∘ₗ a' = b' ∘ₗ a' := congrArg (fun c => b' ∘ₗ c ∘ₗ a') e
    exact h₃ ▸ h₁.trans h₂
  exact (key hφ).trans (key hψ).symm

end FurtherProofs.FloerNaturality

end
