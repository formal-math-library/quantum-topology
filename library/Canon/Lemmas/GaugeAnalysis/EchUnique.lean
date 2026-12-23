/-
Embedded contact homology is unique up to isomorphism.
-/
import Canon.FloerApplications.TaubesIsomorphism.Homology
import Canon.Lemmas.GaugeAnalysis.EmbeddedContact.CompatibleBaire

/-!
# Uniqueness of embedded contact homology

The relation that defines embedded contact homology asks for a dense countable intersection of open
sets of compatible structures.  As these form a non-empty Baire space, two such sets meet, so two
groups in the relation are isomorphic, and the isomorphisms can be chosen transitively.

## Main results

* `GaugeAnalysis.EchUnique.exists_transitive_system`: the transitive system modulo two, as in the
  theorem of Colin, Ghiggini and Honda.
* `GaugeAnalysis.EchUnique.nonempty_iso_integral`: uniqueness over the integers.
-/

universe u

open scoped Manifold ContDiff Topology
open Set HeegaardFloer

noncomputable section

namespace GaugeAnalysis.EchUnique

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}

/-- Two dense countable intersections of open sets of compatible structures on a closed manifold
meet. -/
theorem exists_mem_inter [CompactSpace M]
    (hne : Nonempty {J : EndomorphismField (𝓡 3) M // EmbeddedContact.IsCompatibleStructure α J})
    {G G' : Set {J : EndomorphismField (𝓡 3) M // EmbeddedContact.IsCompatibleStructure α J}}
    (hG : IsGδ G) (hd : Dense G) (hG' : IsGδ G') (hd' : Dense G') : (G ∩ G').Nonempty := by
  have := CompatibleStructure.baireSpace (α := α)
  exact (hd.inter_of_Gδ hG hG' hd').nonempty

/-- Embedded contact homology modulo two is unique up to isomorphism. -/
theorem nonempty_iso_modTwo {V V' : ModuleCat.{u} (ZMod 2)}
    (h : EmbeddedContact.IsEmbeddedContactHomologyModTwo α Γ o V)
    (h' : EmbeddedContact.IsEmbeddedContactHomologyModTwo α Γ o V') :
    Nonempty (V ≃ₗ[ZMod 2] V') := by
  obtain ⟨hc, -, -, -, hne, G, hG, hd, hV⟩ := h
  obtain ⟨-, -, -, -, -, G', hG', hd', hV'⟩ := h'
  obtain ⟨J, hJ, hJ'⟩ := exists_mem_inter hne hG hd hG' hd'
  obtain ⟨i⟩ := (hV J hJ).2.2
  obtain ⟨j⟩ := (hV' J hJ').2.2
  exact ⟨(i.symm ≪≫ j).toLinearEquiv⟩

/-- Embedded contact homology over the integers is unique up to isomorphism. -/
theorem nonempty_iso_integral {V V' : ModuleCat.{u} ℤ}
    (h : FarFloer.Taubes.IsEmbeddedContactHomology α Γ o V)
    (h' : FarFloer.Taubes.IsEmbeddedContactHomology α Γ o V') : Nonempty (V ≃ₗ[ℤ] V') := by
  obtain ⟨hc, -, -, -, hne, G, hG, hd, hV⟩ := h
  obtain ⟨-, -, -, -, -, G', hG', hd', hV'⟩ := h'
  obtain ⟨J, hJ, hJ'⟩ := exists_mem_inter hne hG hd hG' hd'
  obtain ⟨d⟩ := (hV J hJ).2.1
  obtain ⟨i⟩ := ((hV J hJ).2.2 d).2.2
  obtain ⟨j⟩ := ((hV' J hJ').2.2 d).2.2
  exact ⟨(i.symm ≪≫ j).toLinearEquiv⟩

/-- **A transitive system of isomorphisms** joins all models of embedded contact homology modulo
two. -/
theorem exists_transitive_system :
    ∃ φ : ∀ V V' : ModuleCat.{u} (ZMod 2),
        EmbeddedContact.IsEmbeddedContactHomologyModTwo α Γ o V →
          EmbeddedContact.IsEmbeddedContactHomologyModTwo α Γ o V' → (V ≃ₗ[ZMod 2] V'),
      ∀ (V V' V'' : ModuleCat.{u} (ZMod 2))
        (h : EmbeddedContact.IsEmbeddedContactHomologyModTwo α Γ o V)
        (h' : EmbeddedContact.IsEmbeddedContactHomologyModTwo α Γ o V')
        (h'' : EmbeddedContact.IsEmbeddedContactHomologyModTwo α Γ o V''),
        (φ V V' h h').trans (φ V' V'' h' h'') = φ V V'' h h'' := by
  by_cases hne : ∃ V, EmbeddedContact.IsEmbeddedContactHomologyModTwo α Γ o V
  · obtain ⟨V₀, h₀⟩ := hne
    let e : ∀ V, EmbeddedContact.IsEmbeddedContactHomologyModTwo α Γ o V → (V₀ ≃ₗ[ZMod 2] V) :=
      fun V h => (nonempty_iso_modTwo h₀ h).some
    refine ⟨fun V V' h h' => (e V h).symm.trans (e V' h'), fun V V' V'' h h' h'' => ?_⟩
    ext v
    simp
  · exact ⟨fun V V' h => absurd ⟨V, h⟩ hne, fun V _ _ h => absurd ⟨V, h⟩ hne⟩

end GaugeAnalysis.EchUnique
