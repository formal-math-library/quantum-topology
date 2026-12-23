/-
Triangle maps of complexes in genus zero.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Canon.Lemmas.FloerTheory.TriangleChainMaps.GenusZeroCounts
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.FloerAnalysis.Naturality.PushVertex
import Canon.Lemmas.FloerAnalysis.Naturality.SphereVertices
import Canon.Lemmas.HeegaardFloer.GenusZeroVertex
import Mathlib.Tactic

/-!
# Triangle maps of complexes in genus zero

Without circles the top generator is the empty tuple at level zero and the one triangle has
multiplicity zero.  So the triangle maps of a move between vertices of genus zero are the maps
homotopic to the identification of the generators by the surfaces.  On the based three-sphere this
is the identity, and the zero map is none.

## Main results

In the namespace `FloerTheory.TriangleChainMaps`:

* `isUpperChainMap_iff`, `isLowerChainMap_iff`: the triangle maps of a move from a vertex of genus
  zero.
* `exists_isUpperChainMap_iff_eq_id`, `exists_isLowerChainMap_iff_eq_id`: on the three-sphere they
  are the identity alone.
* `exists_isTriangleChainMap_id_not_zero`: in the minus flavour zero is none.
-/

open scoped Manifold ContDiff
open FloerAnalysis HeegaardFloer Set

namespace FloerTheory.TriangleChainMaps

section Move

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n n' : FloerVertex X f s}

/-- In genus zero the triangle maps of a move of the upper circles from `n` to `n'` are the maps
from the complex of `n` to that of `n'` homotopic to the identification of the generators. -/
theorem isUpperChainMap_iff (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path)
    (h0 : n.diagram.genus = 0) (φ : n.Chains →ₗ[ZMod 2] n'.Chains) :
    IsUpperChainMap n n' σ φ ↔
      n.AreHomotopic n' φ (levelMap (pointCoefficient
        fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
          Carries σ.surfaceEquiv x.1.1 y.1.1) f.levels) := by
  have hd : n.diagram.genus + 1 - 1 = 0 := by omega
  obtain ⟨F, h₁, h₂, -⟩ := σ.exists_isNearlySymmetric
  obtain ⟨u⟩ := nonempty_unique_generator (a := range ∘ n.diagram.upper) (b := range ∘ σ.third) hd
  unfold IsUpperChainMap
  simp only [isTopGenerator_iff hd default, forall_eq, exists_eq, true_and,
    upper_coefficient_eq σ h0, holdsForGenericTriangleFamily_const_iff hd h₁ h₂]
  exact holdsForGenericPath_const_iff _ _

/-- The same for a move of the lower circles. -/
theorem isLowerChainMap_iff (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path)
    (h0 : n.diagram.genus = 0) (φ : n.Chains →ₗ[ZMod 2] n'.Chains) :
    IsLowerChainMap n n' σ φ ↔
      n.AreHomotopic n' φ (levelMap (pointCoefficient
        fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
          Carries σ.surfaceEquiv x.1.1 y.1.1) f.levels) := by
  have hd : n.diagram.genus + 1 - 1 = 0 := by omega
  obtain ⟨F, h₁, -, h₃⟩ := σ.exists_isNearlySymmetric
  obtain ⟨u⟩ := nonempty_unique_generator (a := range ∘ σ.third) (b := range ∘ n.diagram.lower) hd
  unfold IsLowerChainMap
  simp only [isTopGenerator_iff hd default, forall_eq, exists_eq, true_and,
    lower_coefficient_eq σ h0, holdsForGenericTriangleFamily_const_iff hd h₃ h₁]
  exact holdsForGenericPath_const_iff _ _

end Move

section Sphere

open StabilisationExample (baseSphere base)
open SphereVertices (frameClass)
open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier)

/-- On the vertices of genus zero the identification by the identity is the identity, and maps
homotopic to it are equal to it, as the differential is zero. -/
theorem areHomotopic_carries_id_iff (n : FloerVertex baseSphere f s) (h0 : n.diagram.genus = 0)
    (φ : n.Chains →ₗ[ZMod 2] n.Chains) :
    n.AreHomotopic n φ (levelMap (pointCoefficient
      fun x y : n.diagram.spinGenerators s => Carries id x.1.1 y.1.1) f.levels) ↔
      φ = LinearMap.id := by
  rw [SphereVertices.levelMap_carries_id]
  have hδ : n.chainDifferential = 0 :=
    SphereDiagram.levelDifferential_levelCount_eq_zero n.diagram h0 n.path _ _
  constructor
  · rintro ⟨-, -, H, -, hH⟩
    simp only [hδ, LinearMap.zero_comp, LinearMap.comp_zero, add_zero] at hH
    exact LinearMap.ext fun v => sub_eq_zero.1 (LinearMap.congr_fun hH v)
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, 0, by simp,
      LinearMap.ext fun v => (sub_self v).trans (by simp [hδ])⟩

/-- On the three-sphere a vertex of genus zero has a move of the upper circles to itself, of which
the identity is the one triangle map. -/
theorem exists_isUpperChainMap_iff_eq_id :
    ∃ (n : FloerVertex baseSphere f s)
      (σ : UpperTriangleStep f s n.diagram n.path n.diagram n.path),
      n.diagram = base ∧ ∀ φ, IsUpperChainMap n n σ φ ↔ φ = LinearMap.id := by
  obtain ⟨n, σ, h0, hσ⟩ := exists_upperStep_refl f s
  refine ⟨n, σ, h0, fun φ => ?_⟩
  have hg : n.diagram.genus = 0 := h0 ▸ rfl
  rw [isUpperChainMap_iff σ hg φ, hσ]
  exact areHomotopic_carries_id_iff f s n hg φ

/-- The same for a move of the lower circles. -/
theorem exists_isLowerChainMap_iff_eq_id :
    ∃ (n : FloerVertex baseSphere f s)
      (σ : LowerTriangleStep f s n.diagram n.path n.diagram n.path),
      n.diagram = base ∧ ∀ φ, IsLowerChainMap n n σ φ ↔ φ = LinearMap.id := by
  obtain ⟨n, σ, h0, hσ⟩ := exists_lowerStep_refl f s
  refine ⟨n, σ, h0, fun φ => ?_⟩
  have hg : n.diagram.genus = 0 := h0 ▸ rfl
  rw [isLowerChainMap_iff σ hg φ, hσ]
  exact areHomotopic_carries_id_iff f s n hg φ

/-- In the minus flavour and the class of the frame the complexes are not zero, so zero is a
triangle map of neither move. -/
theorem exists_isTriangleChainMap_id_not_zero :
    (∃ (n : FloerVertex baseSphere Flavour.minus frameClass)
      (σ : UpperTriangleStep Flavour.minus frameClass n.diagram n.path n.diagram n.path),
      IsUpperChainMap n n σ LinearMap.id ∧ ¬ IsUpperChainMap n n σ 0) ∧
    ∃ (n : FloerVertex baseSphere Flavour.minus frameClass)
      (σ : LowerTriangleStep Flavour.minus frameClass n.diagram n.path n.diagram n.path),
      IsLowerChainMap n n σ LinearMap.id ∧ ¬ IsLowerChainMap n n σ 0 := by
  have key : ∀ (n : FloerVertex baseSphere Flavour.minus frameClass),
      (n.diagram.spinGenerators frameClass).Nonempty → (0 : Module.End (ZMod 2) n.Chains) ≠ 1 := by
    rintro n ⟨x, hx⟩ h
    have := LinearMap.congr_fun h
      (Finsupp.single (⟨x, hx⟩, ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩) 1)
    exact one_ne_zero (Finsupp.single_eq_zero.1 this.symm)
  have hne : (base.spinGenerators frameClass).Nonempty := SphereDiagram.spinGenerators_nonempty
  refine ⟨?_, ?_⟩
  · obtain ⟨n, σ, h0, h⟩ := exists_isUpperChainMap_iff_eq_id Flavour.minus frameClass
    exact ⟨n, σ, (h _).2 rfl, fun h' => key n (h0.symm ▸ hne) ((h 0).1 h')⟩
  · obtain ⟨n, σ, h0, h⟩ := exists_isLowerChainMap_iff_eq_id Flavour.minus frameClass
    exact ⟨n, σ, (h _).2 rfl, fun h' => key n (h0.symm ▸ hne) ((h 0).1 h')⟩

end Sphere

end FloerTheory.TriangleChainMaps
