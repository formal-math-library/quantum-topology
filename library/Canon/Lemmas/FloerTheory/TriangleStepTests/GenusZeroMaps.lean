/-
Triangle maps of groups in genus zero.
-/
import Canon.Lemmas.FloerTheory.TriangleChainMaps.GenusZero

/-!
# The triangle maps of groups in genus zero

Without circles the count of triangles with the top generator is the matching of the generators by
the surfaces at level difference zero.  So the triangle map is what this matching induces: on the
three-sphere the identity, and in the minus flavour, whose group is not zero, zero is none.

## Main results

* `FloerTheory.TriangleStepTests.isMap_upper_iff`, `isMap_lower_iff`: the map in genus zero.
* `FloerTheory.TriangleStepTests.exists_isMap_id_not_zero`: the identity is one, zero is none.
-/

open scoped Manifold ContDiff Polynomial
open FloerAnalysis HeegaardFloer Set
open FloerTheory.TriangleChainMaps
open StabilisationExample (baseSphere base)
open SphereVertices (frameClass)

noncomputable section

namespace FloerTheory.TriangleStepTests

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n n' : FloerVertex X f s}

/-- In genus zero the map of a change of the upper circles is what the matching of the generators
induces. -/
theorem isMap_upper_iff (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path)
    (h0 : n.diagram.genus = 0)
    (m : n.diagram.homology n.path f (n.diagram.spinGenerators s) →ₗ[(ZMod 2)[X]]
      n'.diagram.homology n'.path f (n'.diagram.spinGenerators s)) :
    σ.IsMap m ↔ InducesOnHomology (levelMap (pointCoefficient
      fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
        Carries σ.surfaceEquiv x.1.1 y.1.1) f.levels) m := by
  have hd : n.diagram.genus + 1 - 1 = 0 := by omega
  obtain ⟨F, h₁, h₂, -⟩ := σ.exists_isNearlySymmetric
  obtain ⟨u⟩ := nonempty_unique_generator (a := range ∘ n.diagram.upper) (b := range ∘ σ.third) hd
  unfold UpperTriangleStep.IsMap
  simp only [isTopGenerator_iff hd default, forall_eq, exists_eq, true_and,
    upper_coefficient_eq σ h0, holdsForGenericTriangleFamily_const_iff hd h₁ h₂]
  exact holdsForGenericPath_const_iff _ _

/-- The same for a change of the lower circles. -/
theorem isMap_lower_iff (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path)
    (h0 : n.diagram.genus = 0)
    (m : n.diagram.homology n.path f (n.diagram.spinGenerators s) →ₗ[(ZMod 2)[X]]
      n'.diagram.homology n'.path f (n'.diagram.spinGenerators s)) :
    σ.IsMap m ↔ InducesOnHomology (levelMap (pointCoefficient
      fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
        Carries σ.surfaceEquiv x.1.1 y.1.1) f.levels) m := by
  have hd : n.diagram.genus + 1 - 1 = 0 := by omega
  obtain ⟨F, h₁, -, h₃⟩ := σ.exists_isNearlySymmetric
  obtain ⟨u⟩ := nonempty_unique_generator (a := range ∘ σ.third) (b := range ∘ n.diagram.lower) hd
  unfold LowerTriangleStep.IsMap
  simp only [isTopGenerator_iff hd default, forall_eq, exists_eq, true_and,
    lower_coefficient_eq σ h0, holdsForGenericTriangleFamily_const_iff hd h₃ h₁]
  exact holdsForGenericPath_const_iff _ _

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface

/-- With zero differential the class of a generator at a level is not zero. -/
theorem not_inducesOnHomology_id_zero {G : Type*} [Nonempty G] {c : G → G → ℤ → ZMod 2} {L : Set ℤ}
    (hL : L.Nonempty) (hc : levelDifferential c L = 0) :
    ¬ InducesOnHomology (cG := c) (cG' := c) (L := L) LinearMap.id 0 := by
  rintro ⟨-, -, h⟩
  obtain ⟨x⟩ := ‹Nonempty G›
  obtain ⟨i, hi⟩ := hL
  set v : G × L →₀ ZMod 2 := Finsupp.single (x, ⟨i, hi⟩) 1
  have hv : Module.AEval'.of (lowerLevel (ZMod 2) G L) v ∈
      stableCycles (lowerLevel (ZMod 2) G L) (levelDifferential c L) := fun P => by
    rw [hc]; rfl
  obtain ⟨_, e⟩ := h v hv
  have h0 := (Submodule.Quotient.mk_eq_zero _).1 e.symm
  have hbot : Submodule.span (ZMod 2)[X] (Module.AEval'.of (lowerLevel (ZMod 2) G L) ''
      (LinearMap.range (levelDifferential c L) : Set (G × L →₀ ZMod 2))) = ⊥ := by
    rw [hc, LinearMap.range_zero, Submodule.bot_coe, image_singleton, map_zero]
    exact Submodule.span_zero_singleton _
  have h1 : Module.AEval'.of (lowerLevel (ZMod 2) G L) v = 0 :=
    (Submodule.mem_bot _).1 (by rw [← hbot]; exact Submodule.mem_comap.1 h0)
  exact one_ne_zero (Finsupp.single_eq_zero.1 ((LinearEquiv.map_eq_zero_iff _).1 h1))

/-- On the three-sphere in the minus flavour the identity is a triangle map and zero is none. -/
theorem exists_isMap_id_not_zero :
    (∃ (n : FloerVertex baseSphere Flavour.minus frameClass)
      (σ : UpperTriangleStep Flavour.minus frameClass n.diagram n.path n.diagram n.path),
      σ.IsMap LinearMap.id ∧ ¬ σ.IsMap 0) ∧
    ∃ (n : FloerVertex baseSphere Flavour.minus frameClass)
      (σ : LowerTriangleStep Flavour.minus frameClass n.diagram n.path n.diagram n.path),
      σ.IsMap LinearMap.id ∧ ¬ σ.IsMap 0 := by
  have hne : (base.spinGenerators frameClass).Nonempty := SphereDiagram.spinGenerators_nonempty
  have hL : Flavour.minus.levels.Nonempty := ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩
  have hid : ∀ {D : AnalyticDiagram baseSphere.orientation} {e : D.Surface ≃ₜ D.Surface},
      D.inclusion ∘ e = D.inclusion → (⇑e : D.Surface → D.Surface) = id := fun {D e} h =>
    funext fun p => D.isDiagram.complexStructure.isEmbedding.injective (congrFun h p)
  constructor
  · obtain ⟨n, σ, hn, -⟩ := exists_isUpperChainMap_iff_eq_id Flavour.minus frameClass
    have h0 : n.diagram.genus = 0 := hn ▸ rfl
    have : Nonempty (n.diagram.spinGenerators frameClass) := (hn.symm ▸ hne).to_subtype
    have e := hid σ.inclusion_eq.1
    refine ⟨n, σ, (isMap_upper_iff σ h0 _).2 ?_, fun h => ?_⟩
    · rw [e, SphereVertices.levelMap_carries_id]
      exact InducesOnHomology.id
    · rw [isMap_upper_iff σ h0, e, SphereVertices.levelMap_carries_id] at h
      exact not_inducesOnHomology_id_zero hL
        (SphereDiagram.levelDifferential_levelCount_eq_zero n.diagram h0 n.path _ _) h
  · obtain ⟨n, σ, hn, -⟩ := exists_isLowerChainMap_iff_eq_id Flavour.minus frameClass
    have h0 : n.diagram.genus = 0 := hn ▸ rfl
    have : Nonempty (n.diagram.spinGenerators frameClass) := (hn.symm ▸ hne).to_subtype
    have e := hid σ.inclusion_eq.1
    refine ⟨n, σ, (isMap_lower_iff σ h0 _).2 ?_, fun h => ?_⟩
    · rw [e, SphereVertices.levelMap_carries_id]
      exact InducesOnHomology.id
    · rw [isMap_lower_iff σ h0, e, SphereVertices.levelMap_carries_id] at h
      exact not_inducesOnHomology_id_zero hL
        (SphereDiagram.levelDifferential_levelCount_eq_zero n.diagram h0 n.path _ _) h

end FloerTheory.TriangleStepTests

end
