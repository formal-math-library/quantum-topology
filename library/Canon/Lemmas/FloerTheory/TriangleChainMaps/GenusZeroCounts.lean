/-
Counts of triangles in genus zero and steps of the diagram without circles to itself.
-/
import Canon.FloerAnalysis.Naturality.System
import Canon.Lemmas.FloerTheory.TriangleChainMaps.NoCircles
import Mathlib.Tactic

/-!
# Triangle counts in genus zero

Without circles the top generator is the empty tuple at level zero and the one triangle has
multiplicity zero, so the coefficients of a triangle step are those of the identification of the
generators by the surfaces.  The diagram of genus zero of the three-sphere has steps to itself
with the identity of its surface.

## Main results

In the namespace `FloerTheory.TriangleChainMaps`:

* `upper_coefficient_eq`, `lower_coefficient_eq`: the coefficients of a step.
* `exists_upperStep_refl`, `exists_lowerStep_refl`: steps on the three-sphere.
-/

open scoped Manifold ContDiff
open FloerAnalysis HeegaardFloer Set

namespace FloerTheory.TriangleChainMaps

section Move

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n n' : FloerVertex X f s}

/-- In genus zero the count of triangles with the top generator in the corner is the matching of
the generators by the identification of the surfaces at level difference zero. -/
theorem upper_coefficient_eq (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path)
    (h0 : n.diagram.genus = 0)
    (p : ↥(torus (range ∘ n.diagram.upper) ∩ torus (range ∘ σ.third))) (K) :
    σ.coefficient K (Finsupp.single (p, ⟨0, mem_Iic.2 le_rfl⟩) 1) =
      pointCoefficient fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
        Carries σ.surfaceEquiv x.1.1 y.1.1 := by
  have hd : n.diagram.genus + 1 - 1 = 0 := by omega
  obtain ⟨u⟩ := nonempty_unique_generator (a := range ∘ n.diagram.lower) (b := range ∘ σ.third) hd
  have hsub : Subsingleton (SymmetricProductSpace n.diagram.Surface (n.diagram.genus + 1 - 1)) :=
    hd ▸ inferInstance
  funext x y k
  unfold UpperTriangleStep.coefficient pointCoefficient
  rw [finsum_unique, hsub.elim (default : ↥(torus _ ∩ torus _)).1 x.1.1, Finsupp.sum_single_index
    (zero_mul _), triangleLevelCount_eq hd]
  by_cases hk : k = 0
  · subst hk
    by_cases hc : Carries σ.surfaceEquiv x.1.1 y.1.1 <;> simp [hc]
  · simp [hk]

/-- The same for a move of the lower circles. -/
theorem lower_coefficient_eq (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path)
    (h0 : n.diagram.genus = 0)
    (p : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ n.diagram.lower))) (K) :
    σ.coefficient K (Finsupp.single (p, ⟨0, mem_Iic.2 le_rfl⟩) 1) =
      pointCoefficient fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
        Carries σ.surfaceEquiv x.1.1 y.1.1 := by
  have hd : n.diagram.genus + 1 - 1 = 0 := by omega
  obtain ⟨u⟩ := nonempty_unique_generator (a := range ∘ σ.third) (b := range ∘ n.diagram.upper) hd
  have hsub : Subsingleton (SymmetricProductSpace n.diagram.Surface (n.diagram.genus + 1 - 1)) :=
    hd ▸ inferInstance
  funext x y k
  unfold LowerTriangleStep.coefficient pointCoefficient
  rw [finsum_unique, hsub.elim (default : ↥(torus _ ∩ torus _)).1 x.1.1, Finsupp.sum_single_index
    (zero_mul _), triangleLevelCount_eq hd]
  by_cases hk : k = 0
  · subst hk
    by_cases hc : Carries σ.surfaceEquiv x.1.1 y.1.1 <;> simp [hc]
  · simp [hk]

end Move

section Sphere

open StabilisationExample (baseSphere base)
open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier)

/-- A vertex on the diagram of genus zero has a step of the upper circles to itself by the
identity of the surface. -/
theorem exists_upperStep_refl :
    ∃ (n : FloerVertex baseSphere f s)
      (σ : UpperTriangleStep f s n.diagram n.path n.diagram n.path),
      n.diagram = base ∧ σ.surfaceEquiv = Homeomorph.refl _ := by
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero base rfl
  obtain ⟨τ, hV, hg⟩ := exists_triangleData
  have : PreconnectedSpace base.Surface := inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  exact ⟨⟨base, J, rfl, SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl _ _, hJ⟩,
    { toTripleData := τ
      surfaceEquiv := Homeomorph.refl _
      holomorphic := ⟨mdifferentiable_id, mdifferentiable_id⟩
      bodies_eq := ⟨rfl, rfl⟩
      inclusion_eq := ⟨rfl, rfl⟩
      lower_eq := rfl
      upper_eq := congrArg range (funext fun i => i.elim0)
      isEquivalent := (funext fun i => i.elim0 : base.upper = τ.third) ▸ Relation.ReflTransGen.refl
      isAdmissible := ⟨zeroVector, fun _ _ _ h => (eq_zero_of_hasChernPairing_sphere h).symm,
        fun _ _ _ h => (eq_zero_of_hasChernPairing_sphere h).symm, fun _ _ => rfl,
        isTriangleAdmissibleFor f _⟩
      output := J
      intertwines := intertwinesPaths_self J
      isNearlySymmetric := by
        rw [hV, hg]
        exact ⟨isNearlySymmetricPathFor_empty _ J, isNearlySymmetricPathFor_empty _ J⟩ },
    rfl, rfl⟩

/-- A vertex on the diagram of genus zero has a step of the lower circles to itself by the
identity of the surface. -/
theorem exists_lowerStep_refl :
    ∃ (n : FloerVertex baseSphere f s)
      (σ : LowerTriangleStep f s n.diagram n.path n.diagram n.path),
      n.diagram = base ∧ σ.surfaceEquiv = Homeomorph.refl _ := by
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero base rfl
  obtain ⟨τ, hV, hg⟩ := exists_triangleData
  have : PreconnectedSpace base.Surface := inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  exact ⟨⟨base, J, rfl, SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl _ _, hJ⟩,
    { toTripleData := τ
      surfaceEquiv := Homeomorph.refl _
      holomorphic := ⟨mdifferentiable_id, mdifferentiable_id⟩
      bodies_eq := ⟨rfl, rfl⟩
      inclusion_eq := ⟨rfl, rfl⟩
      lower_eq := congrArg range (funext fun i => i.elim0)
      upper_eq := rfl
      isEquivalent := (funext fun i => i.elim0 : base.lower = τ.third) ▸ Relation.ReflTransGen.refl
      isAdmissible := ⟨zeroVector, fun _ _ _ h => (eq_zero_of_hasChernPairing_sphere h).symm,
        fun _ _ _ h => (eq_zero_of_hasChernPairing_sphere h).symm, fun _ _ => rfl,
        isTriangleAdmissibleFor f _⟩
      output := J
      intertwines := intertwinesPaths_self J
      isNearlySymmetric := by
        rw [hV, hg]
        exact ⟨isNearlySymmetricPathFor_empty _ J, isNearlySymmetricPathFor_empty _ J⟩ },
    rfl, rfl⟩

end Sphere

end FloerTheory.TriangleChainMaps
