/-
The generators of the two diagrams of the three-sphere in each `Spin^c` structure.
-/
import Canon.Lemmas.FloerTheory.StabilisationExample.Value
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereVectorField
import Canon.Lemmas.HeegaardFloer.SpinClassPushforward
import Canon.Models.FloerAnalysis.CliffordSpinClassPositive

/-!
# The generators of the sphere

The diagram of genus zero and its stabilisation of genus one both have a generator of each
`Spin^c` structure, so no stabilisation map between them is zero.

## Main results

* `FloerTheory.StabilisationValue.nonempty_spinGenerators`: both diagrams have a generator of
  each structure.
* `FloerTheory.StabilisationValue.isStabilisationMap_ne_zero`: no stabilisation map is zero.
-/

open scoped Manifold ContDiff Polynomial Real
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.StabilisationValue

open StabilisationExample (base basePath baseSphere stabilisedBase straightening torusEmbed)

/-- The lower circle of the torus in `ℝ⁴` is the set `x₂ = -1 / √2`, `x₃ = 0` of the sphere. -/
theorem range_torusEmbed_lowerCircle (i : Fin 1) :
    range (torusEmbed ∘ TorusSphereMaps.lowerCircle i) = CliffordGradient.lowerPoints := by
  ext q
  rw [CliffordGradient.lowerPoints_coord_iff]
  constructor
  · rintro ⟨u, rfl⟩
    simp [TorusSphereMaps.lowerCircle, StabilisationExample.coe_torusEmbed, Circle.coe_exp,
      neg_div]
  · rintro ⟨h₂, h₃⟩
    have hq := Manifold.sum_sq_of_mem_sphere_fin_four q
    rw [h₂, h₃, neg_sq, div_pow, one_pow, Real.sq_sqrt zero_le_two] at hq
    obtain ⟨u, hre, him⟩ := CliffordGradient.exists_circle
      (a := (q : EuclideanSpace ℝ (Fin 4)) 0) (b := (q : EuclideanSpace ℝ (Fin 4)) 1) (by linarith)
    refine ⟨u, Subtype.ext (PiLp.ext fun k => ?_)⟩
    fin_cases k <;> simp [TorusSphereMaps.lowerCircle, StabilisationExample.coe_torusEmbed,
      Circle.coe_exp, hre, him, h₂, h₃, neg_div]

/-- The upper circle of the torus in `ℝ⁴` is the set `x₀ = -1 / √2`, `x₁ = 0` of the sphere. -/
theorem range_torusEmbed_upperCircle (i : Fin 1) :
    range (torusEmbed ∘ TorusSphereMaps.upperCircle i) = CliffordGradient.upperPoints := by
  ext q
  rw [CliffordGradient.upperPoints_coord_iff]
  constructor
  · rintro ⟨u, rfl⟩
    simp [TorusSphereMaps.upperCircle, StabilisationExample.coe_torusEmbed, Circle.coe_exp,
      neg_div]
  · rintro ⟨h₀, h₁⟩
    have hq := Manifold.sum_sq_of_mem_sphere_fin_four q
    rw [h₀, h₁, neg_sq, div_pow, one_pow, Real.sq_sqrt zero_le_two] at hq
    obtain ⟨u, hre, him⟩ := CliffordGradient.exists_circle
      (a := (q : EuclideanSpace ℝ (Fin 4)) 2) (b := (q : EuclideanSpace ℝ (Fin 4)) 3) (by linarith)
    refine ⟨u, Subtype.ext (PiLp.ext fun k => ?_)⟩
    fin_cases k <;> simp [TorusSphereMaps.upperCircle, StabilisationExample.coe_torusEmbed,
      Circle.coe_exp, hre, him, h₀, h₁, neg_div]

/-- The diagram of genus zero and its stabilisation both have a generator of each `Spin^c`
structure: `x` and `x × {c}` have the same structure. -/
theorem nonempty_spinGenerators (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    Nonempty (base.spinGenerators s) ∧ Nonempty (stabilisedBase.spinGenerators s) := by
  have hone : Subsingleton (Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :=
    SphereVectorField.subsingleton_vectorFieldClass
  constructor
  · rw [Subsingleton.elim s (Manifold.VectorFieldClass.mk _
      Manifold3.isRelativeVectorField_quatFrame_single)]
    exact SphereDiagram.spinGenerators_nonempty.to_subtype
  · let p : Fin 1 → AngleTorus := fun _ => AngleTorus.mk (Circle.exp π) (Circle.exp π)
    have hmem : SymmetricProductSpace.mk p ∈ torus (range ∘ TorusSphereMaps.lowerCircle) ∩
        torus (range ∘ TorusSphereMaps.upperCircle) :=
      ⟨⟨p, fun _ => ⟨Circle.exp π, rfl⟩, rfl⟩, ⟨p, fun _ => ⟨Circle.exp π, rfl⟩, rfl⟩⟩
    obtain ⟨t, ht⟩ := exists_isCarriedBy straightening s
    rw [hone.elim t s] at ht
    refine ⟨⟨⟨SymmetricProductSpace.mk p, hmem⟩, p, rfl, IsGeneratorSpinClass.image straightening
      (CliffordGradient.isGeneratorSpinClass_of_pos (α := fun i => torusEmbed ∘
        TorusSphereMaps.lowerCircle i) (β := fun i => torusEmbed ∘ TorusSphereMaps.upperCircle i)
        (z := torusEmbed (AngleTorus.mk 1 1)) (x := torusEmbed ∘ p)
        (range_torusEmbed_lowerCircle 0) (range_torusEmbed_upperCircle 0)
        ?_ ?_ ?_ ?_ ?_ ?_ s) ht⟩⟩
    · simp [StabilisationExample.coe_torusEmbed]
    · simp [StabilisationExample.coe_torusEmbed]
    · simp [StabilisationExample.coe_torusEmbed]
    · simp [StabilisationExample.coe_torusEmbed]
    · exact (range_torusEmbed_lowerCircle 0).subset ⟨Circle.exp π, rfl⟩
    · exact (range_torusEmbed_upperCircle 0).subset ⟨Circle.exp π, rfl⟩

/-- On the sphere no stabilisation map is zero. -/
theorem isStabilisationMap_ne_zero {K : StabilisationDatum base basePath} {ε : ℝ} {f : Flavour}
    {s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier} {J' : stabilisedBase.StructurePath}
    {m : base.homology basePath f (base.spinGenerators s) →ₗ[(ZMod 2)[X]]
      stabilisedBase.homology J' f (stabilisedBase.spinGenerators s)}
    (hm : IsStabilisationMap K ε f s stabilisedBase J' m) : m ≠ 0 := by
  obtain ⟨⟨x⟩, ⟨y⟩⟩ := nonempty_spinGenerators s
  exact isStabilisationMap_ne_zero_of_generators hm x y

end FloerTheory.StabilisationValue
