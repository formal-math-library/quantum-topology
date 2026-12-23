/-
Wess–Zumino–Witten lines of the two-sphere for the unit quaternions.
-/
import Canon.ChernSimons.Classical.Field
import Canon.FurtherTheory.WessZuminoWitten
import Canon.Lemmas.FurtherTheory.ChernSimons.LatitudeForms
import Canon.Lemmas.Gauge.TrivialisedProduct

/-!
# The lines of the two-sphere for `SU(2)`

For the form of level `k` of the group `SU(2)` of unit quaternions the lagrangian
`-⅙ ⟨θ ∧ [θ ∧ θ]⟩` is `k` times a form with integral periods, and the values of an element of a
Wess–Zumino–Witten line of the two-sphere at two latitude spheres differ by an explicit phase.

## Main results

* `FurtherTheory.UnitQuaternion.form_levelForm`: the lagrangian.
* `FurtherTheory.UnitQuaternion.apply_latitudeMap`: the values at latitude spheres.
* `FurtherTheory.UnitQuaternion.sphereField`: the product field of a group on the two-sphere.
-/

open Bundle Manifold LieGroup Metric Quaternion ChernSimons
open FurtherTheory.WessZuminoWitten
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheory.UnitQuaternion

attribute [local instance] fact_finrank_eq_three_add_one lieGroup_infty_unitSphere

/-- The lagrangian of the form of level `k`. -/
theorem form_levelForm (k : ℝ) :
    WessZuminoWitten.form (levelForm k) = k • unitTrace.wessZuminoThreeForm := by
  rw [WessZuminoWitten.form, wessZuminoThreeForm_levelForm, smul_smul]
  congr 1
  field_simp

/-- The lagrangian of level one has integral periods. -/
theorem hasIntegralPeriods_levelForm_one :
    Fact (HasIntegralPeriods (𝓡 3) (WessZuminoWitten.form (levelForm 1))) :=
  ⟨by rw [form_levelForm, one_smul]; exact hasIntegralPeriods_unitTrace⟩

/-- The values of an element of the Wess–Zumino–Witten line of the two-sphere at latitude
spheres. -/
theorem apply_latitudeMap {S : Type} {i : S → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {γ : S → sphere (0 : ℍ[ℝ]) 1} {k : ℝ} (κ : line (levelForm k) (sphereOrientation 2) i γ)
    {Γ₀ Γ₁ : Extension (𝓡 3) (𝓡 2) i γ} {a b : ℝ} (h₀ : Γ₀.1 = latitudeMap a)
    (h₁ : Γ₁.1 = latitudeMap b) :
    κ.1 Γ₁ = phase (k * ((b - Real.sin b * Real.cos b) / π - (a - Real.sin a * Real.cos a) / π)) *
      κ.1 Γ₀ := by
  obtain ⟨Γ₀, h₀s, h₀γ⟩ := Γ₀
  obtain ⟨Γ₁, h₁s, h₁γ⟩ := Γ₁
  subst h₀ h₁
  refine (κ.2 ⟨latitudeMap a, h₀s, h₀γ⟩ _ ⟨sphereCycle, isFundamentalCycle_sphereCycle⟩
    (Finsupp.single (latitudeBall a) 1 - Finsupp.single (latitudeBall b) 1) ?_).trans ?_
  · rw [map_sub, chainBoundary_latitudeBall, chainBoundary_latitudeBall]
  · rw [form_levelForm, chainIntegral_const_smul, map_sub, chainIntegral_latitudeBall,
      chainIntegral_latitudeBall, neg_sub_neg]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]

open TrivialisedFields in
/-- The product field of a Lie group on the two-sphere. -/
@[reducible] def sphereField : SurfaceField I G where
  surface :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
      orientation := sphereOrientation 2 }
  EQ := EuclideanSpace ℝ (Fin 2) × E
  HQ := ModelProd (EuclideanSpace ℝ (Fin 2)) H
  IQ := (𝓡 2).prod I
  bundle := product G _
  isSmooth := isSmooth_product I G (𝓡 2)
  connection := TrivialisedFields.form I (𝓡 2) fun _ => (1 : G)
  isConnection := isConnection_form I (𝓡 2) contMDiff_const

end FurtherTheory.UnitQuaternion
