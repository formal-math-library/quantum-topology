/-
The Thom isomorphism of the tautological bundle of rank two over the Riemann sphere.
-/
import Canon.Lemmas.FoundationalLemmas.Thom.FibreRestriction
import Canon.Lemmas.RelativeCohomology.EuclideanFree
import Canon.Lemmas.RelativeCohomology.SphereLineBundle
import Canon.Lemmas.RelativeCohomology.ThomMap

/-!
# The Thom isomorphism of the tautological bundle over the Riemann sphere

The tautological complex line bundle over the Riemann sphere is a real plane bundle which is not
trivial.  Modulo 2 the restriction of `H²(E, E₀)` to the fibre over `0` is bijective, and a class
which is not zero on this fibre is not zero on any, as every point is joined to `0`, or to `1`,
inside one of the two charts.  So the bundle has exactly one fundamental cohomology class and
has a Thom isomorphism in every degree, bijective in degree `0`.

## Main results

* `FoundationalLemmas.Thom.existsUnique_isModTwoFundamentalClass_sphereLine`
* `FoundationalLemmas.Thom.exists_isModTwoThomMap_sphereLine`
* `FoundationalLemmas.Thom.bijective_of_isModTwoThomMap_sphereLine`
-/

open AlgebraicTopology AlgebraicTopology.relativeCohomology Bundle OnePoint

namespace FoundationalLemmas.Thom

/-- Modulo 2 restriction to the fibre over `0` is bijective in degree two. -/
theorem bijective_map_fiberInclusion_origin :
    Function.Bijective (map (ZMod 2) (ZMod 2) 2
      (fiberInclusion ℂ sphereLine.Fiber ((0 : ℂ) : OnePoint ℂ))
      (mapsTo_fiberInclusion ℂ sphereLine.Fiber _)) := by
  refine bijective_map_fiber_of_two_charts (ZMod 2) isOpen_deletedSpace_sphereLine
    sphereLineChartZero sphereLineChartOne
    (isOpenEmbedding_sphereLineChart 0 ⟨_, OnePoint.continuous_coe⟩ (fun z => Set.mem_range_self z)
      OnePoint.isOpenEmbedding_coe)
    (isOpenEmbedding_sphereLineChart 1 ⟨_, continuous_sphereSecondPoint⟩
      (fun y => (sphereSecondPoint_mem y).1) isOpenEmbedding_sphereSecondPoint)
    (Set.eq_univ_of_forall ?_) preimage_deletedSpace_chartZero ?_ _
    (fun v => (sphereLineChartZero_apply 0 v).symm) _
  · rintro ⟨x, v⟩
    cases x using OnePoint.rec with
    | infty => exact .inr ⟨(0, v), sphereLineChartOne_apply_zero v⟩
    | coe z => exact .inl ⟨(z, v), sphereLineChartZero_apply z v⟩
  · refine Set.ext fun p => ?_
    obtain ⟨y, w⟩ := p
    constructor
    · intro h h0
      obtain ⟨rfl, rfl⟩ : y = 0 ∧ w = 0 := Prod.mk.inj h0
      rw [Set.mem_preimage, sphereLineChartOne_apply_zero] at h
      rcases h with ⟨q, hq⟩ | h
      · rw [sphereLineChartZero_apply] at hq
        exact coe_ne_infty _ (congrArg TotalSpace.proj hq)
      · exact h rfl
    · intro h
      rw [Set.mem_preimage]
      rcases eq_or_ne y 0 with rfl | hy
      · rw [sphereLineChartOne_apply_zero]
        exact .inr fun h0 => h (Prod.ext rfl h0)
      · rw [sphereLineChartOne_apply hy]
        exact .inl ⟨(y⁻¹, y * w), sphereLineChartZero_apply _ _⟩

/-- Any two fibres see the same classes as zero. -/
theorem map_fiberInclusion_sphereLine_eq_zero_iff (b : OnePoint ℂ)
    (u : relativeCohomology (ZMod 2) (TotalSpace ℂ sphereLine.Fiber) (ZMod 2)
      (deletedSpace ℂ sphereLine.Fiber) 2) :
    (map (ZMod 2) (ZMod 2) 2 (fiberInclusion ℂ sphereLine.Fiber b)
      (mapsTo_fiberInclusion ℂ sphereLine.Fiber b) u :
        relativeCohomology (ZMod 2) ℂ (ZMod 2) ({0}ᶜ : Set ℂ) 2) = 0 ↔
      (map (ZMod 2) (ZMod 2) 2 (fiberInclusion ℂ sphereLine.Fiber ((0 : ℂ) : OnePoint ℂ))
        (mapsTo_fiberInclusion ℂ sphereLine.Fiber _) u :
          relativeCohomology (ZMod 2) ℂ (ZMod 2) ({0}ᶜ : Set ℂ) 2) = 0 := by
  have finite : ∀ z : ℂ, _ := fun z =>
    map_fiberInclusion_eq_zero_iff_of_path (ZMod 2) (ZMod 2) (sphereLine.localTriv 0)
      ((PathConnectedSpace.somePath z 0).map OnePoint.continuous_coe)
      (fun t => Set.mem_range_self _) 2 u
  cases b using OnePoint.rec with
  | coe z => exact finite z
  | infty =>
    have h1 : sphereSecondPoint 1 = ((1 : ℂ) : OnePoint ℂ) := by simp [sphereSecondPoint]
    have h0 : sphereSecondPoint 0 = ∞ := if_pos rfl
    exact (map_fiberInclusion_eq_zero_iff_of_path (ZMod 2) (ZMod 2) (sphereLine.localTriv 1)
      (((PathConnectedSpace.somePath (0 : ℂ) 1).map continuous_sphereSecondPoint).cast
        h0.symm h1.symm)
      (fun t => (sphereSecondPoint_mem _).1) 2 u).trans (finite 1)

/-- `H²(ℂ, ℂ ∖ 0; ℤ/2)` has exactly one class other than zero. -/
theorem existsUnique_ne_zero_complex :
    ∃! c : relativeCohomology (ZMod 2) ℂ (ZMod 2) ({0}ᶜ : Set ℂ) 2, c ≠ 0 := by
  let L : ℂ ≃L[ℝ] (Fin 2 → ℝ) := Complex.basisOneI.equivFunL
  let f : C(ℂ, Fin 2 → ℝ) := ⟨L, L.continuous⟩
  let g : C(Fin 2 → ℝ, ℂ) := ⟨L.symm, L.symm.continuous⟩
  have hf : Set.MapsTo f ({0}ᶜ : Set ℂ) ({0}ᶜ : Set (Fin 2 → ℝ)) :=
    fun _ hv => (map_ne_zero_iff _ L.injective).2 hv
  have hg : Set.MapsTo g ({0}ᶜ : Set (Fin 2 → ℝ)) ({0}ᶜ : Set ℂ) :=
    fun _ hv => (map_ne_zero_iff _ L.symm.injective).2 hv
  have hbij := bijective_map_of_inverse (ZMod 2) (ZMod 2) 2 f g hf hg
    (ContinuousMap.ext L.symm_apply_apply) (ContinuousMap.ext L.apply_symm_apply)
  refine ⟨map (ZMod 2) (ZMod 2) 2 f hf (euclideanGenerator (ZMod 2) 2),
    (map_ne_zero_iff _ hbij.1).2 (euclideanGenerator_ne_zero (ZMod 2) 2), fun c hc => ?_⟩
  obtain ⟨d, rfl⟩ := hbij.2 c
  obtain ⟨r, rfl, -⟩ := existsUnique_eq_smul_euclideanGenerator (ZMod 2) 2 d
  rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
  · exact absurd (by simp) hc
  · rw [one_smul]

/-- A class is fundamental exactly when it is not zero on the fibre over `0`. -/
theorem isModTwoFundamentalClass_sphereLine_iff
    (v : relativeCohomology (ZMod 2) (TotalSpace ℂ sphereLine.Fiber) (ZMod 2)
      (deletedSpace ℂ sphereLine.Fiber) 2) :
    IsModTwoFundamentalClass 2 ℂ sphereLine.Fiber v ↔
      (map (ZMod 2) (ZMod 2) 2 (fiberInclusion ℂ sphereLine.Fiber ((0 : ℂ) : OnePoint ℂ))
        (mapsTo_fiberInclusion ℂ sphereLine.Fiber _) v :
          relativeCohomology (ZMod 2) ℂ (ZMod 2) ({0}ᶜ : Set ℂ) 2) ≠ 0 :=
  ⟨fun h => h _, fun h b => mt (map_fiberInclusion_sphereLine_eq_zero_iff b v).1 h⟩

/-- **A twisted plane bundle.**  There is exactly one fundamental cohomology class. -/
theorem existsUnique_isModTwoFundamentalClass_sphereLine :
    ∃! u, IsModTwoFundamentalClass 2 ℂ sphereLine.Fiber u := by
  obtain ⟨c, hc, huniq⟩ := existsUnique_ne_zero_complex
  obtain ⟨u, rfl⟩ := bijective_map_fiberInclusion_origin.2 c
  exact ⟨u, (isModTwoFundamentalClass_sphereLine_iff u).2 hc, fun v hv =>
    bijective_map_fiberInclusion_origin.1
      (huniq _ ((isModTwoFundamentalClass_sphereLine_iff v).1 hv))⟩

/-- **A twisted plane bundle.**  In every degree some map is the Thom isomorphism. -/
theorem exists_isModTwoThomMap_sphereLine (k : ℕ) :
    ∃ φ, IsModTwoThomMap 2 ℂ sphereLine.Fiber k φ := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_isModTwoFundamentalClass_sphereLine
  exact ⟨_, inferInstance, Complex.finrank_real_complex, u, hu, huniq, rfl⟩

/-- **A twisted plane bundle.**  The Thom isomorphism `H⁰(S²) → H²(E, E₀)` is bijective. -/
theorem bijective_of_isModTwoThomMap_sphereLine
    {φ : relativeCohomology (ZMod 2) (OnePoint ℂ) (ZMod 2) ∅ 0 →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace ℂ sphereLine.Fiber) (ZMod 2)
        (deletedSpace ℂ sphereLine.Fiber) (0 + 2)}
    (h : IsModTwoThomMap 2 ℂ sphereLine.Fiber 0 φ) : Function.Bijective φ := by
  obtain ⟨-, -, u, hu, -, rfl⟩ := h
  refine ⟨injective_modTwoCupMap_zero 2 _ _ hu, fun c => ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, map_zero _⟩
  refine ⟨unitClass (ZMod 2) rfl, ?_⟩
  rw [modTwoCupMap_zero_unitClass, steenrodSq_zero]
  refine bijective_map_fiberInclusion_origin.1 (existsUnique_ne_zero_complex.unique
    ((isModTwoFundamentalClass_sphereLine_iff u).1 hu) ?_)
  exact fun h0 => hc (bijective_map_fiberInclusion_origin.1 (h0.trans (map_zero _).symm))

end FoundationalLemmas.Thom
