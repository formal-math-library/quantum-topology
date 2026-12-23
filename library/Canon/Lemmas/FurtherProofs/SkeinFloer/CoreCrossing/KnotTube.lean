/-
The tube of a knot in the coordinates of `ℝ³`.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.Defs
import Canon.Lemmas.Skein.MeridianOperator.TubeCollar
import Canon.Lemmas.Skein.SurgeryFilling.Data

/-!
# The tube of a knot in the coordinates of `ℝ³`

A tube `N` of a knot in a three-manifold `M` is a tube in the coordinates of `ℝ³`, with the knot as
its core.  The reflection of the second normal coordinate does not change the core crossings of a
tube.

## Main definitions and results

* `FurtherProofs.SkeinFloer.knotTube N`: the tube in the coordinates of `ℝ³`.
* `FurtherProofs.SkeinFloer.isLatticeCover_knotTube`: it is a lattice cover.
* `FurtherProofs.SkeinFloer.tubeCircle_knotTube`: its core is the knot.
* `FurtherProofs.SkeinFloer.IsCoreCrossing.of_comp_normalReflection`: the reflection keeps the
  core crossings.
-/

open Set Function Metric TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Knot.Link (𝓡 3) M 1}

/-- The tube of a knot in the coordinates of `ℝ³`: the first coordinate runs once along the knot
in the unit of length, the other two are the normal coordinates. -/
def knotTube (N : Knot.Tube L) (p : EuclideanSpace ℝ (Fin 3)) : M :=
  N 0 (2 * Real.pi * p 0, ⟨p 1, p 2⟩)

/-- The coordinates of a tube of a knot as a linear map of the coordinates of `ℝ³`. -/
def knotTubeCoord : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ :=
  ((2 * Real.pi) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))))

/-- The values of the coordinates. -/
theorem knotTubeCoord_apply (p : EuclideanSpace ℝ (Fin 3)) :
    knotTubeCoord p = (2 * Real.pi * p 0, ⟨p 1, p 2⟩) := by
  refine Prod.ext ?_ ?_
  · simp [knotTubeCoord]
  · apply Complex.ext <;> simp [knotTubeCoord]

/-- The coordinates determine the point. -/
theorem injective_knotTubeCoord : Injective knotTubeCoord := by
  intro p q h
  rw [knotTubeCoord_apply, knotTubeCoord_apply] at h
  obtain ⟨h0, h1⟩ := Prod.mk.inj h
  ext j
  fin_cases j
  · exact mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) h0
  · exact congrArg Complex.re h1
  · exact congrArg Complex.im h1

/-- The tube of a knot is a lattice cover in the coordinates of `ℝ³`. -/
theorem isLatticeCover_knotTube (N : Knot.Tube L) :
    IsLatticeCover (𝓡 3) (knotTube N) tubeLattice := by
  have hN : knotTube N = N 0 ∘ knotTubeCoord := funext fun p => by
    rw [comp_apply, knotTubeCoord_apply]
    rfl
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨?_, fun x => ?_, fun _ => BoundarylessManifold.isInteriorPoint, fun x y => ?_⟩
  · rw [hN]
    exact (N.contMDiff_self 0).comp knotTubeCoord.contDiff.contMDiff
  · rw [hN, mfderiv_comp x ((N.contMDiff_self 0).mdifferentiableAt (by simp))
      (knotTubeCoord.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp)), mfderiv_eq_fderiv,
      knotTubeCoord.fderiv]
    exact (N.mfderiv_self_injective 0 _).comp injective_knotTubeCoord
  · constructor
    · intro h
      obtain ⟨-, hw, k, hk⟩ := N.injective h
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩
      ext j
      fin_cases j
      · have : x 0 - y 0 = k := mul_left_cancel₀ hpi (by linear_combination hk)
        simp [this]
      · simpa using (sub_eq_zero.2 (congrArg Complex.re hw)).symm
      · simpa using (sub_eq_zero.2 (congrArg Complex.im hw)).symm
    · intro h
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
      have e0 : x 0 = y 0 + k := by
        have := congrFun (congrArg WithLp.ofLp hk) 0
        simp only [PiLp.smul_apply, PiLp.sub_apply] at this
        simp at this
        linarith
      have e1 : x 1 = y 1 := by
        have := congrFun (congrArg WithLp.ofLp hk) 1
        simp only [PiLp.smul_apply, PiLp.sub_apply] at this
        simp at this
        linarith
      have e2 : x 2 = y 2 := by
        have := congrFun (congrArg WithLp.ofLp hk) 2
        simp only [PiLp.smul_apply, PiLp.sub_apply] at this
        simp at this
        linarith
      rw [knotTube, knotTube, e0, e1, e2, mul_add, mul_comm (2 * Real.pi) (k : ℝ),
        N.apply_add_int_mul]

/-- The core of the tube of a knot is the knot. -/
theorem tubeCircle_knotTube (N : Knot.Tube L) : tubeCircle (knotTube N) 0 = L.carrier := by
  ext x
  constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact (N.apply_mem_carrier_iff 0 _ _).2 (Complex.ext hp1 hp2)
  · intro hx
    obtain ⟨s, rfl⟩ := N.carrier_eq_range_core ▸ hx
    refine ⟨!₂[s, 0, 0], ⟨by simp, by simp⟩, ?_⟩
    simp only [knotTube]
    rfl

section Reflection

variable {π : EuclideanSpace ℝ (Fin 3) → M}

/-- The reflection of the second normal coordinate. -/
def normalReflection : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Submodule.span ℝ {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))})ᗮ.reflection

/-- The reflection changes the sign of the last coordinate. -/
theorem normalReflection_apply (p : EuclideanSpace ℝ (Fin 3)) :
    normalReflection p = !₂[p 0, p 1, -p 2] := by
  rw [normalReflection, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  ext j
  fin_cases j <;> simp [EuclideanSpace.inner_single_left, two_mul]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A set of points of `ℝ³` which the reflection maps into itself has the same image under a map
and the reflected map. -/
theorem image_comp_normalReflection {S : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ p ∈ S, normalReflection p ∈ S) : (π ∘ normalReflection) '' S = π '' S := by
  rw [image_comp]
  congr 1
  refine Subset.antisymm (image_subset_iff.2 h) fun p hp => ⟨normalReflection p, h p hp, ?_⟩
  exact Submodule.reflection_reflection _ p

/-- A band which runs along a strip of the reflected tube runs along the strip of the tube in the
opposite direction. -/
theorem RunsAlongDent.of_comp_normalReflection {t w e a : ℝ} {S : Set M}
    (h : RunsAlongDent (𝓡 3) (π ∘ normalReflection) t w e a S) :
    RunsAlongDent (𝓡 3) π t w e a S := by
  obtain ⟨n, b, i, Y, J, σ₁, σ₂, hb, hS, h1, h2, hJ, hσJ, hY, hY', him, hval⟩ := h
  refine ⟨n, b, i, fun τ => -Y τ, J, σ₁, σ₂, hb, hS, h1, h2, hJ, hσJ, hY.neg, fun τ hτ => ?_, ?_,
    fun τ hτ s hs => ?_⟩
  · rw [deriv.fun_neg]
    exact neg_ne_zero.2 (hY' τ hτ)
  · have h3 : (fun τ => -Y τ) '' Icc σ₁ σ₂ = Neg.neg '' (Y '' Icc σ₁ σ₂) := (image_image _ _ _).symm
    rw [h3, him, image_neg_eq_neg, neg_Icc, neg_neg]
  · rw [hval τ hτ s hs, comp_apply, normalReflection_apply]
    simp [neg_div, hill_neg]

/-- The core crossings of the reflected tube are core crossings of the tube. -/
theorem IsCoreCrossing.of_comp_normalReflection {S₁ S₂ : Set M}
    (h : IsCoreCrossing (𝓡 3) (π ∘ normalReflection) S₁ S₂) : IsCoreCrossing (𝓡 3) π S₁ S₂ := by
  have h1 : ∀ r, squareTube (π ∘ normalReflection) r = squareTube π r := fun r =>
    image_comp_normalReflection fun p hp => by
      rw [normalReflection_apply]
      exact ⟨by simpa using hp.1, by simpa using hp.2⟩
  have h2 : ∀ t w e a, (π ∘ normalReflection) '' dentStrip t w e a = π '' dentStrip t w e a :=
    fun t w e a => image_comp_normalReflection fun p hp => by
      rw [normalReflection_apply]
      refine ⟨by simpa using hp.1, ?_, by simpa using hp.2.2⟩
      simpa [neg_div, hill_neg] using hp.2.1
  obtain ⟨t, w, e, he, he', hw, hw', h3, h4, h5, h6⟩ := h
  rw [h1] at h3 h4 h5
  rw [h2] at h4 h5
  exact ⟨t, w, e, he, he', hw, hw', h3, h4, h5, h6.of_comp_normalReflection⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The reflection does not change the core of a tube. -/
theorem tubeCircle_comp_normalReflection (r : ℝ) :
    tubeCircle (π ∘ normalReflection) r = tubeCircle π r :=
  image_comp_normalReflection fun p hp => by
    rw [normalReflection_apply]
    exact ⟨by simpa using hp.1, by simpa using hp.2⟩

/-- The reflected tube is a lattice cover. -/
theorem isLatticeCover_comp_normalReflection (hπ : IsLatticeCover (𝓡 3) π tubeLattice) :
    IsLatticeCover (𝓡 3) (π ∘ normalReflection) tubeLattice := by
  have hρ : ContDiff ℝ ∞ normalReflection := normalReflection.toContinuousLinearEquiv.contDiff
  have h0 : normalReflection (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
    rw [normalReflection_apply]
    ext j
    fin_cases j <;> simp
  refine ⟨hπ.1.comp hρ.contMDiff, fun x => ?_, fun _ => BoundarylessManifold.isInteriorPoint,
    fun x y => ?_⟩
  · rw [mfderiv_comp x (hπ.1.mdifferentiableAt (by simp))
      (hρ.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    refine (hπ.2.1 _).comp ?_
    have h1 : fderiv ℝ normalReflection x =
        normalReflection.toContinuousLinearEquiv.toContinuousLinearMap :=
      normalReflection.toContinuousLinearEquiv.toContinuousLinearMap.fderiv
    rw [h1]
    exact normalReflection.injective
  · rw [comp_apply, comp_apply, hπ.2.2.2, ← map_sub]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, normalReflection.injective ?_⟩
      rw [map_zsmul, h0, hk]
    · intro h
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩
      rw [← hk, map_zsmul, h0]

end Reflection

end FurtherProofs.SkeinFloer
