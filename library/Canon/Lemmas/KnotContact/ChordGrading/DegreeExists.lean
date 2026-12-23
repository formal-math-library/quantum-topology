/-
The Maslov index of transverse tangent planes of a projected conormal torus.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Degree
import Canon.Lemmas.KnotContact.ChordGrading.SpherePlanes

/-!
# The Maslov index of transverse planes of the sphere

Two tangent planes of a projected conormal torus at the ends of a nondegenerate chord are transverse
Lagrangian planes in the complexified tangent plane of the sphere, so they have a Maslov index.

## Main results

* `KnotContact.exists_hasMaslovDegree_spherePlane`.
-/

open EmbeddedKahler Module Set
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- The tangent space of a complex subspace at the origin is the subspace. -/
theorem tangent_submodule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (W : Submodule ℂ E) :
    W.restrictScalars ℝ = tangent (W : Set E) 0 := by
  refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 fun v hv => ?_)
  · refine Submodule.subset_span ?_
    have h : v - 0 ∈ tangentConeAt ℝ (W : Set E) 0 := mem_tangentConeAt_of_segment_subset
      ((W.restrictScalars ℝ).convex.segment_subset W.zero_mem hv)
    rwa [sub_zero] at h
  · obtain ⟨ι, l, hl, c, d, -, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
    refine W.closed_of_finiteDimensional.mem_of_tendsto hcd (hds.mono fun n hn => ?_)
    rw [zero_add] at hn
    exact (W.restrictScalars ℝ).smul_mem (c n) hn

variable {p T T' : Space} {κ κ' z l : ℝ}

/-- The products of the vectors of a plane with its tangent vector and its covector. -/
theorem inner_of_eq {b d : ℝ} {w : Space} (hT : ‖T‖ = 1) (hpT : ⟪p, T⟫ = 0)
    (hw : w = -(b * κ) • T + d • cross T p) : ⟪w, T⟫ = -(b * κ) ∧ ⟪w, p⟫ = 0 := by
  have h1 : ⟪T, cross T p⟫ = 0 ∧ ⟪p, cross T p⟫ = 0 := inner_self_cross T p
  have h2 : ⟪T, T⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hT, one_pow]
  rw [hw, real_inner_comm, inner_add_right, real_inner_comm, inner_add_left]
  simp only [real_inner_smul_left, real_inner_smul_right, h1, h2, real_inner_comm p T, hpT,
    real_inner_comm p (cross T p)]
  simp

/-- The two planes are transverse. -/
theorem inf_spherePlane (hT : ‖T‖ = 1) (hpT : ⟪p, T⟫ = 0) (hT' : ‖T'‖ = 1)
    (hpT' : ⟪p, T'⟫ = 0) (hl : 0 < l) (h : (1 - l * κ) * (1 + l * κ') - ⟪T, T'⟫ ^ 2 ≠ 0) :
    spherePlane p T' κ' (z + l) ⊓ spherePlane p T κ z = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun ζ hζ => ?_
  obtain ⟨b', w, ⟨d', hw'⟩, rfl⟩ := mem_spherePlane_iff.1 hζ.1
  obtain ⟨b, _, ⟨d, hw⟩, h1⟩ := mem_spherePlane_iff.1 hζ.2
  obtain ⟨rfl, h2⟩ := realVector_add_I_smul_inj.1 h1
  have h3 : l • w = b' • T' - b • T := by
    linear_combination (norm := module) -h2
  have e1 := (inner_of_eq hT hpT hw).1
  have e2 := (inner_of_eq hT' hpT' hw').1
  have e3 := congrArg (fun v => ⟪v, T⟫) h3
  have e4 := congrArg (fun v => ⟪v, T'⟫) h3
  simp only [inner_sub_left, real_inner_smul_left, e1, e2, real_inner_self_eq_norm_sq, hT, hT',
    real_inner_comm T T'] at e3 e4
  have hb : b = 0 := by
    have : b * ((1 - l * κ) * (1 + l * κ') - ⟪T, T'⟫ ^ 2) = 0 := by
      linear_combination (1 + l * κ') * e3 - ⟪T, T'⟫ * e4
    exact (mul_eq_zero.1 this).resolve_right h
  have hb' : b' = 0 := by
    have : b' * ((1 - l * κ) * (1 + l * κ') - ⟪T, T'⟫ ^ 2) = 0 := by
      linear_combination ⟪T, T'⟫ * e3 - (1 - l * κ) * e4
    exact (mul_eq_zero.1 this).resolve_right h
  rw [hb, hb', zero_smul, zero_smul, sub_zero] at h3
  obtain rfl := (smul_eq_zero.1 h3).resolve_left hl.ne'
  ext j
  simp [hb', realVector]

/-- The planes are Lagrangian. -/
theorem symplecticForm_spherePlane (hT : ‖T‖ = 1) (hpT : ⟪p, T⟫ = 0)
    {v w : EuclideanSpace ℂ (Fin 3)} (hv : v ∈ spherePlane p T κ z) (hw : w ∈ spherePlane p T κ z) :
    symplecticForm v w = 0 := by
  obtain ⟨b', w', ⟨d', h'⟩, rfl⟩ := mem_spherePlane_iff.1 hv
  obtain ⟨b, w, ⟨d, h⟩, rfl⟩ := mem_spherePlane_iff.1 hw
  have e1 : ⟪T, w⟫ = -(b * κ) := (real_inner_comm _ _).trans (inner_of_eq hT hpT h).1
  have e2 := (inner_of_eq hT hpT h').1
  simp only [symplecticForm, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_realVector]
  simp [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, e1, e2,
    hT]
  ring

/-- The planes lie in the complexified tangent plane of the sphere. -/
theorem spherePlane_le (hpT : ⟪p, T⟫ = 0) :
    spherePlane p T κ z ≤ (Submodule.span ℂ {realVector p})ᗮ.restrictScalars ℝ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
  fin_cases i
  · simp [sphereFrame, inner_smul_right, inner_realVector, hpT]
  · simp [sphereFrame, inner_smul_right, inner_realVector, (inner_self_cross T p).2]

/-- **The Maslov index of the planes at the ends of a nondegenerate chord exists.** -/
theorem exists_hasMaslovDegree_spherePlane (hp : ‖p‖ = 1) (hT : ‖T‖ = 1) (hpT : ⟪p, T⟫ = 0)
    (hT' : ‖T'‖ = 1) (hpT' : ⟪p, T'⟫ = 0) (hl : 0 < l)
    (h : (1 - l * κ) * (1 + l * κ') - ⟪T, T'⟫ ^ 2 ≠ 0) :
    ∃ k : ℤ, HasMaslovDegree {ζ : EuclideanSpace ℂ (Fin 3) | ∑ j, (p j : ℂ) * ζ j = 0} 0
      (spherePlane p T' κ' (z + l)) (spherePhase κ' (z + l)) (spherePlane p T κ z)
      (spherePhase κ z) k := by
  have hW : {ζ : EuclideanSpace ℂ (Fin 3) | ∑ j, (p j : ℂ) * ζ j = 0} =
      (Submodule.span ℂ {realVector p})ᗮ := by
    ext ζ
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [realVector, PiLp.inner_apply, mul_comm]
  rw [hW]
  have hY := tangent_submodule (Submodule.span ℂ {realVector p})ᗮ
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  exact FurtherTheory.SymplecticKhovanov.exists_hasMaslovDegree
    (Submodule.finrank_orthogonal_span_singleton (realVector_ne_zero hp)) hY
    (hY ▸ spherePlane_le hpT') (hY ▸ spherePlane_le hpT)
    (fun v hv w hw => symplecticForm_spherePlane hT' hpT' hv hw)
    (fun v hv w hw => symplecticForm_spherePlane hT hpT hv hw)
    (inf_spherePlane hT hpT hT' hpT' hl h) (hasSquaredPhase_spherePlane hp hT' hpT' _ _)
    (hasSquaredPhase_spherePlane hp hT hpT _ _)

end KnotContact

end
