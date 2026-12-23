/-
Floer data of two circles in the plane without a point.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.SignedFloer
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty
import Canon.Lemmas.FurtherNotions.KahlerFloer.Cylinder.Lagrangian
import Canon.Lemmas.FurtherNotions.KahlerFloer.HamiltonianField
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Constant
import Canon.Lemmas.FurtherProofs.SeidelSmith.RegularPathExists
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CommonFrames

/-!
# Floer data of two circles of the cylinder

The circles with the centres `-1` and `1` through `i` and `-i` are transverse, so they have Floer
data without an isotopy.  Their tangent lines have frames, so there are systems of orientations.

## Main definitions and results

* `FurtherNotions.KahlerFloer.Cylinder.data`: the data.
* `FurtherNotions.KahlerFloer.Cylinder.nonempty_coherentOrientation`: systems of orientations.
-/

open Complex Set EmbeddedKahler HeegaardFloer
open FurtherNotions.KahlerFloer.Lens (normSq_sub)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KahlerFloer.Cylinder

/-- The circles have regular paths of almost complex structures. -/
theorem exists_isRegularPath :
    ∃ J, IsRegularPath (d := 1) embedding J (lagrangian (-1)) (lagrangian 1) :=
  SeidelSmith.exists_isRegularPath isKahlerEmbedding_embedding
    (isGradedLagrangian_lagrangian (.inr rfl)) (isGradedLagrangian_lagrangian (.inl rfl))
    (isCompact_lagrangian (.inr rfl)) (isCompact_lagrangian (.inl rfl)) tangent_inf_tangent

/-- A regular path of almost complex structures. -/
def path : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) plane := exists_isRegularPath.choose

/-- Floer data of the circles with the centres `-1` and `1`, for an isotopy that rests. -/
def data : FloerData (range embedding) volume (lagrangian (-1)) (grading (-1)) (lagrangian 1)
    (grading 1) where
  M := plane
  ι := embedding
  isKahlerEmbedding := isKahlerEmbedding_embedding
  range_eq := rfl
  isVolumeFormOn := isVolumeFormOn_volume
  isGradedLagrangian_fst := isGradedLagrangian_lagrangian (.inr rfl)
  isGradedLagrangian_snd := isGradedLagrangian_lagrangian (.inl rfl)
  isCompact_fst := isCompact_lagrangian (.inr rfl)
  isCompact_snd := isCompact_lagrangian (.inl rfl)
  hamiltonian _ _ := 0
  flow _ y := y
  isHamiltonianFlow := SeidelSmith.isHamiltonianFlow_id
    (isSymplecticSubmanifold_range isKahlerEmbedding_embedding)
  grading y _ := grading 1 y
  continuousOn_grading := (isGradedLagrangian_lagrangian (.inl rfl)).2.2.2.2.1.comp continuousOn_fst
    fun _ h => h.1
  grading_zero _ _ := rfl
  hasSquaredPhase y hy _ _ := by
    simpa using (isGradedLagrangian_lagrangian (.inl rfl)).2.2.2.2.2 y hy
  J := path
  isRegularPath := by
    rw [image_id']
    exact exists_isRegularPath.choose_spec

/-- The circles are the traces of their images. -/
theorem preimage_lagrangian (σ : ℝ) : embedding ⁻¹' lagrangian σ = circle σ :=
  preimage_image_eq _ isKahlerEmbedding_embedding.1.isEmbedding.injective

theorem firstSet_data : data.firstSet = circle (-1) := preimage_lagrangian _

theorem secondSet_data : data.secondSet = circle 1 :=
  (congrArg (embedding ⁻¹' ·) (image_id' _)).trans (preimage_lagrangian _)

/-- The circles are transverse, as subsets of the plane. -/
theorem isStraightPair_circles : SeidelSmith.IsStraightPair (d := 1) (circle (-1)) (circle 1) := by
  have h := SeidelSmith.isStraightPair_preimage isKahlerEmbedding_embedding
    (isSubmanifold_lagrangian (σ := -1) (.inr rfl)) (isSubmanifold_lagrangian (σ := 1) (.inl rfl))
    (image_subset_range _ _) (image_subset_range _ _) tangent_inf_tangent
  rwa [preimage_lagrangian, preimage_lagrangian] at h

/-- The path is tamed. -/
theorem isTamedPath_path :
    FloerAnalysis.Orientation.IsTamedPath (d := 1) (circle (-1)) (circle 1) path := by
  have h := SeidelSmith.isTamedPath_of_isFloerPath isKahlerEmbedding_embedding
    exists_isRegularPath.choose_spec.1 (isGradedLagrangian_lagrangian (σ := -1) (.inr rfl)).2.2.1
    (isGradedLagrangian_lagrangian (σ := 1) (.inl rfl)).2.2.1
  rwa [preimage_lagrangian, preimage_lagrangian] at h

/-! ### Orientations -/

/-- The tangent vectors of the circles. -/
theorem mem_tangentVectors_circle {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ζ : plane} (hζ : ζ ∈ circle σ)
    (v : Fin 1 → ℂ) : v ∈ tangentVectors (d := 1) (circle σ) ζ ↔
      ∃ r : ℝ, I * (ζ.1 0 - σ) * r = v 0 := by
  have hL := isSubmanifold_lagrangian hσ
  have key : v ∈ tangentVectors (d := 1) (circle σ) ζ ↔
      differentialAt embedding ζ v ∈ tangent (lagrangian σ) (embedding ζ) := by
    rw [← preimage_lagrangian]
    exact ⟨SeidelSmith.differentialAt_mem_tangent isKahlerEmbedding_embedding,
      SeidelSmith.mem_tangentVectors_of_differentialAt_mem isKahlerEmbedding_embedding hL
        (image_subset_range _ _) (mem_image_of_mem _ hζ)⟩
  rw [key, differentialAt_embedding, tangent_lagrangian hσ hζ, Submodule.mem_span_singleton]
  refine exists_congr fun r => ?_
  rw [← Complex.coe_smul, smul_smul, smul_left_inj (velocity_ne_zero _), mul_comm]

/-- The frame of the tangent line of the circle with the centre `σ`. -/
def frame (σ : ℝ) (ζ : plane) : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ) :=
  (I * (ζ.1 0 - σ)) • ContinuousLinearMap.id ℂ _

theorem isTangentFrame_frame {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    SeidelSmith.IsTangentFrame (d := 1) (circle σ) (frame σ) where
  bijective ζ hζ := by
    have h : I * (ζ.1 0 - σ) ≠ 0 := mul_ne_zero I_ne_zero fun h => by
      have := normSq_sub hζ
      simp [h] at this
    exact ⟨smul_right_injective _ h, fun v => ⟨(I * (ζ.1 0 - σ))⁻¹ • v, smul_inv_smul₀ h v⟩⟩
  image ζ hζ := by
    ext v
    rw [mem_tangentVectors_circle hσ hζ]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(w 0).re, congrArg (I * (ζ.1 0 - σ) * ·) (Complex.ext rfl (hw 0).symm)⟩
    · rintro ⟨r, hr⟩
      exact ⟨fun _ => r, fun _ => Complex.ofReal_im r, funext fun k => by
        rw [Subsingleton.elim k 0, ← hr]
        rfl⟩
  extendsLocally ζ _ := by
    refine ⟨univ, isOpen_univ, mem_univ _,
      by simp [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq],
      fun y => (I * (y 0 - σ)) • ContinuousLinearMap.id ℝ (Fin 1 → ℂ), ?_, fun z _ => ?_⟩
    · exact ((contDiff_const.mul ((contDiff_apply ℝ ℂ 0).sub contDiff_const)).smul
        contDiff_const).contDiffOn
    · have h : FloerAnalysis.Orientation.chartDeriv (d := 1) ζ z = ContinuousLinearMap.id ℝ _ :=
        FarFloer.Sutured.mfderiv_opens_val _ z
      rw [h]
      rfl

/-- The circles have finitely many common points. -/
theorem finite_inter : (circle (-1) ∩ circle 1).Finite := by
  refine (({I, -I} : Set ℂ).toFinite.preimage (f := coordinate) fun ζ _ ζ' _ h => ?_).subset
    fun ζ hζ => ?_
  · exact Subtype.ext (funext fun k => Subsingleton.elim 0 k ▸ h)
  · have h : (ζ.1 0 - I) * (ζ.1 0 + I) = 0 := by linear_combination sq_of_mem_inter hζ - I_sq
    exact (mul_eq_zero.1 h).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left

/-- **The circles have coherent orientations.** -/
theorem nonempty_coherentOrientation :
    Nonempty (CoherentOrientation (d := 1) {path} (circle (-1)) (circle 1)) := by
  obtain ⟨F, hF⟩ := SeidelSmith.exists_framedTori_of_isTangentFrame one_pos
    (isTangentFrame_frame (.inr rfl)) (isTangentFrame_frame (.inl rfl)) finite_inter fun x hx =>
      isStraightPair_circles.exists_isEndBasis isTamedPath_path hx
  exact FloerAnalysis.Orientation.nonempty_coherentOrientation hF fun _ hJ => hJ ▸ isTamedPath_path

end FurtherNotions.KahlerFloer.Cylinder
