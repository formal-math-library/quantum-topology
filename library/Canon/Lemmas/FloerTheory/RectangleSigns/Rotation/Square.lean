/-
The square of operators spanned by scaling and rotation.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Law
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.ChangedPath
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.GaugeSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.OverTriangle
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedBack
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedGauge

/-!
# The square spanned by scaling and rotation

Scaling to `i` and rotating commute up to a segment of potentials.  The operators of the square
so spanned are realised Fredholm maps that vary continuously.

## Main definitions

* `FloerTheory.RectangleSigns.rotationHomotopy`: the square of representatives.

## Main results

* `FloerTheory.RectangleSigns.isTriangleFredholmFamily_rotationHomotopy`: the continuity.
-/

open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open FloerAnalysis (cornerCoord EndomorphismFamily TriangleClass)
open FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip IsOverTriangle triangleOperator frameStructure
  triangleSections triangleTargets triangleForms scaleBy)
open ContinuousLinearMap (IsFredholm)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The representatives joining the rotation of the scaled representative to the scaled rotated
one, at the scaling `z.2`. -/
def rotationHomotopy (r : StripRep d X) (K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (z : ℝ × ℝ) : StripRep d X :=
  ((rotatedRep (scaledTriangleRep r K z.2) (scaledFamily z.2 K)).map,
    (rotatedRep (scaledTriangleRep r K z.2) (scaledFamily z.2 K)).frame,
    (rotatedRep (scaledTriangleRep r K z.2) (scaledFamily z.2 K)).coframe, fun p =>
      (1 - z.1) • (rotatedRep (scaledTriangleRep r K z.2) (scaledFamily z.2 K)).potential p +
        z.1 • (scaledTriangleRep (rotatedRep r K) K' z.2).potential p)

/-- The potential of a rotated representative. -/
theorem potential_rotatedRep (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (p : ℝ × ℝ) : (rotatedRep r K).potential p =
      (scaleBy (starRingEnd ℂ (FloerAnalysis.cornerDeriv 0 (Complex.equivRealProdCLM.symm p)))
        (frameStructure r K (cornerCoord p))).comp (r.potential (cornerCoord p)) :=
  rfl

/-- The potentials of the square. -/
theorem potential_rotationHomotopy (r : StripRep d X)
    (K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (z p : ℝ × ℝ) :
    (rotationHomotopy r K K' z).potential p =
      (1 - z.1) • (rotatedRep (scaledTriangleRep r K z.2) (scaledFamily z.2 K)).potential p +
        z.1 • (scaledTriangleRep (rotatedRep r K) K' z.2).potential p :=
  rfl

/-- Scaling keeps the structures read in the frames. -/
theorem frameStructure_scaledTriangleRep (r : StripRep d X)
    (K L : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (c : ℝ) :
    frameStructure (scaledTriangleRep r K c) L = frameStructure r L :=
  frameStructure_eq_of_frames (stripRep_map_mk _ _ _ _) (stripRep_frame_mk _ _ _ _)
    (stripRep_coframe_mk _ _ _ _) L

/-- The map of the square. -/
theorem map_rotationHomotopy (r : StripRep d X) (K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (z : ℝ × ℝ) : (rotationHomotopy r K K' z).map = r.map ∘ cornerCoord :=
  (stripRep_map_mk _ _ _ _).trans ((map_rotatedRep _ _).trans
    (congrArg (· ∘ cornerCoord) (stripRep_map_mk _ _ _ _)))

/-- The frame of the square. -/
theorem frame_rotationHomotopy (r : StripRep d X) (K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (z : ℝ × ℝ) : (rotationHomotopy r K K' z).frame = r.frame ∘ cornerCoord :=
  (stripRep_frame_mk _ _ _ _).trans ((frame_rotatedRep _ _).trans
    (congrArg (· ∘ cornerCoord) (stripRep_frame_mk _ _ _ _)))

/-- The inverse frame of the square. -/
theorem coframe_rotationHomotopy (r : StripRep d X) (K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (z : ℝ × ℝ) : (rotationHomotopy r K K' z).coframe = r.coframe ∘ cornerCoord :=
  (stripRep_coframe_mk _ _ _ _).trans ((coframe_rotatedRep _ _).trans
    (congrArg (· ∘ cornerCoord) (stripRep_coframe_mk _ _ _ _)))

/-- The structures read in the frames of the square. -/
theorem frameStructure_rotationHomotopy (r : StripRep d X)
    (K K' L : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (z : ℝ × ℝ) :
    frameStructure (rotationHomotopy r K K' z) L = frameStructure (rotatedRep r K) L :=
  frameStructure_eq_of_frames
    ((map_rotationHomotopy r K K' z).trans (map_rotatedRep r K).symm)
    ((frame_rotationHomotopy r K K' z).trans (frame_rotatedRep r K).symm)
    ((coframe_rotationHomotopy r K K' z).trans (coframe_rotatedRep r K).symm) L

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- Fields that move continuously with the scaling do so over the square. -/
theorem IsSupContinuous.comp_snd {A : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {S T : Set ℝ} (h : IsSupContinuous A S) : IsSupContinuous (fun z : ℝ × ℝ => A z.2) (T ×ˢ S) :=
  fun z₀ hz₀ ε hε => ((continuous_snd.continuousWithinAt (s := T ×ˢ S)).tendsto_nhdsWithin
    fun _ hz => hz.2).eventually (h z₀.2 hz₀.2 ε hε)

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- Potentials that move continuously with the scaling do so over the square. -/
theorem isTriangleSupContinuous_comp_snd {A : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {S T : Set ℝ} (h : IsTriangleSupContinuous A S) :
    IsTriangleSupContinuous (fun z : ℝ × ℝ => A z.2) (T ×ˢ S) :=
  fun z₀ hz₀ ε hε => ((continuous_snd.continuousWithinAt (s := T ×ˢ S)).tendsto_nhdsWithin
    fun _ hz => hz.2).eventually (h z₀.2 hz₀.2 ε hε)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {F : FramedTriple (d := d) Tα Tβ Tγ} {ψ : TriangleClass Tα Tβ Tγ x y v}
  {ψ' : TriangleClass Tγ Tα Tβ v x y} {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {r : StripRep d X}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The frames of the rotated tori extend smoothly near each point. -/
theorem rotatedTriple_extendsLocally (hF : F.ExtendsLocally) :
    (rotatedTriple F).ExtendsLocally :=
  ⟨hF.2.2.symm, hF.1, hF.2.1.symm⟩

section Square

variable (hK' : IsTamedTriangleFamily Tγ Tα Tβ K')
  (hKK' : IsRotatedFamily K K') (hr : IsOverTriangle r K ψ)
  (hr' : IsOverTriangle (rotatedRep r K) K' ψ')
include hK' hKK' hr hr'

/-- The rotated scaled representative lies over the rotated class. -/
theorem isOverTriangle_rotatedRep_scaled {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsOverTriangle (rotatedRep (scaledTriangleRep r K c) (scaledFamily c K)) (scaledFamily c K')
      ψ' := by
  have hR := isOverTriangle_scaled_of_rotated hK' hKK' hr' hr hc
  have hA : HasStructureEnds (frameStructure (scaledTriangleRep r K c) (scaledFamily c K)) :=
    hasStructureEnds_of_rotated hK' hKK' hr' hc
  obtain ⟨u, hu, e, hmap⟩ := hr'.1
  rw [← e]
  exact isOverTriangle_rotatedRep hR (hKK'.scaled c) hA.contDiffOn hA.sq hA.endLimit hA.corner u hu
    fun p hp => (hmap p hp).symm

/-- The representatives of the square lie over the rotated class. -/
theorem isOverTriangle_rotationHomotopy {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1) :
    IsOverTriangle (rotationHomotopy r K K' z) (scaledFamily z.2 K') ψ' := by
  have hA' := isOverTriangle_rotatedRep_scaled hK' hKK' hr hr' hz
  exact isOverTriangle_segment hA' (hK'.isOverTriangle_scaled hr' hz)
    ((hK'.scaled hz).contDiffOn_frameStructure hA')
    ((stripRep_map_mk _ _ _ _).trans ((map_rotatedRep r K).trans
      ((map_rotatedRep _ _).trans (congrArg (· ∘ cornerCoord) (stripRep_map_mk _ _ _ _))).symm))
    ((stripRep_frame_mk _ _ _ _).trans ((frame_rotatedRep r K).trans
      ((frame_rotatedRep _ _).trans (congrArg (· ∘ cornerCoord) (stripRep_frame_mk _ _ _ _))).symm))
    ((stripRep_coframe_mk _ _ _ _).trans ((coframe_rotatedRep r K).trans
      ((coframe_rotatedRep _ _).trans
        (congrArg (· ∘ cornerCoord) (stripRep_coframe_mk _ _ _ _))).symm)) z.1

/-- **The square** is a continuous family of realised Fredholm maps. -/
theorem isTriangleFredholmFamily_rotationHomotopy (hF : F.ExtendsLocally) :
    IsTriangleFredholmFamily
      (fun z : ℝ × ℝ => triangleOperator (rotationHomotopy r K K' z) (scaledFamily z.2 K'))
      (Icc 0 1 ×ˢ Icc 0 1) := by
  have hF' := rotatedTriple_extendsLocally hF
  obtain ⟨hA, hB⟩ := eventually_scaled_of_rotated hK' hKK' hr' hF
  obtain ⟨-, hB'⟩ := eventually_scaled hK' hr'
  have hbd : ∀ c ∈ Icc (0 : ℝ) 1, ∃ C, ∀ p ∈ triangleStrip,
      ‖frameStructure r (scaledFamily c K) p‖ ≤ C ∧
        ‖FarFloer.ContactIndependence.triangleWeight p •
          (scaledTriangleRep r K c).potential p‖ ≤ C := fun c hc =>
    let ⟨C, _, h⟩ := exists_bound_of_rotated hK' hKK' hr' hF hc
    ⟨C, fun p hp => ⟨(h p hp).1, (h p hp).2.2.2⟩⟩
  have hrot : IsTriangleSupContinuous (fun c =>
      (rotatedRep (scaledTriangleRep r K c) (scaledFamily c K)).potential) (Icc (0 : ℝ) 1) := by
    simp only [funext (potential_rotatedRep (scaledTriangleRep r K _) _),
      frameStructure_scaledTriangleRep]
    exact isTriangleSupContinuous_rotated (A := fun c => frameStructure r (scaledFamily c K))
      (B := fun c => (scaledTriangleRep r K c).potential) hA hB hbd
  have hfield : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsTriangleField
      (frameStructure (rotationHomotopy r K K' z) (scaledFamily z.2 K'))
      (rotationHomotopy r K K' z).potential := fun z hz =>
    (hK'.scaled hz.2).isTriangleField hF' (isOverTriangle_rotationHomotopy hK' hKK' hr hr' hz.2)
  refine ⟨fun z => triangleFieldMap d (frameStructure (rotationHomotopy r K K' z)
      (scaledFamily z.2 K')) (rotationHomotopy r K K' z).potential, ?_, fun z hz =>
    ⟨(hK'.scaled hz.2).realises hF' (isOverTriangle_rotationHomotopy hK' hKK' hr hr' hz.2),
      (hK'.scaled hz.2).isFredholm hF'
        (isOverTriangle_rotationHomotopy hK' hKK' hr hr' hz.2)⟩⟩
  refine continuousOn_triangleFieldMap hfield (fun z₀ hz₀ ε hε => ?_) ?_
  · filter_upwards [IsSupContinuous.comp_snd (T := Icc (0 : ℝ) 1) hA z₀ hz₀ ε hε] with z hz p hp
    have e : ∀ w : ℝ × ℝ, frameStructure (rotationHomotopy r K K' w) (scaledFamily w.2 K') p =
        frameStructure r (scaledFamily w.2 K) (cornerCoord p) := fun w => by
      rw [frameStructure_rotationHomotopy, frameStructure_rotatedRep_eq r K (scaledFamily w.2 K)]
      exact (hKK'.scaled w.2).frameStructure_eq r hp
    rw [e, e]
    exact hz _ (mapsTo_cornerCoord hp)
  · have hseg := isTriangleSupContinuous_segment (S := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (g := Prod.fst) continuous_fst.continuousOn
      (B₀ := fun z => (rotatedRep (scaledTriangleRep r K z.2) (scaledFamily z.2 K)).potential)
      (B₁ := fun z => (scaledTriangleRep (rotatedRep r K) K' z.2).potential)
      (isTriangleSupContinuous_comp_snd (T := Icc (0 : ℝ) 1) (A := fun c =>
        (rotatedRep (scaledTriangleRep r K c) (scaledFamily c K)).potential) hrot)
      (isTriangleSupContinuous_comp_snd (T := Icc (0 : ℝ) 1) (A := fun c =>
        (scaledTriangleRep (rotatedRep r K) K' c).potential) hB') ?_
    · intro z₀ hz₀ ε hε
      filter_upwards [hseg z₀ hz₀ ε hε] with z hz p hp
      rw [potential_rotationHomotopy, potential_rotationHomotopy]
      exact hz p hp
    intro z hz
    obtain ⟨C, hC⟩ := (hfield (0, z.2) ⟨left_mem_Icc.2 zero_le_one, hz.2⟩).exists_bound
    obtain ⟨C', hC'⟩ := ((hK'.scaled hz.2).isTriangleField hF'
      (hK'.isOverTriangle_scaled hr' hz.2)).exists_bound
    refine ⟨max C C', fun p hp =>
      ⟨le_trans ?_ (le_max_left _ _), (hC' p hp).2.trans (le_max_right _ _)⟩⟩
    have h := (hC p hp).2
    have e : (rotationHomotopy r K K' (0, z.2)).potential p =
        (rotatedRep (scaledTriangleRep r K z.2) (scaledFamily z.2 K)).potential p := by
      rw [potential_rotationHomotopy]
      module
    rwa [e] at h

end Square

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- At the scaling one the square is the rotated representative. -/
theorem triangleOperator_rotationHomotopy_one
    (hK' : IsTamedTriangleFamily Tγ Tα Tβ K') (hKK' : IsRotatedFamily K K')
    (hr' : IsOverTriangle (rotatedRep r K) K' ψ') (u : ℝ) :
    triangleOperator (rotationHomotopy r K K' (u, 1)) (scaledFamily 1 K') =
      triangleOperator (rotatedRep r K) K' := by
  funext ξ p
  by_cases hp : p ∈ triangleStrip
  · have hq := mapsTo_cornerCoord hp
    have e₁ : (rotatedRep (scaledTriangleRep r K 1) (scaledFamily 1 K)).potential p =
        (rotatedRep r K).potential p := by
      rw [potential_rotatedRep, potential_rotatedRep, frameStructure_scaledTriangleRep,
        frameStructure_scaled_one_of_rotated hK' hKK' hq, scaledTriangleRep_potential_of_eq
          (frameStructure_scaled_one_of_rotated hK' hKK' hq)
          (frameStructure_mul_self_of_rotated hK' hKK' hr' hq)]
    have e₂ : (scaledTriangleRep (rotatedRep r K) K' 1).potential p =
        (rotatedRep r K).potential p :=
      scaledTriangleRep_potential_of_eq (hK'.frameStructure_scaled_one _ hp)
        (hK'.frameStructure_mul_self hr' hp)
    simp only [triangleOperator, if_pos hp]
    have hcomb : ∀ B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (1 - u) • B + u • B = B := fun B => by
      module
    rw [potential_rotationHomotopy, e₁, e₂, hcomb, frameStructure_rotationHomotopy,
      hK'.frameStructure_scaled_one _ hp]
  · simp [triangleOperator, hp]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- At the parameter zero the square is the rotated scaled representative. -/
theorem potential_rotationHomotopy_zero (c : ℝ) (p : ℝ × ℝ) :
    (rotationHomotopy r K K' (0, c)).potential p =
      (rotatedRep (scaledTriangleRep r K c) (scaledFamily c K)).potential p := by
  rw [potential_rotationHomotopy]
  module

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Rotating keeps the frames of a scaled representative. -/
theorem frameStructure_rotatedRep_scaled (L₀ L : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (c : ℝ) :
    frameStructure (rotatedRep (scaledTriangleRep r K c) L₀) L =
      frameStructure (rotatedRep r K) L :=
  frameStructure_eq_of_frames
    ((map_rotatedRep _ _).trans ((congrArg (· ∘ cornerCoord) (stripRep_map_mk _ _ _ _)).trans
      (map_rotatedRep r K).symm))
    ((frame_rotatedRep _ _).trans ((congrArg (· ∘ cornerCoord) (stripRep_frame_mk _ _ _ _)).trans
      (frame_rotatedRep r K).symm))
    ((coframe_rotatedRep _ _).trans
      ((congrArg (· ∘ cornerCoord) (stripRep_coframe_mk _ _ _ _)).trans
        (coframe_rotatedRep r K).symm)) L

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The operators of the square at the parameter zero. -/
theorem triangleOperator_rotationHomotopy_zero (c : ℝ) :
    triangleOperator (rotationHomotopy r K K' (0, c)) (scaledFamily c K') =
      triangleOperator (rotatedRep (scaledTriangleRep r K c) (scaledFamily c K))
        (scaledFamily c K') := by
  funext ξ p
  by_cases hp : p ∈ triangleStrip
  · simp only [triangleOperator, if_pos hp]
    rw [potential_rotationHomotopy_zero, frameStructure_rotationHomotopy,
      frameStructure_rotatedRep_scaled]
  · simp [triangleOperator, hp]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- At the parameter one the square is the scaled rotated representative. -/
theorem potential_rotationHomotopy_last (c : ℝ) (p : ℝ × ℝ) :
    (rotationHomotopy r K K' (1, c)).potential p =
      (scaledTriangleRep (rotatedRep r K) K' c).potential p := by
  rw [potential_rotationHomotopy]
  module

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The moving change intertwines the scaled operators with the square at zero. -/
theorem structureChange_intertwines_scaled [Fact ((1 : ℝ≥0∞) ≤ 4)] (hKK' : IsRotatedFamily K K')
    (hSc : IsTriangleFredholmFamily (triangleScalingOperator r K) (Icc 0 1)) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (hh : HasStructureEnds (frameStructure r (scaledFamily c K))) :
    (structureChange _ hh).Intertwines (triangleScalingOperator r K c)
      (triangleOperator (rotationHomotopy r K K' (0, c)) (scaledFamily c K')) := by
  obtain ⟨L, -, hL⟩ := hSc
  exact structureChange_intertwines (A := frameStructure r (scaledFamily c K))
    (B := (scaledTriangleRep r K c).potential) hh (isLinearMap_triangleFieldOperator _ _)
    (fun u hu => (hL c hc).1.mapsTo ⟨u, hu⟩)
    (A' := frameStructure (rotationHomotopy r K K' (0, c)) (scaledFamily c K'))
    (B' := (rotationHomotopy r K K' (0, c)).potential)
    (fun p hp => by
      rw [frameStructure_rotationHomotopy, frameStructure_rotatedRep_eq r K (scaledFamily c K)]
      exact (hKK'.scaled c).frameStructure_eq r hp)
    fun p _ => by
      rw [potential_rotationHomotopy_zero, potential_rotatedRep, frameStructure_scaledTriangleRep]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The side of the square at one scales the rotated representative. -/
theorem triangleScalingOperator_eq_rotationHomotopy :
    (fun τ => triangleOperator (rotationHomotopy r K K' (1, τ)) (scaledFamily τ K')) =
      triangleScalingOperator (rotatedRep r K) K' := by
  funext τ ξ p
  by_cases hp : p ∈ triangleStrip
  · simp only [triangleScalingOperator, triangleOperator, if_pos hp]
    rw [potential_rotationHomotopy_last, frameStructure_rotationHomotopy,
      frameStructure_scaledTriangleRep]
  · simp [triangleScalingOperator, triangleOperator, hp]

end FloerTheory.RectangleSigns

end
