/-
A pair whose rotated pair is tamed.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedContinuity
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedRep

/-!
# Facts pulled back from the rotated pair

A family rotated twice need not be static at the ends.  If its rotated pair is tamed, its
structures are those of the rotated pair read at the points rotated twice more, so they are
smooth, square to minus one and have limits at the ends.  The weighted term of order zero is the
inverse factor on the rotated one, so the fields of the scalings move continuously.

## Main results

* `FloerTheory.RectangleSigns.hasStructureEnds_of_rotated`: the scaled structures.
* `FloerTheory.RectangleSigns.isOverTriangle_scaled_of_rotated`: the scaled representatives.
* `FloerTheory.RectangleSigns.eventually_scaled_of_rotated`: their continuity.
-/

open Set Filter Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis (cornerCoord cornerDeriv EndomorphismFamily TriangleClass)
open FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip triangleWeight scaleBy IsOverTriangle
  frameStructure triangleOperator cornerPoint cornerCoordinate cornerDerivative)
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- The size of a complex factor in a structure. -/
theorem norm_scaleBy_le (z : ℂ) (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ‖scaleBy z A‖ ≤ ‖z‖ * (1 + ‖A‖) := by
  refine (norm_add_le (z.re • ContinuousLinearMap.id ℝ (Fin d → ℂ)) (z.im • A)).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
  exact add_le_add (mul_le_mul (abs_re_le_norm z) ContinuousLinearMap.norm_id_le (norm_nonneg _)
    (norm_nonneg _)) (mul_le_mul_of_nonneg_right (abs_im_le_norm z) (norm_nonneg _))

/-- Structures with limits at the ends may be changed off the triangle. -/
theorem HasStructureEnds.congr {A A' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : HasStructureEnds A') (e : ∀ p ∈ triangleStrip, A p = A' p) : HasStructureEnds A := by
  refine ⟨h.contDiffOn.congr e, fun p hp => by rw [e p hp, h.sq p hp], fun σ => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := h.endLimit σ
    exact ⟨a, ha.congr (T₀ := 1) fun p hp ht => e p ⟨hp, fun h0 => by
      rw [mem_singleton_iff.1 h0] at ht; norm_num at ht⟩⟩
  · obtain ⟨a, ha⟩ := h.corner
    exact ⟨a, ha.congr (T₀ := 1) fun q hq ht =>
      e _ (cornerPoint_mem hq (by simp at ht; linarith)).1⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {K K' L L' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X}

/-- The structure at a point is the rotated one at the point rotated twice. -/
theorem IsRotatedFamily.frameStructure_eq_twice (h : IsRotatedFamily L L') {q : ℝ × ℝ}
    (hq : q ∈ triangleStrip) :
    frameStructure r L q = frameStructure (rotatedRep r K) L' (cornerCoord (cornerCoord q)) := by
  rw [congrFun (frameStructure_rotatedRep_eq r K L L') _,
    h.frameStructure_eq r (mapsTo_cornerCoord (mapsTo_cornerCoord hq)),
    cornerCoord_iterate_three hq]

/-- **The scaled potential is Lipschitz in the scaled structure.** -/
theorem norm_weight_smul_scaled_sub_le (c c' : ℝ) (p : ℝ × ℝ) :
    ‖triangleWeight p • ((scaledTriangleRep r K c).potential p -
        (scaledTriangleRep r K c').potential p)‖ ≤
      ‖frameStructure r (scaledFamily c K) p - frameStructure r (scaledFamily c' K) p‖ *
        ((1 + ‖frameStructure r K p‖) * ‖triangleWeight p • r.potential p‖) := by
  set A := frameStructure r K p
  set P := frameStructure r (scaledFamily c K) p
  set P' := frameStructure r (scaledFamily c' K) p
  set z := conj (cornerDerivative (cornerCoordinate p))
  set χ := Real.smoothTransition (-1 - (cornerCoordinate p).2)
  set B := r.potential p
  have e : (scaledTriangleRep r K c).potential p - (scaledTriangleRep r K c').potential p =
      (χ * z⁻¹.im) • ((P - P') * (scaleBy z A * B)) := by
    show (B + χ • (scaleBy z⁻¹ P * (scaleBy z A * B) - B)) -
      (B + χ • (scaleBy z⁻¹ P' * (scaleBy z A * B) - B)) = _
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [scaleBy, smul_apply, sub_apply, add_apply, mul_apply_eq_comp,
      ContinuousLinearMap.id_apply, map_add, map_smul]
    module
  have e' : triangleWeight p • ((χ * z⁻¹.im) • ((P - P') * (scaleBy z A * B))) =
      (χ * z⁻¹.im) • ((P - P') * (scaleBy z A * (triangleWeight p • B))) := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [smul_apply, mul_apply_eq_comp, map_smul, smul_comm (triangleWeight p)]
  rw [e, e', norm_smul, Real.norm_eq_abs, abs_mul]
  have hz : |z⁻¹.im| * ‖z‖ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (abs_im_le_norm _) (norm_nonneg _)).trans ?_
    rw [← norm_mul]
    rcases eq_or_ne z 0 with h | h
    · simp [h]
    · rw [inv_mul_cancel₀ h, norm_one]
  calc |χ| * |z⁻¹.im| * ‖(P - P') * (scaleBy z A * (triangleWeight p • B))‖
      ≤ 1 * |z⁻¹.im| * (‖P - P'‖ * (‖z‖ * (1 + ‖A‖) * ‖triangleWeight p • B‖)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (abs_le.2
          ⟨by linarith [Real.smoothTransition.nonneg (-1 - (cornerCoordinate p).2)],
            Real.smoothTransition.le_one _⟩) (abs_nonneg _))
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_scaleBy_le z A) (norm_nonneg _))) (norm_nonneg _)))
          (norm_nonneg _) (by positivity)
    _ = |z⁻¹.im| * ‖z‖ * (‖P - P'‖ * ((1 + ‖A‖) * ‖triangleWeight p • B‖)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hz

section Back

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {F : FramedTriple (d := d) Tα Tβ Tγ} {ψ : TriangleClass Tα Tβ Tγ x y v}
  {ψ' : TriangleClass Tγ Tα Tβ v x y}

variable (hK' : IsTamedTriangleFamily Tγ Tα Tβ K') (hKK' : IsRotatedFamily K K')
  (hr' : IsOverTriangle (rotatedRep r K) K' ψ')
include hK' hKK' hr'

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The structure squares to minus one. -/
theorem frameStructure_mul_self_of_rotated {q : ℝ × ℝ} (hq : q ∈ triangleStrip) :
    frameStructure r K q * frameStructure r K q = -1 := by
  rw [hKK'.frameStructure_eq_twice (K := K) hq]
  exact hK'.frameStructure_mul_self hr' (mapsTo_cornerCoord (mapsTo_cornerCoord hq))

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hr' in
/-- Scaled by one the structure is the old one. -/
theorem frameStructure_scaled_one_of_rotated {q : ℝ × ℝ} (hq : q ∈ triangleStrip) :
    frameStructure r (scaledFamily 1 K) q = frameStructure r K q := by
  rw [(hKK'.scaled 1).frameStructure_eq_twice (K := K) hq, hKK'.frameStructure_eq_twice (K := K) hq,
    hK'.frameStructure_scaled_one _ (mapsTo_cornerCoord (mapsTo_cornerCoord hq))]

/-- **The scaled structures** have limits at the ends. -/
theorem hasStructureEnds_of_rotated {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    HasStructureEnds (frameStructure r (scaledFamily c K)) := by
  have h : HasStructureEnds (frameStructure (rotatedRep r K) (scaledFamily c K')) := by
    have hL := hK'.scaled hc
    have hR := hK'.isOverTriangle_scaled hr' hc
    rw [← frameStructure_eq_of_frames (r := scaledTriangleRep (rotatedRep r K) K' c)
      (stripRep_map_mk _ _ _ _) (stripRep_frame_mk _ _ _ _) (stripRep_coframe_mk _ _ _ _)]
    exact ⟨hL.contDiffOn_frameStructure hR, fun _ hp => hL.frameStructure_mul_self hR hp,
      (hL.exists_endLimit_frameStructure hR).1, (hL.exists_endLimit_frameStructure hR).2⟩
  exact h.comp_cornerCoord.comp_cornerCoord.congr fun q hq =>
    (hKK'.scaled c).frameStructure_eq_twice hq

/-- The structure itself has limits at the ends. -/
theorem hasStructureEnds_one_of_rotated : HasStructureEnds (frameStructure r K) :=
  (hasStructureEnds_of_rotated hK' hKK' hr' (right_mem_Icc.2 zero_le_one)).congr
    fun _ hq => (frameStructure_scaled_one_of_rotated hK' hKK' hq).symm

/-- **The scaled representatives** lie over the class. -/
theorem isOverTriangle_scaled_of_rotated (hr : IsOverTriangle r K ψ) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) :
    IsOverTriangle (scaledTriangleRep r K c) (scaledFamily c K) ψ :=
  isOverTriangle_scaledTriangleRep hr (hasStructureEnds_one_of_rotated hK' hKK' hr').contDiffOn
    (hasStructureEnds_of_rotated hK' hKK' hr' hc).contDiffOn
    (hasStructureEnds_of_rotated hK' hKK' hr' hc).sq

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Scaled by one the operator is that of the representative. -/
theorem triangleOperator_scaled_one_of_rotated :
    triangleOperator (scaledTriangleRep r K 1) (scaledFamily 1 K) = triangleOperator r K := by
  funext ξ p
  by_cases hp : p ∈ triangleStrip
  · have h := frameStructure_scaled_one_of_rotated (r := r) hK' hKK' hp
    simp only [triangleOperator, if_pos hp]
    rw [scaledTriangleRep_potential_of_eq h (frameStructure_mul_self_of_rotated hK' hKK' hr' hp)]
    show _ • (_ + frameStructure r (scaledFamily 1 K) p _ + _) = _
    rw [h]
  · simp [triangleOperator, hp]

/-- **The scaled fields are bounded**, uniformly in the point. -/
theorem exists_bound_of_rotated (hF : F.ExtendsLocally) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∃ C, 0 ≤ C ∧ ∀ q ∈ triangleStrip, ‖frameStructure r (scaledFamily c K) q‖ ≤ C ∧
      ‖frameStructure r K q‖ ≤ C ∧ ‖triangleWeight q • r.potential q‖ ≤ C ∧
        ‖triangleWeight q • (scaledTriangleRep r K c).potential q‖ ≤ C := by
  have hF' : (rotatedTriple F).ExtendsLocally := ⟨hF.2.2.symm, hF.1, hF.2.1.symm⟩
  obtain ⟨C₀, h₀⟩ := (hK'.isTriangleField hF' hr').exists_bound
  obtain ⟨C₁, h₁⟩ := ((hK'.scaled hc).isTriangleField hF'
    (hK'.isOverTriangle_scaled hr' hc)).exists_bound
  obtain ⟨M, hM⟩ := exists_bound_rotationFactor
  set C := max |C₀| |C₁|
  set N := |M| * |M| * (1 + C) * C
  have hC : 0 ≤ C := (abs_nonneg C₀).trans (le_max_left _ _)
  have hN : 0 ≤ N := by positivity
  refine ⟨C + N + 2 * C * ((1 + C) * N), by positivity, fun q hq => ?_⟩
  have hp := mapsTo_cornerCoord (mapsTo_cornerCoord hq)
  have hA : ‖frameStructure r K q‖ ≤ C := by
    rw [hKK'.frameStructure_eq_twice (K := K) hq]
    exact ((h₀ _ hp).1.trans (le_abs_self _)).trans (le_max_left _ _)
  have hAc : ‖frameStructure r (scaledFamily c K) q‖ ≤ C := by
    rw [(hKK'.scaled c).frameStructure_eq_twice (K := K) hq,
      ← frameStructure_eq_of_frames (r := scaledTriangleRep (rotatedRep r K) K' c)
        (stripRep_map_mk _ _ _ _) (stripRep_frame_mk _ _ _ _) (stripRep_coframe_mk _ _ _ _)]
    exact ((h₁ _ hp).1.trans (le_abs_self _)).trans (le_max_right _ _)
  have hB : ‖triangleWeight q • r.potential q‖ ≤ N := by
    set p := cornerCoord (cornerCoord q)
    have hpq : cornerCoord p = q := cornerCoord_iterate_three hq
    have hw : triangleWeight p • (rotatedRep r K).potential p =
        scaleBy (rotationFactor p) (frameStructure r K q) * (triangleWeight q • r.potential q) := by
      have h := weight_smul_rotated hp (frameStructure r K (cornerCoord p))
        (r.potential (cornerCoord p))
      rw [← hpq]
      exact h
    have e : triangleWeight q • r.potential q =
        scaleBy (rotationFactor q * rotationFactor (cornerCoord q)) (frameStructure r K q) *
          (triangleWeight p • (rotatedRep r K).potential p) := by
      rw [hw, ← mul_assoc, scaleBy_mul_scaleBy (frameStructure_mul_self_of_rotated hK' hKK' hr' hq),
        rotationFactor_mul_three hq, scaleBy_one, one_mul]
    rw [e]
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_scaleBy_le _ _).trans ?_)
      (((h₀ _ hp).2.trans (le_abs_self _)).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
    rw [norm_mul]
    exact mul_le_mul (mul_le_mul ((hM _ hq).trans (le_abs_self M))
      ((hM _ (mapsTo_cornerCoord hq)).trans (le_abs_self M)) (norm_nonneg _) (abs_nonneg _))
      (by linarith) (by positivity) (by positivity)
  have hd := norm_weight_smul_scaled_sub_le (r := r) (K := K) c 1 q
  rw [scaledTriangleRep_potential_of_eq (frameStructure_scaled_one_of_rotated hK' hKK' hq)
    (frameStructure_mul_self_of_rotated hK' hKK' hr' hq),
    frameStructure_scaled_one_of_rotated hK' hKK' hq, smul_sub] at hd
  have hd' : ‖frameStructure r (scaledFamily c K) q - frameStructure r K q‖ *
      ((1 + ‖frameStructure r K q‖) * ‖triangleWeight q • r.potential q‖) ≤
        2 * C * ((1 + C) * N) :=
    mul_le_mul ((norm_sub_le _ _).trans (by linarith))
      (mul_le_mul (by linarith) hB (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  have hext : 0 ≤ 2 * C * ((1 + C) * N) := by positivity
  have ht := norm_sub_norm_le (triangleWeight q • (scaledTriangleRep r K c).potential q)
    (triangleWeight q • r.potential q)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The fields of the scalings** move continuously. -/
theorem eventually_scaled_of_rotated (hF : F.ExtendsLocally) :
    IsSupContinuous (fun c => frameStructure r (scaledFamily c K)) (Icc (0 : ℝ) 1) ∧
      IsTriangleSupContinuous (fun c => (scaledTriangleRep r K c).potential) (Icc (0 : ℝ) 1) := by
  have hA : IsSupContinuous (fun c => frameStructure r (scaledFamily c K)) (Icc (0 : ℝ) 1) :=
    fun c₀ hc₀ ε hε => by
      filter_upwards [(eventually_scaled hK' hr').1 c₀ hc₀ ε hε] with c hc q hq
      rw [(hKK'.scaled c).frameStructure_eq_twice (K := K) hq,
        (hKK'.scaled c₀).frameStructure_eq_twice (K := K) hq]
      exact hc _ (mapsTo_cornerCoord (mapsTo_cornerCoord hq))
  refine ⟨hA, fun c₀ hc₀ ε hε => ?_⟩
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_rotated hK' hKK' hr' hF hc₀
  filter_upwards [hA c₀ hc₀ (ε / ((1 + C) * C + 1)) (by positivity)] with c hc q hq
  obtain ⟨-, h2, h3, -⟩ := hC q hq
  refine (norm_weight_smul_scaled_sub_le c c₀ q).trans ?_
  calc _ ≤ ε / ((1 + C) * C + 1) * ((1 + C) * C) :=
        mul_le_mul (hc q hq) (mul_le_mul (by linarith) h3 (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
    _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

end Back

end FloerTheory.RectangleSigns

end
