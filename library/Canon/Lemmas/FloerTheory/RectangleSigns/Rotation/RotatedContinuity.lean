/-
Continuity of rotated and scaled fields on the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.ModelSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Families
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotationChange

/-!
# Continuity under the rotation

The structures and the weighted potentials of a scaled tamed pair move continuously in the sup
norm.  The factor of the automorphism is bounded, so the same holds of the rotated fields and of
the classes of rotated right-hand sides.

## Main results

* `FloerTheory.RectangleSigns.eventually_scaled`: the fields of a scaled pair.
* `FloerTheory.RectangleSigns.isTriangleSupContinuous_rotated`: rotated potentials.
* `FloerTheory.RectangleSigns.isTriangleSupContinuous_segment`: segments of potentials.
* `FloerTheory.RectangleSigns.exists_continuous_structureTarget`: rotated right-hand sides.
-/

open Set Filter MeasureTheory Complex HeegaardFloer FloerAnalysis.Orientation
open FloerAnalysis (cornerCoord cornerDeriv puncturedMeasure EndomorphismFamily TriangleClass)
open FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip triangleWeight scaleBy IsOverTriangle
  frameStructure triangleTargets)
open scoped Manifold ContDiff Topology ComplexConjugate ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- Fields move continuously in the sup norm on the triangle. -/
def IsSupContinuous {Z : Type*} [TopologicalSpace Z]
    (A : Z → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (S : Set Z) : Prop :=
  ∀ z₀ ∈ S, ∀ ε > 0, ∀ᶠ z in 𝓝[S] z₀, ∀ p ∈ triangleStrip, ‖A z p - A z₀ p‖ ≤ ε

/-- The weighted rotated term is the factor of the automorphism on the weighted term. -/
theorem weight_smul_rotated {p : ℝ × ℝ} (hp : p ∈ triangleStrip)
    (A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    triangleWeight p • (scaleBy (conj (cornerDeriv 0 (equivRealProdCLM.symm p))) A).comp B =
      (scaleBy (rotationFactor p) A).comp (triangleWeight (cornerCoord p) • B) := by
  have hw : (triangleWeight (cornerCoord p) : ℝ) ≠ 0 :=
    (triangleWeight_pos (mapsTo_cornerCoord hp).2).ne'
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [rotationFactor, scaleBy, smul_apply, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.id_apply, map_smul, mul_re, mul_im, ofReal_re, ofReal_im]
  match_scalars <;> field_simp <;> ring

section Fields

variable {Z : Type*} [TopologicalSpace Z] {S : Set Z}
  {A B B₀ B₁ : Z → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **Rotated potentials** move continuously in the weighted sup norm. -/
theorem isTriangleSupContinuous_rotated (hA : IsSupContinuous A S)
    (hB : IsTriangleSupContinuous B S)
    (hbd : ∀ z ∈ S, ∃ C, ∀ p ∈ triangleStrip, ‖A z p‖ ≤ C ∧ ‖triangleWeight p • B z p‖ ≤ C) :
    IsTriangleSupContinuous (fun z p =>
      (scaleBy (conj (cornerDeriv 0 (equivRealProdCLM.symm p))) (A z (cornerCoord p))).comp
        (B z (cornerCoord p))) S := by
  obtain ⟨M, hM⟩ := exists_bound_rotationFactor
  intro z₀ hz₀ ε hε
  obtain ⟨C, hC⟩ := hbd z₀ hz₀
  set N := |M| * (1 + (|C| + 1) + |C|)
  have hN : 0 ≤ N := by positivity
  set δ := min 1 (ε / (N + 1))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  filter_upwards [hA z₀ hz₀ δ hδ, hB z₀ hz₀ δ hδ] with z hzA hzB p hp
  have hq := mapsTo_cornerCoord hp
  set q := cornerCoord p
  set c := rotationFactor p
  have hc : ‖c‖ ≤ |M| := (hM p hp).trans (le_abs_self M)
  have hsc : ∀ A' B' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), triangleWeight p •
      (scaleBy (conj (cornerDeriv 0 (equivRealProdCLM.symm p))) A').comp B' =
        (scaleBy c A').comp (triangleWeight q • B') := fun A' B' => weight_smul_rotated hp A' B'
  have e : triangleWeight p •
      ((scaleBy (conj (cornerDeriv 0 (equivRealProdCLM.symm p))) (A z q)).comp (B z q) -
        (scaleBy (conj (cornerDeriv 0 (equivRealProdCLM.symm p))) (A z₀ q)).comp (B z₀ q)) =
      (scaleBy c (A z q)).comp (triangleWeight q • (B z q - B z₀ q)) +
        (c.im • (A z q - A z₀ q)).comp (triangleWeight q • B z₀ q) := by
    rw [smul_sub, hsc, hsc]
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [scaleBy, smul_apply, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_smul, map_sub, smul_add, smul_sub]
    match_scalars <;> ring
  rw [e]
  have hA1 : ‖A z q‖ ≤ |C| + 1 := by
    have h := norm_sub_norm_le (A z q) (A z₀ q)
    linarith [hzA q hq, min_le_left 1 (ε / (N + 1)), (hC q hq).1, le_abs_self C]
  have hs : ‖scaleBy c (A z q)‖ ≤ |M| * (1 + (|C| + 1)) := by
    refine (norm_add_le (c.re • ContinuousLinearMap.id ℝ (Fin d → ℂ)) (c.im • A z q)).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
    exact add_le_add
      (mul_le_mul ((abs_re_le_norm c).trans hc) ContinuousLinearMap.norm_id_le (norm_nonneg _)
        (abs_nonneg _))
      (mul_le_mul ((abs_im_le_norm c).trans hc) hA1 (norm_nonneg _) (abs_nonneg _))
  calc _ ≤ |M| * (1 + (|C| + 1)) * δ + |M| * δ * |C| := by
        refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hs (hzB q hq) (norm_nonneg _) (by positivity)))
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_))
        refine mul_le_mul ?_ ((hC q hq).2.trans (le_abs_self C)) (norm_nonneg _) (by positivity)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul ((abs_im_le_norm c).trans hc) (hzA q hq) (norm_nonneg _) (abs_nonneg _)
    _ = N * δ := by ring
    _ ≤ (N + 1) * (ε / (N + 1)) :=
        mul_le_mul (by linarith) (min_le_right _ _) hδ.le (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- **Segments of potentials** move continuously with their ends and the parameter. -/
theorem isTriangleSupContinuous_segment {g : Z → ℝ} (hg : ContinuousOn g S)
    (h₀ : IsTriangleSupContinuous B₀ S) (h₁ : IsTriangleSupContinuous B₁ S)
    (hbd : ∀ z ∈ S, ∃ C, ∀ p ∈ triangleStrip,
      ‖triangleWeight p • B₀ z p‖ ≤ C ∧ ‖triangleWeight p • B₁ z p‖ ≤ C) :
    IsTriangleSupContinuous (fun z p => (1 - g z) • B₀ z p + g z • B₁ z p) S := by
  intro z₀ hz₀ ε hε
  obtain ⟨C, hC⟩ := hbd z₀ hz₀
  set N := 2 * |g z₀| + 3 + 2 * |C|
  have hN : 0 < N := by positivity
  set δ := min 1 (ε / N)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hgz : ∀ᶠ z in 𝓝[S] z₀, |g z - g z₀| ≤ δ :=
    ((hg z₀ hz₀).tendsto.eventually (Metric.closedBall_mem_nhds (g z₀) hδ)).mono fun z hz => hz
  filter_upwards [h₀ z₀ hz₀ δ hδ, h₁ z₀ hz₀ δ hδ, hgz] with z hz0 hz1 hz p hp
  have e : triangleWeight p • (((1 - g z) • B₀ z p + g z • B₁ z p) -
      ((1 - g z₀) • B₀ z₀ p + g z₀ • B₁ z₀ p)) =
      (1 - g z) • (triangleWeight p • (B₀ z p - B₀ z₀ p)) +
        g z • (triangleWeight p • (B₁ z p - B₁ z₀ p)) +
        (g z - g z₀) • (triangleWeight p • B₁ z₀ p - triangleWeight p • B₀ z₀ p) := by module
  rw [e]
  have hg1 : |g z| ≤ |g z₀| + 1 := by
    linarith [abs_sub_abs_le_abs_sub (g z) (g z₀), hz, min_le_left 1 (ε / N)]
  have hg0 : |1 - g z| ≤ |g z₀| + 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one]
    linarith
  calc _ ≤ (|g z₀| + 2) * δ + (|g z₀| + 1) * δ + δ * (2 * |C|) := by
        refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_) <;>
          rw [norm_smul, Real.norm_eq_abs]
        · exact mul_le_mul hg0 (hz0 p hp) (norm_nonneg _) (by positivity)
        · exact mul_le_mul hg1 (hz1 p hp) (norm_nonneg _) (by positivity)
        · refine mul_le_mul hz ((norm_sub_le _ _).trans ?_) (norm_nonneg _) hδ.le
          linarith [(hC p hp).1, (hC p hp).2, le_abs_self C]
    _ = N * δ := by ring
    _ ≤ N * (ε / N) := mul_le_mul_of_nonneg_left (min_le_right _ _) hN.le
    _ = ε := mul_div_cancel₀ _ hN.ne'

/-- **The classes of rotated right-hand sides** move continuously with the structure. -/
theorem exists_continuous_structureTarget [Fact ((1 : ℝ≥0∞) ≤ 4)] {A : ℝ → ℝ × ℝ →
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hh : ∀ τ, HasStructureEnds (A τ))
    (hA : IsSupContinuous A (Icc 0 1)) {w : ℝ × ℝ → Fin d → ℂ}
    (hw : w ∈ triangleTargetSubmodule d) :
    ∃ e : ℝ → TriangleE d, ContinuousOn e (Icc 0 1) ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
      ∀ h : structureTarget (A τ) w ∈ triangleTargetSubmodule d,
        e τ = (triangleSpaces d).tgt ⟨structureTarget (A τ) w, h⟩ := by
  refine ⟨fun τ => (triangleSpaces d).tgt ⟨_, structureTarget_mem (hh τ) hw⟩, fun τ₀ hτ₀ => ?_,
    fun τ _ h => rfl⟩
  set v := (triangleSpaces d).tgt ⟨rotateTarget d w, rotateTarget_mem hw⟩
  refine (Metric.tendsto_nhds (α := TriangleE d)).2 fun ε hε => ?_
  filter_upwards [hA τ₀ hτ₀ (ε / (2 * (‖v‖ + 1))) (by positivity)] with τ hτ
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (Lp.norm_le_mul_norm_of_ae_le_mul (c := ε / (2 * (‖v‖ + 1))) (g := v) ?_) ?_
  · filter_upwards [Lp.coeFn_sub
        ((triangleSpaces d).tgt ⟨_, structureTarget_mem (hh τ) hw⟩ : TriangleE d)
        ((triangleSpaces d).tgt ⟨_, structureTarget_mem (hh τ₀) hw⟩),
      triangleTargetEmb_ae_eq (p := 4) (by norm_num) ⟨_, structureTarget_mem (hh τ) hw⟩,
      triangleTargetEmb_ae_eq (p := 4) (by norm_num) ⟨_, structureTarget_mem (hh τ₀) hw⟩,
      triangleTargetEmb_ae_eq (p := 4) (by norm_num) ⟨_, rotateTarget_mem hw⟩, ae_mem_openStrip]
      with p h₁ h₂ h₃ h₄ hp
    have hp' := openStrip_subset_triangleStrip hp
    erw [h₁, Pi.sub_apply, h₂, h₃, h₄]
    rw [structureTarget_apply _ hp', structureTarget_apply _ hp', rotateTarget_apply _ hp',
      ← smul_sub, norm_smul, norm_smul, norm_smul,
      show scaleBy (rotationFactor p) (A τ (cornerCoord p)) (w (cornerCoord p)) -
          scaleBy (rotationFactor p) (A τ₀ (cornerCoord p)) (w (cornerCoord p)) =
        (rotationFactor p).im • (A τ (cornerCoord p) - A τ₀ (cornerCoord p)) (w (cornerCoord p))
        by simp [scaleBy, smul_sub], norm_smul, mul_left_comm (ε / (2 * (‖v‖ + 1)))]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [mul_left_comm (ε / (2 * (‖v‖ + 1))), Real.norm_eq_abs]
    exact mul_le_mul (abs_im_le_norm _) (((A τ (cornerCoord p) - A τ₀ (cornerCoord p)).le_opNorm
      _).trans (mul_le_mul_of_nonneg_right (hτ _ (mapsTo_cornerCoord hp')) (norm_nonneg _)))
      (norm_nonneg _) (norm_nonneg _)
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]

end Fields

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {r : StripRep d X}

/-- **The fields of a scaled tamed pair** move continuously in the scaling. -/
theorem eventually_scaled (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K ψ) :
    IsSupContinuous (fun c => frameStructure r (scaledFamily c K)) (Icc (0 : ℝ) 1) ∧
      IsTriangleSupContinuous (fun c => (scaledTriangleRep r K c).potential) (Icc (0 : ℝ) 1) := by
  have hr' : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedTriangleFamily Tα Tβ Tγ ((fun _ => K) τ) ∧
      IsOverTriangle ((fun _ => r) τ) ((fun _ => K) τ) ψ := fun _ _ => ⟨hK, hr⟩
  have hKc := fun x₀ => (hK.contDiffOn x₀).continuousOn.comp
    (continuous_snd (X := ℝ)).continuousOn fun a (ha : a ∈ Icc (0 : ℝ) 1 ×ˢ _) => ha.2
  have hc := hK.isContinuousTriangleFamily_const hr
  have hγ : ∀ c ∈ Icc (0 : ℝ) 1, ((0 : ℝ), c) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun c hc => ⟨left_mem_Icc.2 zero_le_one, hc⟩
  have hpull : ∀ {P : ℝ × ℝ → Prop} {c₀ : ℝ},
      (∀ᶠ w in 𝓝[Icc 0 1 ×ˢ Icc 0 1] ((0 : ℝ), c₀), P w) →
      ∀ᶠ c in 𝓝[Icc 0 1] c₀, P (0, c) := fun h =>
    (((continuous_const.prodMk continuous_id).continuousWithinAt
      (s := Icc (0 : ℝ) 1)).tendsto_nhdsWithin hγ).eventually h
  refine ⟨fun c₀ hc₀ ε hε => ?_, fun c₀ hc₀ ε hε => ?_⟩
  · obtain ⟨h₁, h₂⟩ := exists_settling_frameStructure_scaledFamily hr' hKc hc
    exact hpull (eventually_forall_triangle_norm_sub_le (f := fun (w : ℝ × ℝ) p =>
      frameStructure r (scaledFamily w.2 K) p)
      (continuousOn_frameStructure_scaledFamily hr' hKc hc) h₁ h₂ (hγ c₀ hc₀) hε)
  · have hcont := continuousOn_weight_smul_scaledPotential (r := fun _ => r) (K := fun _ => K)
      hr' hKc hc
    have hs := exists_settling_weight_smul_scaledPotential (r := fun _ => r) (K := fun _ => K) hc
    have hs' := exists_settling_weight_smul_scaledPotential_corner (r := fun _ => r)
      (K := fun _ => K) hr' hKc hc
    have hev := eventually_forall_triangle_norm_sub_le (f := fun (w : ℝ × ℝ) p =>
      triangleWeight p • (scaledTriangleRep r K w.2).potential p) hcont hs hs' (hγ c₀ hc₀) hε
    filter_upwards [hpull hev] with c hc' p hp
    rw [smul_sub]
    exact hc' p hp

end FloerTheory.RectangleSigns

end
