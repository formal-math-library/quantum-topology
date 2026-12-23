/-
Paths of normal forms patched at an infinite end.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndPotentials
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.MovedBlocks
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.PointForms
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.Sign
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GlueField

/-!
# Paths of glued normal forms

Orientations of rectangle and strip potentials orient their paths.  A strip potential standing
still at its ends, glued to a rectangle potential standing still in that end, is patched from both
by every long window before the time of gluing, and moves continuously with that time.  Two long
windows at the same time nearly insert the same vectors.

## Main results

* `FloerTheory.RectangleSigns.isPathSign_rectangle`, `FloerTheory.RectangleSigns.isPathSign_strip`:
  orientations along paths.
* `FloerTheory.RectangleSigns.exists_isPatched_endGlueField`: the glued potentials are patched.
* `FloerTheory.RectangleSigns.continuousOn_endGlueField`: they move continuously.
* `FloerTheory.RectangleSigns.exists_norm_cutE_strip_sub_le`: two windows.
-/

open Set Filter Topology MeasureTheory
open HeegaardFloer (strip stripForms StripBorder)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs
open ContinuousLinearMap (IsFredholm)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ} {hh : 1 / 5 ≤ h} {φ φ' : Fin 4 → Fin d → ℝ} {e e' : Fin d → ℝ}

/-- Affine moves of the unit interval stay in it. -/
theorem mapsTo_affine_Icc {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    MapsTo (fun t => a + t * (b - a)) (Icc (0 : ℝ) 1) (Icc 0 1) := fun t ht => by
  simpa [smul_eq_mul] using Convex.add_smul_sub_mem (convex_Icc (0 : ℝ) 1) ha hb ht

/-- **An orientation of rectangle potentials orients their paths**, for evaluations. -/
theorem isPathSign_rectangle
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
    (hs : IsRectangleModelSign hh φ sgn) (hφ : IsGenericEnds φ)
    {B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : ∀ τ ∈ Icc (0 : ℝ) 1, IsRectanglePotential h φ (B τ))
    (hc : ContinuousOn (fun τ => rectangleModelMap hh (B τ)) (Icc 0 1)) :
    IsPathSign ⊤ ⊤ (pointForms d 4 (isSpaced_pair hh))
      (fun τ => ⇑(rectangleModelMap hh (B τ))) fun τ => sgn (B τ) := by
  have hR : ∀ τ ∈ Icc (0 : ℝ) 1,
      (banachRealisation (RectangleW d hh) (RectangleE d h)).Realises
        (⇑(rectangleModelMap hh (B τ))) (rectangleModelMap hh (B τ)) ∧
          IsFredholm (rectangleModelMap hh (B τ)) := fun τ hτ =>
    ⟨banachRealisation_realises _, ((hB τ hτ).isFredholm_index hφ hh).1⟩
  refine IsPathSign.mono_forms (Q := boundedForms (RectangleW d hh))
    ⟨fun τ hτ f hf => hs.eq_one_or _ f (hB τ hτ) hf,
      fun τ hτ f g hf hg => hs.mul_relSign _ f g (hB τ hτ) hf hg,
      fun a ha b hb f g σ hf hg hσ => ?_⟩
    (banachRealisation _ _) hR hc (pointForms_subset two_lt_four four_ne_top)
  have := hs.transport (fun t => B (a + t * (b - a))) f g σ
    (fun t ht => hB _ (mapsTo_affine_Icc ha hb ht))
    (hc.comp ((continuous_const.add (continuous_id.mul continuous_const)).continuousOn)
      (mapsTo_affine_Icc ha hb)) (by rw [show a + 0 * (b - a) = a by ring]; exact hf)
      (by rw [show a + 1 * (b - a) = b by ring]; exact hg) hσ
  rwa [show a + 0 * (b - a) = a by ring, show a + 1 * (b - a) = b by ring] at this

/-- **An orientation of strip potentials orients their paths.** -/
theorem isPathSign_strip {s : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hs : IsModelSign e e' s) {S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : ∀ τ ∈ Icc (0 : ℝ) 1, IsPotential e e' (S τ)) (hc : IsSupContinuous S (Icc 0 1)) :
    IsPathSign (sectionSubmodule d) (targetSubmodule d) (stripForms d)
      (fun τ => modelOperator (S τ)) fun τ => s (S τ) where
  eq_one_or τ hτ f hf := hs.eq_one_or _ f (hS τ hτ) hf
  mul_relSign τ hτ f g hf hg := hs.mul_relSign _ f g (hS τ hτ) hf hg
  transport a ha b hb f g σ hf hg hσ := by
    have hγ := mapsTo_affine_Icc ha hb
    have hγc : ContinuousOn (fun t : ℝ => a + t * (b - a)) (Icc 0 1) :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
    have hsup : IsSupContinuous (fun t => S (a + t * (b - a))) (Icc 0 1) := fun t ht ε hε => by
      have h₁ : Tendsto (fun t : ℝ => a + t * (b - a)) (𝓝[Icc 0 1] t)
          (𝓝[Icc 0 1] (a + t * (b - a))) :=
        (hγc t ht).tendsto_nhdsWithin hγ
      exact h₁.eventually (hc _ (hγ ht) ε hε)
    have := hs.transport (fun t => S (a + t * (b - a))) f g σ (fun t ht => hS _ (hγ ht)) hsup
      (by rw [show a + 0 * (b - a) = a by ring]; exact hf)
      (by rw [show a + 1 * (b - a) = b by ring]; exact hg) hσ
    rwa [show a + 0 * (b - a) = a by ring, show a + 1 * (b - a) = b by ring] at this

/-- The operator of a combination of strip potentials. -/
theorem spacedStripMap_combination {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : IsPotential e e' S) (hS' : IsPotential e e' S') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    spacedStripMap (p := 4) (a • S + b • S') =
      a • spacedStripMap (p := 4) S + b • spacedStripMap (p := 4) S' := by
  have hc : IsPotential e e' (a • S + b • S') := convex_isPotential e e' hS hS' ha hb hab
  have key : ∀ {X : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, IsPotential e e' X →
      IsModelMap X (spacedStripMap (p := 4) X) := fun hX => by
    obtain ⟨M, hM⟩ := hX.exists_bound
    exact isModelMap_spacedStripMap hX.contDiffOn.continuousOn hM
  refine ContinuousLinearMap.ext fun η => Lp.ext ?_
  filter_upwards [key hc η, key hS η, key hS' η,
    Lp.coeFn_add (a • spacedStripMap (p := 4) S η) (b • spacedStripMap (p := 4) S' η),
    Lp.coeFn_smul a (spacedStripMap (p := 4) S η),
    Lp.coeFn_smul b (spacedStripMap (p := 4) S' η)] with x h₁ h₂ h₃ h₄ h₅ h₆
  simp only [add_apply, smul_apply]
  refine h₁.trans (Eq.trans ?_ h₄.symm)
  rw [Pi.add_apply]
  refine Eq.trans ?_ (congrArg₂ (· + ·) h₅ h₆).symm
  refine Eq.trans ?_ (congrArg₂ (fun u v => a • u + b • v) h₂ h₃).symm
  simp only [Pi.smul_apply, add_apply, smul_apply, smul_add, smul_smul]
  obtain rfl : b = 1 - a := by linarith
  module

/-- A patching stays one for larger constants. -/
theorem isPatched_mono_const {X X' W Y Y' E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Patching X X' W Y Y' E} {L : W →L[ℝ] E}
    {L₁ : X →L[ℝ] Y} {L₂ : X' →L[ℝ] Y'} {c c' η η' : ℝ} (hp : P.IsPatched L L₁ L₂ c η)
    (hc : c ≤ c') (hη : η ≤ η') : P.IsPatched L L₁ L₂ c' η' :=
  have hP := Patching.IsPatched.mono hp hη
  ⟨hP.one_le.trans hc, ⟨hP.cutW_le.1.trans hc, hP.cutW_le.2.trans hc⟩,
    ⟨hP.resW_le.1.trans hc, hP.resW_le.2.trans hc⟩,
    ⟨hP.resE_le.1.trans hc, hP.resE_le.2.trans hc⟩, hP.ins, hP.ins', hP.res, hP.res'⟩

variable {σ : ℤˣ} {B₀ S₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R : ℝ}

/-- **The glued potentials are patched** by every long window that ends before the strip. -/
theorem exists_isPatched_endGlueField (he : IsGluedEnds σ φ φ' e e')
    (hB₀ : IsRectanglePotential h φ B₀)
    (hst : ∀ x : ℝ × ℝ, h + 3 ≤ ((σ : ℤ) : ℝ) * x.2 → B₀ x = diagI (φ (endIndex σ)))
    (hS₀ : IsPotential e e' S₀) (hSs : IsStatic e e' R S₀) :
    ∃ c : ℝ, ∀ ε > 0, ∀ᶠ T in atTop, ∀ U, ∀ (hU : T ≤ U) (hT : 4 ≤ T)
      (hF : IsFarBelow ({0, h} : Finset ℝ) T),
      IsRectanglePotential h φ' (endGlueField σ B₀ S₀ (diagI (φ (endIndex σ))) U) →
      (endPatching d 4 σ (isSpaced_pair hh) hU hT hF).IsPatched
        (rectangleModelMap hh (endGlueField σ B₀ S₀ (diagI (φ (endIndex σ))) U))
        (rectangleModelMap hh B₀) (spacedStripMap S₀) c ε := by
  obtain ⟨c, K, hc, hK, hp⟩ :=
    exists_isPatched_endPatching d (C := ({0, h} : Finset ℝ)) (p := 4) (isSpaced_pair hh)
      zero_le_one
  refine ⟨c, fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop (2 * |R|), eventually_ge_atTop (2 * (h + 3)),
    eventually_ge_atTop (K / ε), eventually_gt_atTop (0 : ℝ)] with T hTR hTh hTε hT0 U hU hT hF hB
  obtain ⟨M, hM⟩ := hS₀.exists_bound
  refine isPatched_mono_const (hp σ U T hU hT hF _ _ _ _ B₀ S₀ _ _ _
    (isLeadMap_rectangleModelMap (hh := hh) hB) (isLeadMap_rectangleModelMap (hh := hh) hB₀)
    (isModelMap_spacedStripMap hS₀.contDiffOn.continuousOn hM)
    (fun _ _ v => ⟨(norm_mulI v).trans_le (one_mul _).ge, (norm_mulI v).trans_le (one_mul _).ge,
      (norm_mulI v).trans_le (one_mul _).ge⟩)
    (fun x _ hx => ⟨rfl, ?_⟩) fun x _ hx => ⟨rfl, ?_⟩) le_rfl
    ((div_le_iff₀ hT0).2 ((div_le_iff₀' hε).1 hTε))
  · refine (add_eq_left).2 (sub_eq_zero.2 (he.static_inner hSs ?_))
    simp only [moveTime, mul_sub, mul_sideShift]
    linarith [le_abs_self R]
  · rw [endGlueField, hst x (by linarith)]
    exact add_sub_cancel _ _

/-- **The glued potentials move continuously** with the time of gluing. -/
theorem continuousOn_endGlueField (hS₀ : IsPotential e e' S₀) (hSs : IsStatic e e' R S₀)
    {V : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {K : Set ℝ} {U : ℝ → ℝ} (hU : ContinuousOn U K)
    (hB : ∀ τ ∈ K, IsRectanglePotential h φ' (endGlueField σ B₀ S₀ V (U τ))) :
    ContinuousOn (fun τ => rectangleModelMap hh (endGlueField σ B₀ S₀ V (U τ))) K := by
  intro τ₀ hτ₀
  refine (Metric.tendsto_nhds
    (α := RectangleW d hh →L[ℝ] RectangleE d h)).2 fun ε hε => ?_
  obtain ⟨η, hη, hmod⟩ := IsStatic.exists_modulus hS₀ hSs (half_pos hε)
  filter_upwards [(hU τ₀ hτ₀).eventually (Metric.ball_mem_nhds (U τ₀) (half_pos hη)),
    self_mem_nhdsWithin] with τ hτ hτK
  refine lt_of_eq_of_lt (dist_eq_norm (E := RectangleW d hh →L[ℝ] RectangleE d h) _ _) ?_
  refine (norm_rectangleModelMap_sub_le (hB τ hτK) (hB τ₀ hτ₀) (half_pos hε).le
    fun x hx => ?_).trans_lt (half_lt_self hε)
  simp only [endGlueField, add_sub_add_left_eq_sub, sub_sub_sub_cancel_right, moveTime]
  refine hmod x.1 (interior_subset hx).1 _ _ ?_
  rw [sub_sub_sub_cancel_left, sideShift, sideShift, ← mul_sub, abs_mul, abs_coe_units, one_mul,
    ← mul_sub, abs_mul, abs_of_pos two_pos, abs_sub_comm]
  rw [Real.dist_eq] at hτ
  linarith

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {hC : IsSpaced C}

/-- **Two long windows at one time** nearly insert the same vectors of the strip. -/
theorem exists_norm_cutE_strip_sub_le (hp' : p ≠ ⊤)
    (v : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, ∀ (σ : ℤˣ) (U T T' : ℝ), L ≤ T → L ≤ T' → ∀ (hU : T ≤ U) (hT : 4 ≤ T)
      (hF : IsFarBelow C T) (hU' : T' ≤ U) (hT' : 4 ≤ T') (hF' : IsFarBelow C T'),
      ‖(endPatching d p σ hC hU hT hF).cutE' v - (endPatching d p σ hC hU' hT' hF').cutE' v‖ ≤
        δ := by
  set N : ℝ := (1 + 9 * (C.card : ℝ)) ^ 2
  have hN : 1 ≤ N := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  obtain ⟨r, -, hr⟩ := exists_norm_tail_le hp' v (show 0 < δ / (2 * N) by positivity)
  refine ⟨4 * r, fun σ U T T' hL hL' hU hT hF hU' hT' hF' => ?_⟩
  set W := min T T'
  obtain ⟨u, hu, hue⟩ := hr (W / 4) (by linarith [le_min hL hL'])
  have hin := isShiftCut_endCut_strip (σ := σ) hU hT hF
  have hin' := isShiftCut_endCut_strip (σ := σ) hU' hT' hF'
  have hone : ∀ {T₁ : ℝ}, 4 ≤ T₁ → W ≤ T₁ → ∀ t, |t - sideShift σ U| < W / 4 →
      sideCut σ U T₁ true t = 1 := fun h4 hW t ht =>
    (side_of_gt h4 (lt_mul_of_abs_sub_le (by linarith) (by linarith))).2.1
  have key : shiftValue hin (v - u) = shiftValue hin' (v - u) := Lp.ext <| by
    filter_upwards [coeFn_shiftValue_smul hin (v - u), coeFn_shiftValue_smul hin' (v - u),
      ae_moveTime (Lp.coeFn_sub v u) C (sideShift σ U), ae_moveTime hue C (sideShift σ U)]
      with x e₁ e₂ e₃ e₄
    rw [e₁, e₂]
    by_cases hx : |x.2 - sideShift σ U| < W / 4
    · rw [hone hT (min_le_left _ _) _ hx, hone hT' (min_le_right _ _) _ hx]
    · rw [e₃, Pi.sub_apply, e₄ (by simpa [moveTime] using hx), sub_self, smul_zero, smul_zero,
        smul_zero]
  rw [map_sub, map_sub, sub_eq_sub_iff_sub_eq_sub] at key
  show ‖shiftValue hin v - shiftValue hin' v‖ ≤ δ
  rw [key]
  have hn : ∀ {T₁ : ℝ} (h : IsShiftCut (∅ : Finset ℝ) C (sideCut σ U T₁ true) (sideShift σ U)),
      ‖shiftValue h u‖ ≤ N * ‖u‖ := fun h => norm_endShift_le h (by simp) le_rfl u
  calc ‖shiftValue hin u - shiftValue hin' u‖ ≤ N * ‖u‖ + N * ‖u‖ :=
        (norm_sub_le _ _).trans (add_le_add (hn hin) (hn hin'))
    _ ≤ δ := by
        have := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 2 * N by positivity)
        rw [mul_div_cancel₀ δ (by positivity)] at this
        linarith

end FloerTheory.RectangleSigns

end
