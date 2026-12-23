/-
Borders of the two triangles and of a strip at the last corner, pushed to a long rectangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueContinuity
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.CutPatching
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndPaths
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.MovedBlocks

/-!
# Borders pushed from the pieces of a long rectangle

Right-hand sides of a triangle that vanish from the middle of the neck on, and evaluations before
it, are exact blocks of the patching of two triangles, however far they reach to the other side.
A strip read at the last corner of the second triangle is such a border for all times.  Pushed to
the rectangle it moves continuously and, far out, is nearly the strip inserted at the end.

## Main results

* `FloerTheory.RectangleSigns.isBlock_trianglePatching_first`,
  `FloerTheory.RectangleSigns.isBlock_trianglePatching_second`: exact blocks.
* `FloerTheory.RectangleSigns.eventually_norm_outer_movedTarget_sub_le`: far out it is the inserted
  strip.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs (Patching TriangleW TriangleE sideCut sideShift movedTarget movedTarget_mem
  triangleSpaces)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d m n : ℕ} {T : NeckLength}

/-- What lies before the middle of the neck is clear of the whole window on the first side. -/
private theorem mem_clearSide_self_first {t : ℝ} (ht : t < (T : ℝ) / 2) :
    t + glueShift (T : ℝ) false ∈ clearSide (T : ℝ) (T : ℝ) false := by
  simp [glueShift, clearSide]
  linarith

/-- What lies after the middle of the neck is clear of the whole window on the second side. -/
private theorem mem_clearSide_self_second {t : ℝ} (ht : -((T : ℝ) / 2) < t) :
    t + glueShift (T : ℝ) true ∈ clearSide (T : ℝ) (T : ℝ) true := by
  simp [glueShift, clearSide]
  linarith

/-- A right-hand side that vanishes where its piece is not seen alone comes back exactly, and is
not seen by the other piece. -/
theorem cutPatching_eq_of_vanish {u W : ℝ} (h : IsNeckCut T u W) (k : Bool) {e : TriangleE d}
    (he : ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ),
      y.2 + glueShift (T : ℝ) k ∉ clearSide u W k → e y = 0) :
    shiftValue (isShiftCut_cutRes h k) (shiftValue (isShiftCut_cutIns h k) e) = e ∧
      shiftValue (isShiftCut_cutRes h !k) (shiftValue (isShiftCut_cutIns h k) e) = 0 := by
  have hv : ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ),
      y.2 + glueShift (T : ℝ) k ∉ clearSide u W k → (0 : TriangleE d) y = e y := by
    filter_upwards [he, Lp.coeFn_zero (Fin d → ℂ) 4 (puncturedMeasure ({0} : Finset ℝ))]
      with y hy h0 hk
    rw [h0, hy hk]
    rfl
  obtain ⟨h₁, h₂⟩ := norm_cutPatching_sub_le h k hv
  rw [norm_zero, mul_zero, norm_le_zero_iff] at h₁ h₂
  exact ⟨sub_eq_zero.1 h₁, h₂⟩

/-- **Exact blocks of the first triangle.** -/
theorem isBlock_trianglePatching_first {e : Fin m → TriangleE d}
    (he : ∀ j, ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ), (T : ℝ) / 2 ≤ y.2 → e j y = 0)
    {x : Fin n → ℝ × ℝ} (hx : ∀ i, x i ∈ puncturedStrip ({0} : Finset ℝ))
    (hxT : ∀ i, (x i).2 < (T : ℝ) / 2) (a : Fin n → (Fin d → ℂ) →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (trianglePatching d T).IsBlock e
      (fun i => (a i).comp (pointEval two_lt_four four_ne_top (x i)))
      (fun j => (trianglePatching d T).cutE (e j))
      (fun i => ((a i).comp (pointEval two_lt_four four_ne_top (x i))).comp
        (trianglePatching d T).resW) δ := by
  rw [← cutPatching_self]
  have hv := fun j => cutPatching_eq_of_vanish (isNeckCut_self T) false
    ((he j).mono fun y hy h => hy (not_lt.1 fun h' => h (mem_clearSide_self_first h')))
  have hr := fun i => (rep_cutPatching (d := d) (isNeckCut_self T) (k := false) (hx i)
    (mem_clearSide_self_first (hxT i))).1
  exact ⟨fun j => by simp [hδ],
    fun j => le_of_eq_of_le (norm_eq_zero.2 (sub_eq_zero.2 (hv j).1)) hδ,
    fun j => le_of_eq_of_le (norm_eq_zero.2 (hv j).2) hδ,
    fun i ξ => congrArg (a i) ((hr i false ξ).trans (if_pos rfl)),
    fun i ξ => (congrArg (a i) ((hr i true ξ).trans (if_neg (by decide)))).trans (map_zero _),
    fun i w => rfl⟩

/-- **Exact blocks of the second triangle.** -/
theorem isBlock_trianglePatching_second {e : Fin m → TriangleE d}
    (he : ∀ j, ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ), y.2 ≤ -((T : ℝ) / 2) → e j y = 0)
    {x : Fin n → ℝ × ℝ} (hx : ∀ i, x i ∈ puncturedStrip ({0} : Finset ℝ))
    (hxT : ∀ i, -((T : ℝ) / 2) < (x i).2) (a : Fin n → (Fin d → ℂ) →L[ℝ] ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (trianglePatching d T).swap.IsBlock e
      (fun i => (a i).comp (pointEval two_lt_four four_ne_top (x i)))
      (fun j => (trianglePatching d T).cutE' (e j))
      (fun i => ((a i).comp (pointEval two_lt_four four_ne_top (x i))).comp
        (trianglePatching d T).resW') δ := by
  rw [← cutPatching_self]
  have hv := fun j => cutPatching_eq_of_vanish (isNeckCut_self T) true
    ((he j).mono fun y hy h => hy (not_lt.1 fun h' => h (mem_clearSide_self_second h')))
  have hr := fun i => (rep_cutPatching (d := d) (isNeckCut_self T) (k := true) (hx i)
    (mem_clearSide_self_second (hxT i))).1
  exact ⟨fun j => by simp [Patching.swap, hδ],
    fun j => le_of_eq_of_le (norm_eq_zero.2 (sub_eq_zero.2 (hv j).1)) hδ,
    fun j => le_of_eq_of_le (norm_eq_zero.2 (hv j).2) hδ,
    fun i ξ => congrArg (a i) ((hr i true ξ).trans (if_pos rfl)),
    fun i ξ => (congrArg (a i) ((hr i false ξ).trans (if_neg (by decide)))).trans (map_zero _),
    fun i w => rfl⟩

/-- The first piece reads the rectangle at the same point, the second one at the point moved by
the height of the rectangle. -/
theorem rep_trianglePatching_res {x : ℝ × ℝ} (hx : x ∈ puncturedStrip ({0} : Finset ℝ))
    (w : RectangleW d (neckHeight_le T)) :
    (x.2 < (T : ℝ) / 2 → rep ((trianglePatching d T).resW w) x = rep w x) ∧
      (-((T : ℝ) / 2) < x.2 →
        rep ((trianglePatching d T).resW' w) x = rep w (x.1, x.2 + 2 * (T : ℝ))) := by
  rw [← cutPatching_self]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact ((rep_cutPatching (isNeckCut_self T) hx (mem_clearSide_self_first h)).2 w).trans
      (by simp [glueShift])
  · exact ((rep_cutPatching (isNeckCut_self T) hx (mem_clearSide_self_second h)).2 w).trans
      (by simp [glueShift])

/-- A strip read at the last corner vanishes before the origin of its triangle. -/
theorem ae_tgt_movedTarget_eq_zero (f : targetSubmodule d) (V : ℝ) :
    ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ), y.2 ≤ 0 →
      ((triangleSpaces d).tgt ⟨movedTarget 1 V f.1, movedTarget_mem f.2 1 V⟩ :
        TriangleE d) y = 0 := by
  filter_upwards [FarFloer.Signs.triangleTargetEmb_ae_eq (p := 4) four_ne_top
    ⟨movedTarget 1 V f.1, movedTarget_mem f.2 1 V⟩] with y hy h
  refine hy.trans ?_
  simp [movedTarget, Real.smoothTransition.zero_of_nonpos h]

/-- Right-hand sides of a strip read at a moving time of the last corner move continuously. -/
theorem continuousOn_tgt_movedTarget (f : targetSubmodule d) {K : Set ℝ} {V : ℝ → ℝ}
    (hV : ContinuousOn V K) :
    ContinuousOn (fun τ => ((triangleSpaces d).tgt
      ⟨movedTarget 1 (V τ) f.1, movedTarget_mem f.2 1 (V τ)⟩ : TriangleE d)) K := by
  intro τ₀ hτ₀
  refine (Metric.tendsto_nhds (α := TriangleE d)).2 fun ε hε => ?_
  filter_upwards [(hV τ₀ hτ₀).eventually (FarFloer.Signs.eventually_norm_movedTarget_sub_le f.2 1
    (V τ₀) (half_pos hε))] with τ hτ
  exact (dist_eq_norm (E := TriangleE d) _ _).trans_lt (hτ.trans_lt (half_lt_self hε))

/-- Evaluations at a point moving away from the punctures move continuously. -/
theorem continuousOn_comp_pointEval_moved {C : Finset ℝ} {hC : IsSpaced C} {x : ℝ × ℝ}
    (hx : x ∈ strip) (a : (Fin d → ℂ) →L[ℝ] ℝ) {K : Set ℝ} {s : ℝ → ℝ} (hs : ContinuousOn s K)
    (hfar : ∀ τ ∈ K, ∀ c ∈ C, 1 ≤ |x.2 + s τ - c|) :
    ContinuousOn (fun τ => a.comp (pointEval (d := d) (hC := hC) two_lt_four four_ne_top
      (x.1, x.2 + s τ))) K := by
  obtain ⟨B, -, hB⟩ := exists_norm_pointEval_sub_le (d := d) (hC := hC) two_lt_four four_ne_top
  refine (ContinuousLinearMap.compL ℝ _ _ _ a).continuous.comp_continuousOn fun τ hτ => ?_
  refine (tendsto_iff_norm_sub_tendsto_zero (E := PuncturedSections d hC 4 →L[ℝ] Fin d → ℂ)
    (f := fun τ => pointEval two_lt_four four_ne_top (x.1, x.2 + s τ))).2 ?_
  refine squeeze_zero' (Eventually.of_forall fun τ' => ContinuousLinearMap.opNorm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun τ' hτ' => hB (x.1, x.2 + s τ) ⟨hx.1, mem_univ _⟩
      (x.1, x.2 + s τ') ⟨hx.1, mem_univ _⟩ (hfar τ hτ) (hfar τ' hτ')) ?_
  have h1 : Tendsto (fun τ' => ‖(x.1, x.2 + s τ') - (x.1, x.2 + s τ)‖) (𝓝[K] τ) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.add (hs τ hτ)))
  have h2 := ((Real.continuousAt_rpow_const 0 (1 - 2 / (4 : ℝ≥0∞).toReal)
    (Or.inr (by norm_num))).tendsto.comp h1).const_mul B
  rw [Real.zero_rpow (by norm_num), mul_zero] at h2
  exact h2

/-- **Far out the pushed strip is the strip inserted at the end.** -/
theorem eventually_norm_outer_movedTarget_sub_le (f : targetSubmodule d) (T : NeckLength) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ U in atTop, ∀ (hU : 4 ≤ U) (hF : IsFarBelow ({0, 2 * (T : ℝ)} : Finset ℝ) U),
      ‖(trianglePatching d T).cutE'
          ((triangleSpaces d).tgt ⟨movedTarget 1 (U - T) f.1, movedTarget_mem f.2 1 (U - T)⟩) -
        (endPatching d 4 1 (isSpaced_pair (neckHeight_le T)) le_rfl hU hF).cutE'
          ((FarFloer.Signs.spacedStripRealisation two_lt_four four_ne_top).tgt f)‖ ≤ δ := by
  set u := (FarFloer.Signs.spacedStripRealisation (p := 4) two_lt_four four_ne_top).tgt f
  obtain ⟨L₀, hL₀⟩ := FarFloer.Signs.exists_norm_movedTarget_sub_le two_lt_four four_ne_top f
    (show 0 < δ / 200 by positivity)
  obtain ⟨L₁, hL₁⟩ := exists_norm_cutE_strip_sub_le (C := ({0, 2 * (T : ℝ)} : Finset ℝ))
    (hC := isSpaced_pair (neckHeight_le T)) four_ne_top u (half_pos hδ)
  have hT : (4 : ℝ) < T := T.2
  have hlim : Tendsto (fun U => U - (T : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [hlim.eventually_ge_atTop (max (max 4 L₀) L₁),
    hlim.eventually (eventually_isFarBelow ({0, 2 * (T : ℝ)} : Finset ℝ))] with U hL hFV hU hF
  simp only [max_le_iff] at hL
  obtain ⟨⟨hV4, hLV⟩, hL₁V⟩ := hL
  set V := U - (T : ℝ) with hV
  have hVU : V ≤ U := by linarith
  have hs := FarFloer.Signs.isShiftCut_sideCut_strip (σ := 1) (le_refl V) hV4
  have hcut := isShiftCut_cutIns (isNeckCut_self T) true
  have hend := isShiftCut_endCut_strip (σ := 1) hVU hV4 hFV
  have hside : ∀ t, sideCut 1 U V true t = sideCut 1 V V true (t - 2 * (T : ℝ)) := fun t => by
    simp only [sideCut, Units.val_one, Int.cast_one, one_mul]
    congr 1
    rw [hV]
    ring
  have eχ : (fun t => sideCut 1 (T : ℝ) T true t *
      sideCut 1 V V true (t - glueShift (T : ℝ) true)) = sideCut 1 U V true := funext fun t => by
    rw [show glueShift (T : ℝ) true = 2 * (T : ℝ) from rfl, ← hside]
    by_cases h0 : sideCut 1 U V true t = 0
    · rw [h0, mul_zero]
    · have h1 := (FarFloer.Signs.side_support (σ := 1) hV4).2.1 h0
      simp only [Units.val_one, Int.cast_one, one_mul] at h1
      rw [((isNeckCut_self T).of_gt (t := t) (by linarith) true).1]
      simp
  have eτ : sideShift 1 V + glueShift (T : ℝ) true = sideShift 1 U := by
    rw [show glueShift (T : ℝ) true = 2 * (T : ℝ) from rfl, hV]
    simp [sideShift]
    ring
  have h'' : IsShiftCut (∅ : Finset ℝ) {0, 2 * (T : ℝ)} (fun t => sideCut 1 (T : ℝ) T true t *
      sideCut 1 V V true (t - glueShift (T : ℝ) true))
      (sideShift 1 V + glueShift (T : ℝ) true) := by
    rw [eχ, eτ]
    exact hend
  have e₀ : shiftValue hcut (shiftValue hs u) = shiftValue hend u := by
    rw [← shiftValue_congr (d := d) (p := 4) h'' hend eχ eτ]
    exact shiftValue_shiftValue hs hcut h'' u
  have hP : (trianglePatching d T).cutE' = shiftValue hcut := by
    rw [← cutPatching_self]
    rfl
  have h₂ := hL₁ 1 U V U hL₁V (hL₁V.trans hVU) hVU hV4 hFV le_rfl hU hF
  rw [show (endPatching d 4 1 (isSpaced_pair (neckHeight_le T)) hVU hV4 hFV).cutE' u =
    shiftValue hend u from rfl, ← e₀] at h₂
  rw [hP]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (shiftValue hcut (shiftValue hs u)) _).trans
    (le_trans (add_le_add ?_ h₂) (le_of_eq (add_halves δ)))
  rw [← map_sub]
  refine (norm_shiftValue_le_hundred hcut (by simp)
    ((Finset.card_insert_le _ _).trans (by simp)) _).trans ?_
  linarith [hL₀ 1 V V hLV le_rfl hV4]

end FloerTheory.RectangleSigns

end
