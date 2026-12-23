/-
The value of a gauge read through two turns.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleTurnModel
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleTurnedStrip

/-!
# The value of a gauge turned twice

Take two framed strips of one height, the second with the rotated structures of the first at the
doubly turned points, two linearisations that are their operators in invertible gauges, and
isomorphisms that intertwine the linearisations and are the double turn in the gauges.  Then the
border carried along has in the second gauge the sign that it has in the first, times the sign of
the rotation and two turns on the potentials.

## Main results

* `FloerTheory.RectangleSigns.rectangleFramedSign_gauge_doubleTurned`: **the value**.
-/

open Set Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open FloerAnalysis.Punctured (puncturedStrip IsFramedStrip)
open scoped Real Topology ENNReal ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {n : ℤ} {H : ℝ} {hh : 1 / 5 ≤ H}
  {φ : Fin 4 → Fin d → ℝ} {K₀ K : ℝ × ℝ × ℝ → RealLinearMaps d}
  {B₀ B : ℝ × ℝ → RealLinearMaps d} {G G' : ℝ × ℝ → RealLinearMaps d}
  {L L' : RectangleW d hh →L[ℝ] RectangleE d H}
  {P : RectangleW d hh ≃L[ℝ] RectangleW d hh}
  {Q Q₁ : RectangleE d H ≃L[ℝ] RectangleE d H}
  {hi : IsInvertibleGauge H G} {hi' : IsInvertibleGauge H G'}
  (hQ₁ : ∀ w, ⇑(Q₁ w) =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun x => conjAction (K (1, x))
    (changeFactor ({0, H} : Finset ℝ) {0, H} (doubleTurn H) (doubleDeriv H) x)
    (w (holoMap (doubleTurn H) x)))
  (hPe : ∀ η, P (gaugeSections hh hi
      (gaugeSections hh (isInvertibleGauge_cornerRotation hh d n) η)) =
    gaugeSections hh hi' (doubleSections hh η))
  (hQe : ∀ w, Q (gaugeFields hh hi
      (gaugeFields hh (isInvertibleGauge_cornerRotation hh d n) w)) =
    gaugeFields hh hi' (Q₁ w))

include hPe hQe in
/-- A border carried along is in the gauges the border turned twice. -/
theorem gaugeBorder_doubleTurned (g : RectangleBorder d hh) :
    gaugeBorder hh hi' ((operatorEquiv P Q).push g) = (operatorEquiv (doubleSections hh) Q₁).push
      (gaugeBorder hh (isInvertibleGauge_cornerRotation hh d n) (gaugeBorder hh hi g)) := by
  set hR := isInvertibleGauge_cornerRotation hh d n
  set e := operatorEquiv ((gaugeSections hh hi).symm.trans (gaugeSections hh hR).symm)
    ((gaugeFields hh hi).symm.trans (gaugeFields hh hR).symm)
  set e' := operatorEquiv (P.trans (gaugeSections hh hi').symm) (Q.trans (gaugeFields hh hi').symm)
  rw [gaugeBorder, gaugeBorder, gaugeBorder,
    push_push (gaugeBorderEquiv hh hi) (gaugeBorderEquiv hh hR) e (fun _ => rfl) fun _ => rfl]
  refine (push_push _ _ e' (fun _ => rfl) (fun _ => rfl) g).trans
    (push_push e _ e' (fun w => ?_) (fun u => ?_) g).symm
  · show Q₁ ((gaugeFields hh hR).symm ((gaugeFields hh hi).symm w)) =
      (gaugeFields hh hi').symm (Q w)
    rw [eq_comm, ContinuousLinearEquiv.symm_apply_eq, ← hQe]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  · show gaugeSections hh hi (gaugeSections hh hR ((doubleSections hh).symm u)) =
      P.symm (gaugeSections hh hi' u)
    rw [eq_comm, ContinuousLinearEquiv.symm_apply_eq, hPe, ContinuousLinearEquiv.apply_symm_apply]

include hQ₁ hPe hQe

/-- **The value of a gauge turned twice.** -/
theorem rectangleFramedSign_gauge_doubleTurned
    (hK₀ : IsFramedStrip ({0, H} : Finset ℝ) K₀ B₀ (φ 3) (φ 0) (cornerEnds H φ))
    (hK : IsFramedStrip ({0, H} : Finset ℝ) K B
      (turnedEnds (turnedEnds (cornerRotatedEnds n φ)) 3)
      (turnedEnds (turnedEnds (cornerRotatedEnds n φ)) 0)
      (cornerEnds H (turnedEnds (turnedEnds (cornerRotatedEnds n φ)))))
    (hKK : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ puncturedStrip ({0, H} : Finset ℝ),
      K (τ, p) = cornerRotatedStructure n (fun y => K₀ (τ, y)) (holoMap (doubleTurn H) p))
    (hL : gaugeOperator hh hi L = rectangleFramedMap hh K₀ B₀ 1)
    (hL' : gaugeOperator hh hi' L' = rectangleFramedMap hh K B 1)
    (hPQ : ∀ η, Q (L η) = L' (P η)) (hφ : IsGenericEnds φ)
    {s s' : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ}
    (hs' : IsRectangleModelSign hh (turnedEnds (turnedEnds (cornerRotatedEnds n φ))) (s' H hh))
    {σ : ℤ} (hσ : IsDoubleTurnModelSign n φ s s' σ) {g : RectangleBorder d hh}
    (hg : IsRectangleFraming g L) :
    rectangleFramedSign hh (s' H hh) K B (gaugeBorder hh hi' ((operatorEquiv P Q).push g)) =
      σ * rectangleFramedSign hh (s H hh) K₀ B₀ (gaugeBorder hh hi g) := by
  set hR := isInvertibleGauge_cornerRotation hh d n
  set K₁ : ℝ × ℝ × ℝ → RealLinearMaps d := fun u =>
    cornerRotatedStructure n (fun y => K₀ (u.1, y)) u.2 with hK₁def
  set C : ℝ → ℝ × ℝ → RealLinearMaps d := fun τ => cornerRotatedTerm n (fun y => K₀ (τ, y))
    (scaledTerm ({0, H} : Finset ℝ) K₀ B₀ τ) with hCdef
  obtain ⟨M₀, hM₀⟩ := exists_bound_family hK₀ (isSpaced_pair hh)
  have hterm := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) =>
    isPuncturedTerm_cornerRotated hh n (isPuncturedTerm_scaled hK₀ hh hτ).1
      (isPuncturedTerm_scaled hK₀ hh hτ).2
  have hop : ∀ τ ∈ Icc (0 : ℝ) 1, rectangleFieldMap hh (fun y => K₁ (τ, y)) (C τ) =
      gaugeOperator hh hR (rectangleFramedMap hh K₀ B₀ τ) := fun τ hτ =>
    (gaugeOperator_cornerRotation hh n (isPuncturedTerm_scaled hK₀ hh hτ).1
      (isPuncturedTerm_scaled hK₀ hh hτ).2).symm
  have hcont : ContinuousOn (fun τ => rectangleFieldMap hh (fun y => K₁ (τ, y)) (C τ))
      (Icc 0 1) :=
    (continuousOn_const.clm_comp
      ((continuousOn_rectangleFramedMap hK₀ hh).clm_comp continuousOn_const)).congr hop
  have hCc : ∀ τ ∈ Icc (0 : ℝ) 1, ContinuousOn (C τ) (puncturedStrip ({0, H} : Finset ℝ)) :=
    fun τ hτ => by
    have hr : ∀ m : ℤ, ContinuousOn (cornerRotation d m) (puncturedStrip ({0, H} : Finset ℝ)) :=
      fun m => (contDiffOn_cornerRotation m).continuousOn.mono puncturedStrip_subset_triangleStrip
    have hd := (continuousOn_fderivWithin_cornerRotation (d := d) n).mono
      (puncturedStrip_subset_triangleStrip (h := H))
    exact (hr (-n)).mul ((((continuousOn_scaledTerm hK₀ hτ).mul (hr n)).add
      (hd.clm_apply continuousOn_const)).add
        ((continuousOn_slice hK₀ hτ).mul (hd.clm_apply continuousOn_const)))
  obtain ⟨R₀, -, hR₀⟩ := exists_rectangleEndLine (pos_of_fifth_le hh) 0
  have hmem : ∀ e, ∀ᶠ w in 𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter e,
      rectangleEndLine H e w ∈ puncturedStrip ({0, H} : Finset ℝ) := fun e => by
    filter_upwards [prod_mem_prod (mem_principal_self _) (rectangleEndTimes_mem R₀ e).2.1]
      with w hw
    exact rectangleStrip_eq H ▸ (hR₀ e w hw).1
  have hmem₁ : ∀ᶠ w in 𝓟 (Icc (0 : ℝ) 1) ×ˢ atBot,
      holoMap (cornerInv 0) w ∈ puncturedStrip ({0, H} : Finset ℝ) := hmem 1
  have hlim : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ e, Tendsto
      (rectangleEndTerm H (fun y => K₁ (τ, y)) (C τ) e)
      (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter e) (𝓝 (diagI (cornerRotatedEnds n φ e))) :=
    fun τ hτ e => tendsto_cornerRotatedTerm_ends (L := fun y => K₀ (τ, y))
      (B := scaledTerm ({0, H} : Finset ℝ) K₀ B₀ τ) (φ := φ) hh n (M := M₀)
      (fun e => (hmem e).mono fun w hw => hM₀ τ hτ _ hw)
      (hmem₁.mono fun w hw => hK₀.sq τ hτ _ hw)
      (tendsto_scaledTerm_ends hh hK₀ hτ) e
  have hp₀ := isRectanglePotential_scaledTerm hK₀ hh
  have hC0 : C 0 = cornerRotatedTerm n (fun _ => Gauge.mulI d)
      (scaledTerm ({0, H} : Finset ℝ) K₀ B₀ 0) := by
    simp only [hCdef, hK₀.start]
  have hC₀ : IsRectanglePotential H (cornerRotatedEnds n φ) (C 0) :=
    hC0 ▸ isRectanglePotential_cornerRotated hh n hp₀
  have hKK' : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ puncturedStrip ({0, H} : Finset ℝ),
      K (τ, p) = K₁ (τ, holoMap (doubleTurn H) p) := hKK
  have hstrip := fun τ hτ =>
    isFramedStrip_doubleTurned hK hKK' hh (τ := τ) hτ (hCc τ hτ) (hlim τ hτ)
  obtain ⟨T₁, -, -, hT₁, hN⟩ := exists_doubleTurnIso hK hKK' hh (fun τ hτ => (hterm τ hτ).1)
    (fun τ hτ => (hterm τ hτ).2) hstrip (Q := Q₁) hQ₁
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hsame : rectangleFieldMap hh (fun p => K (1, p))
      (turnedTerm (doubleTurn H) (doubleDeriv H) (fun p => K (1, p)) (C 1)) =
        rectangleFramedMap hh K B 1 := by
    refine ContinuousLinearMap.ext fun ζ => ?_
    obtain ⟨η, rfl⟩ := (doubleSections hh).surjective ζ
    rw [hN 1 h1, ← hL']
    simp only [conjOperator, gaugeOperator, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_symm,
      ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [hT₁, ← hPe, ← hPQ, eq_comm, ContinuousLinearEquiv.symm_apply_eq, ← hQe, hop 1 h1, ← hL]
    simp only [gaugeOperator, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  set b := gaugeBorder hh hi g with hbdef
  have hb : IsRectangleFraming b (rectangleFramedMap hh K₀ B₀ 1) :=
    hL ▸ (isRectangleFraming_gaugeBorder hh hi).2 hg
  obtain ⟨g₀, τ₀, hg₀, hτ₀, e₀⟩ := exists_rectangleFramedSign_eq hφ hK₀ (s H hh) b
  rw [rectangleFramedMap_zero hK₀] at hg₀
  have hC₀g : IsRectangleFraming (gaugeBorder hh hR g₀) (rectangleModelMap hh (C 0)) := by
    rw [hC0, ← gaugeOperator_cornerRotation_model hh n hp₀]
    exact (isRectangleFraming_gaugeBorder _ _).2 hg₀
  have hC₁g : IsRectangleFraming (gaugeBorder hh hR b)
      (rectangleFieldMap hh (fun y => K₁ (1, y)) (C 1)) := by
    rw [hop 1 h1]
    exact (isRectangleFraming_gaugeBorder _ _).2 hb
  have hτ₁ : IsBanachTransport (fun τ => rectangleFieldMap hh (fun y => K₁ (τ, y)) (C τ))
      (gaugeBorder hh hR g₀) (gaugeBorder hh hR b) τ₀ :=
    transportSign_congr (fun τ hτ u _ => (congrArg (fun T => T u) (hop τ hτ)).symm)
      ((gaugeBorderEquiv hh hR).transportSign_push (fun _ _ _ _ => trivial) trivial
        (fun τ => gaugeOperator_intertwines hh hR _) hτ₀)
  rw [gaugeBorder_doubleTurned hPe hQe, e₀,
    rectangleFramedSign_doubleTurned hK hKK' hh (isGenericEnds_cornerRotatedEnds n hφ) hs'
      (fun τ hτ => (hterm τ hτ).1) (fun τ hτ => (hterm τ hτ).2) hCc hlim hcont hC₀ hsame hQ₁
      hC₀g hC₁g hτ₁]
  rw [show cornerRotatedTerm n (fun y => K₀ (0, y)) (scaledTerm ({0, H} : Finset ℝ) K₀ B₀ 0) =
    _ from hC0, hσ H hh _ g₀ hp₀ hg₀]
  ring

end FloerTheory.RectangleSigns

end
