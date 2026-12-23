/-
The value of a gauge read through the turn.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.ModelSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedStrip

/-!
# The value of a turned gauge

Take two framed strips, the one at the height with the rotated structures of the one at the dual
height at the turned points, two linearisations that are their operators in invertible gauges, and
isomorphisms that intertwine the linearisations and are the turn in the gauges.  Then the border
carried along has in the second gauge the sign that it has in the first, times the sign of the
rotation and the turn on the potentials.

## Main definitions

* `FloerTheory.RectangleSigns.IsTurnModelSign`: the sign on the potentials.

## Main results

* `FloerTheory.RectangleSigns.rectangleFramedSign_gauge_turned`: **the value**.
-/

open Set Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open FloerAnalysis.Punctured (puncturedStrip IsFramedStrip)
open scoped Real Topology ENNReal ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- At all heights `n` whole turns across the strip, followed by the turn, carry the orientation
`s` of the potentials to `σ` times the orientation `s'`. -/
def IsTurnModelSign (n : ℤ) (φ : Fin 4 → Fin d → ℝ)
    (s s' : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ) (σ : ℤ) : Prop :=
  ∀ (k : ℝ) (hk : 1 / 5 ≤ k) (hk' : 1 / 5 ≤ dualHeight k) (B : ℝ × ℝ → RealLinearMaps d)
    (f : RectangleBorder d hk'),
    IsRectanglePotential (dualHeight k) φ B → IsRectangleFraming f (rectangleModelMap hk' B) →
      s' k hk (turnedPotential k (rotatedTerm n B)) (turnBorder hk hk'
          (gaugeBorder hk' (isInvertibleGauge_rotationField (dualHeight k) d n) f)) =
        σ * s (dualHeight k) hk' B f

variable {n : ℤ} {k : ℝ} {hk : 1 / 5 ≤ k} {hk' : 1 / 5 ≤ dualHeight k}
  {φ : Fin 4 → Fin d → ℝ} {K₀ K : ℝ × ℝ × ℝ → RealLinearMaps d}
  {B₀ B : ℝ × ℝ → RealLinearMaps d} {G G' : ℝ × ℝ → RealLinearMaps d}
  {L : RectangleW d hk' →L[ℝ] RectangleE d (dualHeight k)}
  {L' : RectangleW d hk →L[ℝ] RectangleE d k}
  {P : RectangleW d hk' ≃L[ℝ] RectangleW d hk}
  {Q Q₁ : RectangleE d (dualHeight k) ≃L[ℝ] RectangleE d k}
  {hi : IsInvertibleGauge (dualHeight k) G} {hi' : IsInvertibleGauge k G'}
  (hQ₁ : ∀ w, ⇑(Q₁ w) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)] fun x => conjAction (K (1, x))
    (changeFactor ({0, k} : Finset ℝ) {0, dualHeight k} (turnStrip k) (turnDeriv k) x)
    (w (holoMap (turnStrip k) x)))
  (hPe : ∀ η, P (gaugeSections hk' hi
      (gaugeSections hk' (isInvertibleGauge_rotationField (dualHeight k) d n) η)) =
    gaugeSections hk hi' (turnSections hk hk' η))
  (hQe : ∀ w, Q (gaugeFields hk' hi
      (gaugeFields hk' (isInvertibleGauge_rotationField (dualHeight k) d n) w)) =
    gaugeFields hk hi' (Q₁ w))

include hPe hQe in
/-- A border carried along is in the gauges the turned border. -/
theorem gaugeBorder_turned (g : RectangleBorder d hk') :
    gaugeBorder hk hi' ((operatorEquiv P Q).push g) = (operatorEquiv (turnSections hk hk') Q₁).push
      (gaugeBorder hk' (isInvertibleGauge_rotationField (dualHeight k) d n)
        (gaugeBorder hk' hi g)) := by
  set hR := isInvertibleGauge_rotationField (dualHeight k) d n
  set e := operatorEquiv ((gaugeSections hk' hi).symm.trans (gaugeSections hk' hR).symm)
    ((gaugeFields hk' hi).symm.trans (gaugeFields hk' hR).symm)
  set e' := operatorEquiv (P.trans (gaugeSections hk hi').symm) (Q.trans (gaugeFields hk hi').symm)
  rw [gaugeBorder, gaugeBorder, gaugeBorder,
    push_push (gaugeBorderEquiv hk' hi) (gaugeBorderEquiv hk' hR) e (fun _ => rfl) fun _ => rfl]
  refine (push_push _ _ e' (fun _ => rfl) (fun _ => rfl) g).trans
    (push_push e _ e' (fun w => ?_) (fun u => ?_) g).symm
  · show Q₁ ((gaugeFields hk' hR).symm ((gaugeFields hk' hi).symm w)) =
      (gaugeFields hk hi').symm (Q w)
    rw [eq_comm, ContinuousLinearEquiv.symm_apply_eq, ← hQe]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  · show gaugeSections hk' hi (gaugeSections hk' hR ((turnSections hk hk').symm u)) =
      P.symm (gaugeSections hk hi' u)
    rw [eq_comm, ContinuousLinearEquiv.symm_apply_eq, hPe, ContinuousLinearEquiv.apply_symm_apply]

include hQ₁ hPe hQe

/-- **The value of a turned gauge.** -/
theorem rectangleFramedSign_gauge_turned
    (hK₀ : IsFramedStrip ({0, dualHeight k} : Finset ℝ) K₀ B₀ (φ 3) (φ 0)
      (cornerEnds (dualHeight k) φ))
    (hK : IsFramedStrip ({0, k} : Finset ℝ) K B (turnedEnds (rotatedEnds n φ) 3)
      (turnedEnds (rotatedEnds n φ) 0) (cornerEnds k (turnedEnds (rotatedEnds n φ))))
    (hKK : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ puncturedStrip ({0, k} : Finset ℝ),
      K (τ, p) = rotatedStructure n (fun y => K₀ (τ, y)) (holoMap (turnStrip k) p))
    (hL : gaugeOperator hk' hi L = rectangleFramedMap hk' K₀ B₀ 1)
    (hL' : gaugeOperator hk hi' L' = rectangleFramedMap hk K B 1)
    (hPQ : ∀ η, Q (L η) = L' (P η)) (hφ : IsGenericEnds φ)
    {s s' : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ}
    (hs' : IsRectangleModelSign hk (turnedEnds (rotatedEnds n φ)) (s' k hk)) {σ : ℤ}
    (hσ : IsTurnModelSign n φ s s' σ) {g : RectangleBorder d hk'} (hg : IsRectangleFraming g L) :
    rectangleFramedSign hk (s' k hk) K B (gaugeBorder hk hi' ((operatorEquiv P Q).push g)) =
      σ * rectangleFramedSign hk' (s (dualHeight k) hk') K₀ B₀ (gaugeBorder hk' hi g) := by
  set hR := isInvertibleGauge_rotationField (dualHeight k) d n
  set K₁ : ℝ × ℝ × ℝ → RealLinearMaps d := fun u =>
    rotatedStructure n (fun y => K₀ (u.1, y)) u.2
  set C : ℝ → ℝ × ℝ → RealLinearMaps d := fun τ =>
    rotatedTerm n (scaledTerm ({0, dualHeight k} : Finset ℝ) K₀ B₀ τ) with hCdef
  obtain ⟨M₀, hM₀⟩ := exists_bound_family hK₀ (isSpaced_pair hk')
  have hterm := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) =>
    isPuncturedTerm_rotated n (isPuncturedTerm_scaled hK₀ hk' hτ).1
      (isPuncturedTerm_scaled hK₀ hk' hτ).2
  have hop : ∀ τ ∈ Icc (0 : ℝ) 1, rectangleFieldMap hk' (fun y => K₁ (τ, y)) (C τ) =
      gaugeOperator hk' hR (rectangleFramedMap hk' K₀ B₀ τ) := fun τ hτ =>
    (gaugeOperator_rotation hk' n (isPuncturedTerm_scaled hK₀ hk' hτ).1
      (isPuncturedTerm_scaled hK₀ hk' hτ).2).symm
  have hcont : ContinuousOn (fun τ => rectangleFieldMap hk' (fun y => K₁ (τ, y)) (C τ))
      (Icc 0 1) :=
    (continuousOn_const.clm_comp
      ((continuousOn_rectangleFramedMap hK₀ hk').clm_comp continuousOn_const)).congr hop
  have hCc : ∀ τ ∈ Icc (0 : ℝ) 1,
      ContinuousOn (C τ) (puncturedStrip ({0, dualHeight k} : Finset ℝ)) := fun τ hτ =>
    ((((contDiff_rotationField d (-n)).continuous.continuousOn).mul
      (continuousOn_scaledTerm hK₀ hτ)).mul
      (contDiff_rotationField d n).continuous.continuousOn).add continuousOn_const
  obtain ⟨R₀, -, hR₀⟩ := exists_rectangleEndLine (pos_of_fifth_le hk') 0
  have hlim : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ e, Tendsto
      (rectangleEndTerm (dualHeight k) (fun y => K₁ (τ, y)) (C τ) e)
      (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter e) (𝓝 (diagI (rotatedEnds n φ e))) :=
    fun τ hτ e => tendsto_rotatedTerm_ends n (M := M₀) (fun e => by
      filter_upwards [prod_mem_prod (mem_principal_self _) (rectangleEndTimes_mem R₀ e).2.1]
        with w hw
      exact hM₀ τ hτ _ (rectangleStrip_eq (dualHeight k) ▸ (hR₀ e w hw).1))
      (tendsto_scaledTerm_ends hk' hK₀ hτ) e
  have hp₀ := isRectanglePotential_scaledTerm hK₀ hk'
  have hC₀ : IsRectanglePotential (dualHeight k) (rotatedEnds n φ) (C 0) :=
    isRectanglePotential_rotated (pos_of_fifth_le hk').ne' n hp₀
  have hKK' : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ puncturedStrip ({0, k} : Finset ℝ),
      K (τ, p) = K₁ (τ, holoMap (turnStrip k) p) := hKK
  have hstrip := fun τ hτ => isFramedStrip_turned hK hKK' hk (τ := τ) hτ (hCc τ hτ) (hlim τ hτ)
  obtain ⟨T₁, -, -, hT₁, hN⟩ := exists_turnIso hK hKK' hk hk' (fun τ hτ => (hterm τ hτ).1)
    (fun τ hτ => (hterm τ hτ).2) hstrip (Q := Q₁) hQ₁
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hsame : rectangleFieldMap hk (fun p => K (1, p))
      (turnedTerm (turnStrip k) (turnDeriv k) (fun p => K (1, p)) (C 1)) =
        rectangleFramedMap hk K B 1 := by
    refine ContinuousLinearMap.ext fun ζ => ?_
    obtain ⟨η, rfl⟩ := (turnSections hk hk').surjective ζ
    rw [hN 1 h1, ← hL']
    simp only [conjOperator, gaugeOperator, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_symm,
      ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [hT₁, ← hPe, ← hPQ, eq_comm, ContinuousLinearEquiv.symm_apply_eq, ← hQe, hop 1 h1, ← hL]
    simp only [gaugeOperator, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  set b := gaugeBorder hk' hi g with hbdef
  have hb : IsRectangleFraming b (rectangleFramedMap hk' K₀ B₀ 1) :=
    hL ▸ (isRectangleFraming_gaugeBorder hk' hi).2 hg
  obtain ⟨g₀, τ₀, hg₀, hτ₀, e₀⟩ :=
    exists_rectangleFramedSign_eq hφ hK₀ (s (dualHeight k) hk') b
  rw [rectangleFramedMap_zero hK₀] at hg₀
  have hC₀g : IsRectangleFraming (gaugeBorder hk' hR g₀) (rectangleModelMap hk' (C 0)) := by
    rw [hCdef, ← gaugeOperator_rotation_model hk' n hp₀]
    exact (isRectangleFraming_gaugeBorder _ _).2 hg₀
  have hC₁g : IsRectangleFraming (gaugeBorder hk' hR b)
      (rectangleFieldMap hk' (fun y => K₁ (1, y)) (C 1)) := by
    rw [hop 1 h1]
    exact (isRectangleFraming_gaugeBorder _ _).2 hb
  have hτ₁ : IsBanachTransport (fun τ => rectangleFieldMap hk' (fun y => K₁ (τ, y)) (C τ))
      (gaugeBorder hk' hR g₀) (gaugeBorder hk' hR b) τ₀ :=
    transportSign_congr (fun τ hτ u _ => (congrArg (fun T => T u) (hop τ hτ)).symm)
      ((gaugeBorderEquiv hk' hR).transportSign_push (fun _ _ _ _ => trivial) trivial
        (fun τ => gaugeOperator_intertwines hk' hR _) hτ₀)
  rw [gaugeBorder_turned hPe hQe, e₀,
    rectangleFramedSign_turned hK hKK' hk hk' (isGenericEnds_rotatedEnds n hφ) hs'
      (fun τ hτ => (hterm τ hτ).1) (fun τ hτ => (hterm τ hτ).2) hCc hlim hcont hC₀ hsame hQ₁
      hC₀g hC₁g hτ₁]
  rw [show (operatorEquiv (turnSections hk hk') (turnTarget (pos_of_fifth_le hk))).push
    (gaugeBorder hk' hR g₀) = turnBorder hk hk' (gaugeBorder hk' hR g₀) from rfl,
    hσ k hk hk' _ g₀ hp₀ hg₀]
  ring

end FloerTheory.RectangleSigns

end
