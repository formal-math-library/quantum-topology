/-
The loop of the signs of rotations and turns.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.ChangeSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleTurnModel
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.LoopField
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedValue

/-!
# The loop of rotations and turns

Whole turns across the strip with the turn, the rotation between the origin and the upper end with
the double turn, and whole turns with the turn again bring the ends back.  They read an operator
in the loop field, a change of frame, which orientations do not see.  So the three signs between
orientations along them multiply to one.

## Main results

* `FloerTheory.RectangleSigns.turnedEnds_loop`: the ends come back.
* `FloerTheory.RectangleSigns.loop_isomorphisms`: the composite is the loop field.
* `FloerTheory.RectangleSigns.turnLoop_sign_eq_one`: **the product of the three signs**.
-/

open Complex (equivRealProdCLM)
open Set Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open FloerAnalysis.Punctured (puncturedStrip)
open scoped Real Topology ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h k : ℝ} {n : ℤ} {φ : Fin 4 → Fin d → ℝ}

/-- **The ends come back.** -/
theorem turnedEnds_loop (n : ℤ) (φ : Fin 4 → Fin d → ℝ) :
    turnedEnds (rotatedEnds n (turnedEnds (turnedEnds
      (cornerRotatedEnds n (turnedEnds (rotatedEnds n φ)))))) = φ := by
  have e : ∀ v : Fin d → ℝ, -shiftEnd (-n) (-shiftEnd (-n) v) = v := fun v => by
    funext i
    simp only [shiftEnd, Pi.neg_apply]
    split_ifs <;> push_cast <;> ring
  funext j
  fin_cases j <;> simp [turnedEnds, rotatedEnds, cornerRotatedEnds, e]

/-- A change of variable keeps the multiplication of right-hand sides by complex linear fields. -/
theorem changeFields_field {C C' : Finset ℝ} {T T' : ℂ → ℂ} (hT : IsWeightChange C C' T T')
    {Z : ℝ × ℝ → RealLinearMaps d} (hZ : ∀ x, Commute (Z x) (Gauge.mulI d))
    {u v : Lp (Fin d → ℂ) 4 (puncturedMeasure C')}
    (he : u =ᵐ[puncturedMeasure C'] fun x => Z x (v x)) :
    changeFields hT (mulI_field_props d).1 u =ᵐ[puncturedMeasure C]
      fun x => Z (holoMap T x) (changeFields hT (mulI_field_props d).1 v x) := by
  filter_upwards [coeFn_changeFields hT (mulI_field_props d).1 u,
    coeFn_changeFields hT (mulI_field_props d).1 v, hT.ae_comp he] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  have hI : ∀ w, Z (holoMap T x) (Gauge.mulI d w) = Gauge.mulI d (Z (holoMap T x) w) :=
    fun w => DFunLike.congr_fun (hZ _) w
  simp only [conjAction_apply, map_sub, map_smul, hI]

/-- **The turn from a height to the one dual to it**, with the height named. -/
theorem exists_turnStep (e : dualHeight k = h) (hk : 1 / 5 ≤ k) (hh : 1 / 5 ≤ h) :
    ∃ (P : RectangleW d hh ≃L[ℝ] RectangleW d hk) (Q : RectangleE d h ≃L[ℝ] RectangleE d k)
      (hW : IsWeightChange ({0, k} : Finset ℝ) {0, h} (turnStrip k) (turnDeriv k)),
      (∀ u, EqOn (Punctured.rep (P u)) (fun x => Punctured.rep u (holoMap (turnStrip k) x))
        (puncturedStrip ({0, k} : Finset ℝ))) ∧
      (∀ v, Q v = changeFields hW (mulI_field_props d).1 v) ∧
      (∀ {φ : Fin 4 → Fin d → ℝ} {B : ℝ × ℝ → RealLinearMaps d}, IsRectanglePotential h φ B →
        IsRectanglePotential k (turnedEnds φ) (turnedPotential k B) ∧
          ∀ u, rectangleModelMap hk (turnedPotential k B) (P u) =
            Q (rectangleModelMap hh B u)) ∧
      ∀ (n : ℤ) {φ : Fin 4 → Fin d → ℝ}
        {s s' : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
          (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ} {σ : ℤ},
        IsTurnModelSign n φ s s' σ → ∀ (B : ℝ × ℝ → RealLinearMaps d) (f : RectangleBorder d hh),
        IsRectanglePotential h φ B → IsRectangleFraming f (rectangleModelMap hh B) →
          s' k hk (turnedPotential k (rotatedTerm n B)) ((operatorEquiv P Q).push
            (gaugeBorder hh (isInvertibleGauge_rotationField h d n) f)) = σ * s h hh B f := by
  subst e
  exact ⟨turnSections hk hh, turnTarget (pos_of_fifth_le hk),
    isWeightChange_turnStrip (pos_of_fifth_le hk), fun u x hx => rep_turnSections u hx,
    fun _ => rfl, fun {φ B} hB => ⟨isRectanglePotential_turned (pos_of_fifth_le hk) hB,
      fun u => rectangleModelMap_turned hB u⟩,
    fun n {φ s s' σ} hσ B f hB hf => hσ k hk hh B f hB hf⟩

section Composite

variable (hh : 1 / 5 ≤ h) (hh' : 1 / 5 ≤ dualHeight h) (n : ℤ)
  {P : RectangleW d hh ≃L[ℝ] RectangleW d hh'}
  {Q : RectangleE d h ≃L[ℝ] RectangleE d (dualHeight h)}
  (hW : IsWeightChange ({0, dualHeight h} : Finset ℝ) {0, h} (turnStrip (dualHeight h))
    (turnDeriv (dualHeight h)))
  (hP : ∀ u, EqOn (Punctured.rep (P u))
    (fun x => Punctured.rep u (holoMap (turnStrip (dualHeight h)) x))
    (puncturedStrip ({0, dualHeight h} : Finset ℝ)))
  (hQ : ∀ v, Q v = changeFields hW (mulI_field_props d).1 v)

/-- In the open strip the turn, the double turn and the turn compose to the identity. -/
theorem turnStrip_loop (hh : 1 / 5 ≤ h) {z : ℂ} (hz : z ∈ complexStrip) :
    turnStrip (dualHeight h) (doubleTurn (dualHeight h) (turnStrip h z)) = z := by
  have e := doubleTurn_doubleTurn (pos_of_fifth_le hh) hz
  simpa only [doubleTurn, dualHeight_dualHeight (pos_of_fifth_le hh)] using e

include hP hQ in
/-- **The composite of the isomorphisms is the reading in the loop field.** -/
theorem loop_isomorphisms (u : RectangleW d hh) (v : RectangleE d h) :
    let hR := isInvertibleGauge_rotationField h d n
    let hR' := isInvertibleGauge_rotationField (dualHeight h) d n
    let hC := isInvertibleGauge_cornerRotation hh' d n
    turnSections hh hh' ((gaugeSections hh' hR').symm (doubleSections hh'
        ((gaugeSections hh' hC).symm (P ((gaugeSections hh hR).symm u))))) =
      (gaugeSections hh (isInvertibleGauge_loopField hh hh' n)).symm u ∧
    turnTarget (pos_of_fifth_le hh) ((gaugeFields hh' hR').symm
        (doubleTarget (pos_of_fifth_le hh') ((gaugeFields hh' hC).symm
          (Q ((gaugeFields hh hR).symm v))))) =
      (gaugeFields hh (isInvertibleGauge_loopField hh hh' n)).symm v := by
  intro hR hR' hC
  have hh0 := pos_of_fifth_le hh
  have hk0 := pos_of_fifth_le hh'
  have hint : ∀ {x : ℝ × ℝ}, x ∈ interior strip → ∀ {T : ℂ → ℂ},
      MapsTo T complexStrip complexStrip → holoMap T x ∈ interior strip := fun {x} hx {T} hT => by
    rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    exact hT (mem_interior_strip_iff.1 hx)
  refine ⟨(ContinuousLinearEquiv.eq_symm_apply _).2 (eq_of_rep_eqOn_interior fun y hy => ?_),
    (ContinuousLinearEquiv.eq_symm_apply _).2 ?_⟩
  · set u₁ := (gaugeSections hh hR).symm u with hu₁
    set u₃ := (gaugeSections hh' hC).symm (P u₁) with hu₃
    set u₅ := (gaugeSections hh' hR').symm (doubleSections hh' u₃) with hu₅
    rw [rep_gaugeSections _ _ hy]
    beta_reduce
    rw [      rep_turnSections (hh := hh) u₅ (Punctured.interior_strip_subset hy)]
    have hy' := hint hy (T := turnStrip h) mapsTo_turnStrip
    have hy'' := hint hy' (T := doubleTurn (dualHeight h)) mapsTo_doubleTurn
    have e₅ := rep_gaugeSections hR' u₅ hy'
    rw [hu₅, ContinuousLinearEquiv.apply_symm_apply, ← hu₅,
      rep_doubleSections u₃ (Punctured.interior_strip_subset hy')] at e₅
    have e₃ := rep_gaugeSections hC u₃ hy''
    rw [hu₃, ContinuousLinearEquiv.apply_symm_apply, ← hu₃,
      hP u₁ (Punctured.interior_strip_subset hy'')] at e₃
    have e₁ := rep_gaugeSections hR u₁ hy
    rw [hu₁, ContinuousLinearEquiv.apply_symm_apply, ← hu₁] at e₁
    have hid : holoMap (turnStrip (dualHeight h))
        (holoMap (doubleTurn (dualHeight h)) (holoMap (turnStrip h) y)) = y := by
      simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply,
        turnStrip_loop hh (mem_interior_strip_iff.1 hy), ContinuousLinearEquiv.apply_symm_apply]
    simp only [hid] at e₃
    beta_reduce at e₁ e₅
    simp only [loopField, mul_apply_eq_comp]
    rw [e₁, e₃, e₅]
  · set hA := (mulI_field_props d).1
    set v₁ := (gaugeFields hh hR).symm v with hv₁
    set v₃ := (gaugeFields hh' hC).symm (Q v₁) with hv₃
    set v₅ := (gaugeFields hh' hR').symm (doubleTarget hk0 v₃) with hv₅
    set hδ := isWeightChange_doubleTurn hk0
    set hτ := isWeightChange_turnStrip hh0
    have e₁ := coeFn_gaugeFields hh hR v₁
    rw [hv₁, ContinuousLinearEquiv.apply_symm_apply, ← hv₁] at e₁
    have e₃ := coeFn_gaugeFields hh' hC v₃
    rw [hv₃, ContinuousLinearEquiv.apply_symm_apply, ← hv₃, hQ] at e₃
    have e₅ := coeFn_gaugeFields hh' hR' v₅
    rw [hv₅, ContinuousLinearEquiv.apply_symm_apply, ← hv₅] at e₅
    have hid : changeFields hτ hA (changeFields hδ hA (changeFields hW hA v₁)) = v₁ := by
      rw [changeFields_changeFields hδ hW (hδ.comp hW) (fun _ _ => rfl) hA hA
          (mulI_field_props d).2 (fun _ _ => rfl),
        changeFields_changeFields hτ (hδ.comp hW) (hτ.comp (hδ.comp hW)) (fun _ _ => rfl) hA hA
          (mulI_field_props d).2 (fun _ _ => rfl),
        changeFields_eq_self _ (fun z hz => turnStrip_loop hh hz)]
    have a₃ : changeFields hδ hA (changeFields hW hA v₁) =ᵐ[puncturedMeasure
        ({0, dualHeight h} : Finset ℝ)] fun x => (cornerRotation d n
          (holoMap (doubleTurn (dualHeight h)) x) * rotationField d n x) (v₅ x) := by
      filter_upwards [changeFields_field hδ (fun x => commute_endRotation _ _) e₃, e₅]
        with x h₁ h₂
      rw [h₁, mul_apply_eq_comp]
      exact congrArg _ h₂
    have a₅ := changeFields_field hτ
      (fun x => (commute_endRotation _ _).mul_left (commute_endRotation _ _)) a₃
    rw [hid] at a₅
    refine Lp.ext ?_
    filter_upwards [coeFn_gaugeFields hh (isInvertibleGauge_loopField hh hh' n)
      (turnTarget hh0 v₅), e₁, a₅] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    simp only [loopField, mul_apply_eq_comp]
    rfl

include hP hQ in
/-- **The borders carried around the loop** are the borders read in the loop field. -/
theorem turnBorder_loop (f : RectangleBorder d hh) :
    turnBorder hh hh' (gaugeBorder hh' (isInvertibleGauge_rotationField (dualHeight h) d n)
      ((operatorEquiv (doubleSections hh') (doubleTarget (pos_of_fifth_le hh'))).push
        (gaugeBorder hh' (isInvertibleGauge_cornerRotation hh' d n) ((operatorEquiv P Q).push
          (gaugeBorder hh (isInvertibleGauge_rotationField h d n) f))))) =
      gaugeBorder hh (isInvertibleGauge_loopField hh hh' n) f := by
  have hiso := loop_isomorphisms hh hh' n hW hP hQ
  obtain ⟨m, N, ψ, F, A⟩ := f
  refine congrArg₂ (fun e G => (⟨m, N, e, G, A⟩ : RectangleBorder d hh))
    (funext fun j => (hiso 0 (ψ j)).2) (funext fun u => congrArg F ?_)
  set hM := isInvertibleGauge_loopField (d := d) hh hh' n
  show (gaugeSections hh (isInvertibleGauge_rotationField h d n))
    (P.symm ((gaugeSections hh' (isInvertibleGauge_cornerRotation hh' d n))
      ((doubleSections hh').symm ((gaugeSections hh'
        (isInvertibleGauge_rotationField (dualHeight h) d n))
          ((turnSections hh hh').symm u))))) = gaugeSections hh hM u
  have := (hiso (gaugeSections hh hM u) 0).1
  rw [ContinuousLinearEquiv.symm_apply_apply] at this
  conv_lhs => rw [← this]
  simp only [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]

include hP hQ in
/-- **The operator carried around the loop** is the operator read in the loop field. -/
theorem gaugeOperator_loop {B : ℝ × ℝ → RealLinearMaps d} (hB : IsRectanglePotential h φ B)
    (hB₂ : IsRectanglePotential (dualHeight h) (turnedEnds (rotatedEnds n φ))
      (turnedPotential (dualHeight h) (rotatedTerm n B)))
    (hD₂ : ∀ u, rectangleModelMap hh' (turnedPotential (dualHeight h) (rotatedTerm n B)) (P u) =
      Q (rectangleModelMap hh (rotatedTerm n B) u)) :
    gaugeOperator hh (isInvertibleGauge_loopField hh hh' n) (rectangleModelMap hh B) =
      rectangleModelMap hh (turnedPotential h (rotatedTerm n (doublePotential (dualHeight h)
        (cornerRotatedTerm n (fun _ => Gauge.mulI d)
          (turnedPotential (dualHeight h) (rotatedTerm n B)))))) := by
  have hiso := loop_isomorphisms hh hh' n hW hP hQ
  set hM := isInvertibleGauge_loopField (d := d) hh hh' n
  set hR := isInvertibleGauge_rotationField h d n
  set hC := isInvertibleGauge_cornerRotation hh' d n
  set hR' := isInvertibleGauge_rotationField (dualHeight h) d n
  have hk0 := pos_of_fifth_le hh'
  have hB₃ := isRectanglePotential_cornerRotated hh' n hB₂
  have hB₄ := isRectanglePotential_doublePotential hk0 hB₃
  have hB₅ := isRectanglePotential_rotated hk0.ne' n hB₄
  refine ContinuousLinearMap.ext fun u => ?_
  show (gaugeFields hh hM).symm (rectangleModelMap hh B (gaugeSections hh hM u)) = _
  set w := gaugeSections hh hM u with hw
  have a₁ : rectangleModelMap hh (rotatedTerm n B) ((gaugeSections hh hR).symm w) =
      (gaugeFields hh hR).symm (rectangleModelMap hh B w) :=
    gaugeOperator_rotation_model hh n hB ▸ gaugeOperator_intertwines hh hR _ w
  set w₂ := P ((gaugeSections hh hR).symm w)
  have a₃ := gaugeOperator_intertwines hh' hC
    (rectangleModelMap hh' (turnedPotential (dualHeight h) (rotatedTerm n B))) w₂
  rw [gaugeOperator_cornerRotation_model hh' n hB₂] at a₃
  set w₄ := doubleSections hh' ((gaugeSections hh' hC).symm w₂)
  have a₅ := gaugeOperator_intertwines hh' hR' (rectangleModelMap hh'
    (doublePotential (dualHeight h)
    (cornerRotatedTerm n (fun _ => Gauge.mulI d)
      (turnedPotential (dualHeight h) (rotatedTerm n B))))) w₄
  rw [gaugeOperator_rotation_model hh' n hB₄] at a₅
  simp only [gaugeBorderEquiv, ContinuousLinearEquiv.coe_toLinearEquiv] at a₃ a₅
  rw [← (hiso w (rectangleModelMap hh B w)).2, ← a₁, ← hD₂, ← a₃,
    ← rectangleModelMap_doublePotential hB₃, ← a₅,
    ← rectangleModelMap_turned hB₅ (hh' := hh'), (hiso w 0).1, hw,
    ContinuousLinearEquiv.symm_apply_apply]

end Composite

variable {s s₁ s₂ : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ} {σ₀₁ σ₁₃ σ₃₀ : ℤ}

/-- **The three signs along the loop multiply to one.** -/
theorem turnLoop_sign_eq_one (hh : 1 / 5 ≤ h) (hh' : 1 / 5 ≤ dualHeight h) (hφ : IsGenericEnds φ)
    (hs : IsRectangleModelSign hh φ (s h hh)) (hB : ∃ B, IsRectanglePotential h φ B)
    (h₀₁ : IsTurnModelSign n φ s s₁ σ₀₁)
    (h₁₃ : IsDoubleTurnModelSign n (turnedEnds (rotatedEnds n φ)) s₁ s₂ σ₁₃)
    (h₃₀ : IsTurnModelSign n
      (turnedEnds (turnedEnds (cornerRotatedEnds n (turnedEnds (rotatedEnds n φ))))) s₂ s σ₃₀) :
    σ₀₁ * σ₁₃ * σ₃₀ = 1 := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨f, hf⟩ := exists_rectangleFraming hφ hh hB
  have hh0 := pos_of_fifth_le hh
  have hk0 := pos_of_fifth_le hh'
  obtain ⟨P, Q, hW, hP, hQ, hG, hsign⟩ :=
    exists_turnStep (d := d) (dualHeight_dualHeight hh0) hh' hh
  set hR := isInvertibleGauge_rotationField h d n
  set hR' := isInvertibleGauge_rotationField (dualHeight h) d n
  set hC := isInvertibleGauge_cornerRotation hh' d n
  set B₁ := rotatedTerm n B
  obtain ⟨hB₂, hD₂⟩ := hG (isRectanglePotential_rotated hh0.ne' n hB)
  set B₂ := turnedPotential (dualHeight h) B₁
  have hB₃ := isRectanglePotential_cornerRotated hh' n hB₂
  set B₃ := cornerRotatedTerm n (fun _ => Gauge.mulI d) B₂
  have hB₄ := isRectanglePotential_doublePotential hk0 hB₃
  set B₄ := doublePotential (dualHeight h) B₃
  have hB₅ := isRectanglePotential_rotated hk0.ne' n hB₄
  have hB₆ := isRectanglePotential_turned hh0 hB₅
  rw [turnedEnds_loop] at hB₆
  set f₂ := (operatorEquiv P Q).push (gaugeBorder hh hR f) with hf₂def
  set f₄ := (operatorEquiv (doubleSections hh') (doubleTarget hk0)).push
    (gaugeBorder hh' hC f₂) with hf₄def
  have hf₂ : IsRectangleFraming f₂ (rectangleModelMap hh' B₂) :=
    ((operatorEquiv P Q).isFraming_push_iff hD₂ _).2 (by
      rw [← gaugeOperator_rotation_model hh n hB]
      exact (isRectangleFraming_gaugeBorder _ _).2 hf)
  have hf₄ : IsRectangleFraming f₄ (rectangleModelMap hh' B₄) :=
    (isRectangleFraming_doubleTurned hB₃).2 (by
      rw [← gaugeOperator_cornerRotation_model hh' n hB₂]
      exact (isRectangleFraming_gaugeBorder _ _).2 hf₂)
  have e₂ := hsign n h₀₁ B f hB hf
  have e₄ := h₁₃ (dualHeight h) hh' B₂ f₂ hB₂ hf₂
  have e₆ := h₃₀ h hh hh' B₄ f₄ hB₄ hf₄
  have hM := isInvertibleGauge_loopField (d := d) hh hh' n
  have hborder : turnBorder hh hh' (gaugeBorder hh' hR' f₄) = gaugeBorder hh hM f :=
    turnBorder_loop hh hh' n hW hP hQ f
  have hop : gaugeOperator hh hM (rectangleModelMap hh B) =
      rectangleModelMap hh (turnedPotential h (rotatedTerm n B₄)) :=
    gaugeOperator_loop hh hh' n hW hP hQ hB hB₂ hD₂
  have key := hs.sign_gaugeBorder_change hφ (isStripChange_loopField hh hh' n) hM
    (fun _ _ => rfl) hB hB₆ hop hf
  rw [hborder, e₄, e₂] at e₆
  rw [key] at e₆
  rcases hs.eq_one_or _ _ hB hf with e | e <;> rw [e] at e₆ <;> linarith

end FloerTheory.RectangleSigns

end
