/-
Orientations of normal forms under changes of frame.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Joined
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.ChartSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Rotation

/-!
# Orientations under changes of frame

A potential read in a change of frame is a potential with the same ends, and the orientations of
the normal forms do not see the change: the change is joined to the identity by two paths of
changes, along which a carried border is transported with the sign one.

## Main results

* `FloerTheory.RectangleSigns.IsStripChange.exists_changed_potential`: the changed potential.
* `FloerTheory.RectangleSigns.IsRectangleModelSign.sign_gaugeBorder_change`: **the sign is kept**.
-/

open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Punctured (puncturedStrip)
open scoped Real ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ} {hh : 1 / 5 ≤ h} {φ : Fin 4 → Fin d → ℝ}
  {B B' : ℝ × ℝ → RealLinearMaps d} {M G G' : ℝ × ℝ → RealLinearMaps d}

variable (h d) in
/-- The identity is an invertible gauge. -/
theorem isInvertibleGauge_one : IsInvertibleGauge h fun _ : ℝ × ℝ => (1 : RealLinearMaps d) :=
  (funext fun _ => zeroRotation_zero _ : rotationField d 0 = fun _ => 1) ▸
    isInvertibleGauge_rotationField h d 0

variable (hh) in
/-- The identity reads a border as itself. -/
theorem gaugeBorder_one (b : RectangleBorder d hh) :
    gaugeBorder hh (isInvertibleGauge_one d h) b = b := by
  have hW : ∀ u, gaugeSections hh (isInvertibleGauge_one d h) u = u := fun u =>
    eq_of_rep_eqOn_interior fun x hx => by
      rw [rep_gaugeSections (isInvertibleGauge_one d h) u hx]
      simp
  have hE : ∀ w, (gaugeFields hh (isInvertibleGauge_one d h)).symm w = w := fun w => by
    refine (ContinuousLinearEquiv.symm_apply_eq _).2 (MeasureTheory.Lp.ext ?_)
    filter_upwards [coeFn_gaugeFields hh (isInvertibleGauge_one d h) w] with x hx
    simp [hx]
  obtain ⟨m, n, ψ, Q, A⟩ := b
  show (⟨m, n, fun j => (gaugeFields hh (isInvertibleGauge_one d h)).symm (ψ j),
    fun u => Q (gaugeSections hh (isInvertibleGauge_one d h) u), A⟩ : RectangleBorder d hh) = _
  simp only [hE, hW]

variable (hh) in
/-- **A potential in a changed frame** is a potential with the same ends. -/
theorem IsStripChange.exists_changed_potential (hM : IsStripChange ({0, h} : Finset ℝ) M)
    (hG : IsInvertibleGauge h G) (he : EqOn G M (puncturedStrip ({0, h} : Finset ℝ)))
    (hB : IsRectanglePotential h φ B) :
    ∃ B', IsRectanglePotential h φ B' ∧
      gaugeOperator hh hG (rectangleModelMap hh B) = rectangleModelMap hh B' := by
  set B' : ℝ × ℝ → RealLinearMaps d := fun x => Ring.inverse (M x) *
    (fderivWithin ℝ M strip x (1, 0) + Gauge.mulI d * fderivWithin ℝ M strip x (0, 1) + B x * M x)
    with hB'def
  have hB' : IsRectanglePotential h φ B' :=
    hM.isFramedStrip (isSpaced_pair hh) hB (fun _ => rfl) (fun τ x hx => by
      rw [mul_assoc, ← (hM.commute x hx).2.eq,
        Ring.inverse_mul_cancel_left _ _ (hM.commute x hx).1]) fun _ _ => rfl
  refine ⟨B', hB', ?_⟩
  obtain ⟨hA, -⟩ := mulI_field_props d
  rw [← rectangleFieldMap_mulI hh B (hB.isPuncturedTerm hh),
    ← rectangleFieldMap_mulI hh B' (hB'.isPuncturedTerm hh)]
  refine ContinuousLinearMap.ext fun ξ => ?_
  refine (gaugeFields hh hG).symm_apply_eq.2 (MeasureTheory.Lp.ext ?_)
  filter_upwards [coeFn_rectangleFieldMap hA (hB.isPuncturedTerm hh) (gaugeSections hh hG ξ),
    coeFn_gaugeSections hh hG ξ,
    coeFn_gaugeFields hh hG (rectangleFieldMap hh (fun _ => Gauge.mulI d) B' ξ),
    coeFn_rectangleFieldMap hA (hB'.isPuncturedTerm hh) ξ,
    Punctured.ae_mem_interior ({0, h} : Finset ℝ)] with x h₁ h₂ h₃ h₄ hx
  show rectangleFieldMap hh _ B (gaugeSections hh _ ξ) x = _
  rw [h₁, h₂, h₃, h₄]
  have hx' := Punctured.interior_strip_subset (C := ({0, h} : Finset ℝ)) hx
  have hn : interior strip ∈ 𝓝 x := isOpen_interior.mem_nhds hx
  have hd : fderiv ℝ G x = fderivWithin ℝ M strip x := by
    rw [fderivWithin_of_mem_nhds (mem_of_superset hn interior_subset)]
    exact (eventuallyEq_of_mem hn fun y hy =>
      he (Punctured.interior_strip_subset hy)).fderiv_eq
  obtain ⟨hu, hc⟩ := hM.commute x hx'
  have hcancel : ∀ v, M x (Ring.inverse (M x) v) = v := fun v =>
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) v
  have hI : ∀ v, M x (Complex.I • v) = Complex.I • M x v := fun v => DFunLike.congr_fun hc v
  simp only [Punctured.gaugeField, CR.gaugeJet_apply, hd, he hx', hB'def, add_apply, smul_apply,
    mul_apply_eq_comp, map_add, map_smul, hcancel, Gauge.mulI_apply, hI, smul_add]
  module

variable {s : (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hh → ℤ}
  {R : ℝ → ℝ × ℝ → RealLinearMaps d} {G₀ G₁ : ℝ × ℝ → RealLinearMaps d}
  {B₀ B₁ : ℝ × ℝ → RealLinearMaps d}

/-- **The sign along one path of changes.** -/
theorem IsRectangleModelSign.sign_changePath (hs : IsRectangleModelSign hh φ s)
    (hφ : IsGenericEnds φ) (hR : IsChangePath ({0, h} : Finset ℝ) R)
    (hB : IsRectanglePotential h φ B) (hG₀ : IsInvertibleGauge h G₀)
    (hG₁ : IsInvertibleGauge h G₁)
    (he₀ : EqOn G₀ (R 0) (puncturedStrip ({0, h} : Finset ℝ)))
    (he₁ : EqOn G₁ (R 1) (puncturedStrip ({0, h} : Finset ℝ)))
    (hB₀ : IsRectanglePotential h φ B₀)
    (hD₀ : gaugeOperator hh hG₀ (rectangleModelMap hh B) = rectangleModelMap hh B₀)
    (hB₁ : IsRectanglePotential h φ B₁)
    (hD₁ : gaugeOperator hh hG₁ (rectangleModelMap hh B) = rectangleModelMap hh B₁)
    {b : RectangleBorder d hh} (hb : IsRectangleFraming b (rectangleModelMap hh B)) :
    s B₁ (gaugeBorder hh hG₁ b) = s B₀ (gaugeBorder hh hG₀ b) := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set Γ : ℝ → ℝ × ℝ → RealLinearMaps d := fun σ =>
    if σ = 0 then G₀ else if σ = 1 then G₁ else R σ with hΓdef
  have hΓ : ∀ σ, EqOn (Γ σ) (R σ) (puncturedStrip ({0, h} : Finset ℝ)) := fun σ => by
    simp only [hΓdef]
    split_ifs with e e'
    exacts [e ▸ he₀, e' ▸ he₁, fun _ _ => rfl]
  have hp : IsGaugePath h Γ := isGaugePath_mul_change hh (isInvertibleGauge_one d h)
    (fun _ _ => isUnit_one) hR fun σ x hx => by
      simp [hΓ σ (rectangleStrip_eq h ▸ hx)]
  have hex : ∀ σ, ∃ C, ∀ hσ : σ ∈ Icc (0 : ℝ) 1, IsRectanglePotential h φ C ∧
      gaugeOperator hh (hp.invertible σ hσ) (rectangleModelMap hh B) = rectangleModelMap hh C :=
    fun σ => if hσ : σ ∈ Icc (0 : ℝ) 1 then
      let ⟨C, hC⟩ := (hR.change σ hσ).exists_changed_potential hh (hp.invertible σ hσ) (hΓ σ) hB
      ⟨C, fun _ => hC⟩
    else ⟨B, fun h => absurd h hσ⟩
  choose C hC using hex
  set γ : ℝ → ℝ × ℝ → RealLinearMaps d := fun σ =>
    if σ = 0 then B₀ else if σ = 1 then B₁ else C σ with hγdef
  have eΓ : ∀ {F F' : ℝ × ℝ → RealLinearMaps d} (_ : F = F') (hF : IsInvertibleGauge h F)
      (hF' : IsInvertibleGauge h F'), gaugeBorder hh hF b = gaugeBorder hh hF' b ∧
        gaugeOperator hh hF (rectangleModelMap hh B) =
          gaugeOperator hh hF' (rectangleModelMap hh B) := by
    rintro F _ rfl _ _
    exact ⟨rfl, rfl⟩
  have e0 : Γ 0 = G₀ := by simp [hΓdef]
  have e1 : Γ 1 = G₁ := by simp [hΓdef]
  have hγ : ∀ σ (hσ : σ ∈ Icc (0 : ℝ) 1), IsRectanglePotential h φ (γ σ) ∧
      gaugeOperator hh (hp.invertible σ hσ) (rectangleModelMap hh B) =
        rectangleModelMap hh (γ σ) := fun σ hσ => by
    simp only [hγdef]
    split_ifs with e e'
    · subst e
      exact ⟨hB₀, ((eΓ e0 _ hG₀).2).trans hD₀⟩
    · subst e'
      exact ⟨hB₁, ((eΓ e1 _ hG₁).2).trans hD₁⟩
    · exact hC σ hσ
  set P : ℝ → RectangleW d hh ≃L[ℝ] RectangleW d hh := fun σ =>
    if hσ : σ ∈ Icc (0 : ℝ) 1 then (gaugeSections hh (hp.invertible σ hσ)).symm
    else ContinuousLinearEquiv.refl ℝ _ with hPdef
  set Q : ℝ → RectangleE d h ≃L[ℝ] RectangleE d h := fun σ =>
    if hσ : σ ∈ Icc (0 : ℝ) 1 then (gaugeFields hh (hp.invertible σ hσ)).symm
    else ContinuousLinearEquiv.refl ℝ _ with hQdef
  have hPσ : ∀ σ (hσ : σ ∈ Icc (0 : ℝ) 1), P σ = (gaugeSections hh (hp.invertible σ hσ)).symm :=
    fun σ hσ => dif_pos hσ
  have hQσ : ∀ σ (hσ : σ ∈ Icc (0 : ℝ) 1), Q σ = (gaugeFields hh (hp.invertible σ hσ)).symm :=
    fun σ hσ => dif_pos hσ
  obtain ⟨hPc, hQc⟩ := hp.continuousOn_equiv hh
    (P := fun σ => ((P σ).symm : RectangleW d hh →L[ℝ] RectangleW d hh))
    (fun σ hσ => by rw [hPσ σ hσ]; rfl)
    (Q := fun σ => (Q σ : RectangleE d h →L[ℝ] RectangleE d h))
    fun σ hσ => by rw [hQσ σ hσ]
  have hconj : ∀ σ ∈ Icc (0 : ℝ) 1, conjOperator (P σ) (Q σ) (rectangleModelMap hh B) =
      rectangleModelMap hh (γ σ) := fun σ hσ => by
    rw [← (hγ σ hσ).2, hPσ σ hσ, hQσ σ hσ]
    rfl
  have hpush : ∀ σ (hσ : σ ∈ Icc (0 : ℝ) 1),
      conjBorder (P σ) (Q σ) b = gaugeBorder hh (hp.invertible σ hσ) b := fun σ hσ => by
    rw [hPσ σ hσ, hQσ σ hσ]
    rfl
  have hσ : IsBanachTransport (fun σ => rectangleModelMap hh (γ σ))
      (conjBorder (P 0) (Q 0) b) (conjBorder (P 1) (Q 1) b) 1 :=
    transportSign_congr (fun σ hσ u _ => by simp only [hconj σ hσ])
      (transportSign_push_const hPc hQc (hB.isFredholm_index hφ hh).1 hb)
  have key := hs.transport γ _ _ 1 (fun σ hσ => (hγ σ hσ).1)
    ((hQc.clm_comp (continuousOn_const.clm_comp hPc)).congr fun σ hσ => (hconj σ hσ).symm)
    ((hconj 0 h0).symm ▸ (isFraming_conjBorder (P 0) (Q 0)).2 hb)
    ((hconj 1 h1).symm ▸ (isFraming_conjBorder (P 1) (Q 1)).2 hb) hσ
  rwa [one_mul, hpush 0 h0, hpush 1 h1, (eΓ e0 _ hG₀).1, (eΓ e1 _ hG₁).1,
    show γ 0 = B₀ by simp [hγdef], show γ 1 = B₁ by simp [hγdef]] at key

/-- **Orientations do not see a change of frame.** -/
theorem IsRectangleModelSign.sign_gaugeBorder_change (hs : IsRectangleModelSign hh φ s)
    (hφ : IsGenericEnds φ) (hM : IsStripChange ({0, h} : Finset ℝ) M)
    (hG : IsInvertibleGauge h G) (he : EqOn G M (puncturedStrip ({0, h} : Finset ℝ)))
    (hB : IsRectanglePotential h φ B) (hB' : IsRectanglePotential h φ B')
    (hD : gaugeOperator hh hG (rectangleModelMap hh B) = rectangleModelMap hh B')
    {b : RectangleBorder d hh} (hb : IsRectangleFraming b (rectangleModelMap hh B)) :
    s B' (gaugeBorder hh hG b) = s B b := by
  obtain ⟨Q, Q', hQ, hQ', hQ0, hQQ, hQ'0⟩ := hM.exists_paths (isSpaced_pair hh)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hg, hgi⟩ := (hQ.change 1 h1).isScaledGauge (isSpaced_pair hh)
  have hmid : IsInvertibleGauge h (Q 1) :=
    ⟨hg, hgi, fun x hx => ((hQ.change 1 h1).commute x
      (Punctured.openStrip_subset_puncturedStrip hx)).1⟩
  obtain ⟨C, hC, hDC⟩ := (hQ.change 1 h1).exists_changed_potential hh hmid (fun _ _ => rfl) hB
  have hid : gaugeOperator hh (isInvertibleGauge_one d h) (rectangleModelMap hh B) =
      rectangleModelMap hh B := by
    refine ContinuousLinearMap.ext fun u => ?_
    have hu : gaugeSections hh (isInvertibleGauge_one d h) u = u :=
      eq_of_rep_eqOn_interior fun x hx => by
        rw [rep_gaugeSections (isInvertibleGauge_one d h) u hx]
        simp
    refine (ContinuousLinearEquiv.symm_apply_eq _).2 (MeasureTheory.Lp.ext ?_)
    filter_upwards [coeFn_gaugeFields hh (isInvertibleGauge_one d h)
      (rectangleModelMap hh B u)] with x hx
    simp [hx, hu]
  have a := hs.sign_changePath hφ hQ hB hG hmid (fun x hx => (he hx).trans (hQ0 hx).symm)
    (fun _ _ => rfl) hB' hD hC hDC hb
  have a' := hs.sign_changePath hφ hQ' hB (isInvertibleGauge_one d h) hmid
    (fun x hx => (hQ'0 hx).symm) hQQ hB hid hC hDC hb
  rw [← a, a', gaugeBorder_one]

end FloerTheory.RectangleSigns

end
