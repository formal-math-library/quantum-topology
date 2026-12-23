/-
Gauges moved to another height.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.PushTransport
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Setting

/-!
# Gauges moved to another height

A move of the height carries an invertible gauge to one and the isomorphisms of the gauge to those
of the moved gauge, so it carries an operator and a border in the frame to the moved operator and
border in the moved frame.

## Main results

* `FloerTheory.RectangleSigns.IsInvertibleGauge.comp_move`: the moved gauge.
* `FloerTheory.RectangleSigns.moveOperator_gaugeOperator`,
  `FloerTheory.RectangleSigns.moveBorder_gaugeBorder`: operators and borders in the moved frame.
-/

open Set Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open FarTopology.InstantonClosed (BorderEquiv)
open scoped ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- Pushing along two pairs of equivalences that commute gives one border. -/
theorem push_comm {U U' V U'' T T' R T'' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup U']
    [Module ℝ U'] [AddCommGroup V] [Module ℝ V] [AddCommGroup U''] [Module ℝ U''] [AddCommGroup T]
    [Module ℝ T] [AddCommGroup T'] [Module ℝ T'] [AddCommGroup R] [Module ℝ R] [AddCommGroup T'']
    [Module ℝ T''] {A : Set U} {A' : Set U'} {A₁ : Set V} {A'' : Set U''} {E : Set T} {E' : Set T'}
    {E₁ : Set R} {E'' : Set T''} {F : Set (U → ℝ)} {F' : Set (U' → ℝ)} {F₁ : Set (V → ℝ)}
    {F'' : Set (U'' → ℝ)} (C : BorderEquiv A E F A' E' F') (C' : BorderEquiv A' E' F' A'' E'' F'')
    (D : BorderEquiv A E F A₁ E₁ F₁) (D' : BorderEquiv A₁ E₁ F₁ A'' E'' F'')
    (hr : ∀ w, C'.rhs (C.rhs w) = D'.rhs (D.rhs w))
    (hu : ∀ u, C.unknown.symm (C'.unknown.symm u) = D.unknown.symm (D'.unknown.symm u))
    (b : Border U T) : C'.push (C.push b) = D'.push (D.push b) := by
  have h₁ : (fun j => C'.rhs (C.rhs (b.ψ j))) = fun j => D'.rhs (D.rhs (b.ψ j)) :=
    funext fun j => hr _
  have h₂ : (fun u => b.Q (C.unknown.symm (C'.unknown.symm u))) =
      fun u => b.Q (D.unknown.symm (D'.unknown.symm u)) := funext fun u => congrArg b.Q (hu u)
  show (⟨b.m, b.n, fun j => C'.rhs (C.rhs (b.ψ j)),
      fun u => b.Q (C.unknown.symm (C'.unknown.symm u)), b.M⟩ : Border U'' T'') =
    ⟨b.m, b.n, fun j => D'.rhs (D.rhs (b.ψ j)),
      fun u => b.Q (D.unknown.symm (D'.unknown.symm u)), b.M⟩
  rw [h₁, h₂]

variable {d : ℕ} {h H : ℝ} {g : ℝ → ℝ} {G : ℝ × ℝ → RealLinearMaps d}

/-- A move carries the open strip into itself. -/
theorem IsHeightMove.movePoint_mem_openStrip {x : ℝ × ℝ} (hx : x ∈ openStrip) :
    movePoint g x ∈ openStrip :=
  ⟨hx.1, trivial⟩

/-- **A moved invertible gauge** is one. -/
theorem IsInvertibleGauge.comp_move (hG : IsInvertibleGauge H G) (hg : IsHeightMove h H g)
    (hh : 1 / 5 ≤ h) (hH : 1 / 5 ≤ H) : IsInvertibleGauge h fun x => G (movePoint g x) := by
  obtain ⟨M, hM⟩ := hg.exists_deriv_le
  have key : ∀ {N : ℝ × ℝ → RealLinearMaps d}, Punctured.IsScaledGauge ({0, H} : Finset ℝ) N →
      Punctured.IsScaledGauge ({0, h} : Finset ℝ) fun x => N (movePoint g x) := fun {N} hN => by
    have hmv : ContDiff ℝ ∞ (movePoint g) :=
      contDiff_fst.prodMk (hg.contDiff.comp contDiff_snd)
    refine ⟨hN.contDiffOn.comp hmv.contDiffOn hg.mapsTo_puncturedStrip, ?_, fun x hx he =>
      hN.edge _ (hg.mapsTo_puncturedStrip hx) he⟩
    obtain ⟨B, hB⟩ := hN.bounded
    refine ⟨max B (30 * B * (1 + |M|)), fun x hx => ?_⟩
    obtain ⟨b₀, b₁⟩ := hB _ (IsHeightMove.movePoint_mem_openStrip hx)
    refine ⟨b₀.trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
    set y := movePoint g x
    set A := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (deriv g x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hA : HasFDerivAt (movePoint g) A x :=
      hasFDerivAt_fst.prodMk ((hg.hasDerivAt x.2).comp_hasFDerivAt x hasFDerivAt_snd)
    have hy : Punctured.puncturedStrip ({0, H} : Finset ℝ) ∈ 𝓝 y :=
      mem_of_superset (isOpen_openStrip.mem_nhds (IsHeightMove.movePoint_mem_openStrip hx))
        fun z hz => Punctured.interior_strip_subset (Punctured.interior_strip_eq_openStrip ▸ hz)
    have hd := (((hN.contDiffOn.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt.comp x hA)
    rw [show (fun x => N (movePoint g x)) = N ∘ movePoint g from rfl, hd.fderiv]
    have hAn : ‖A‖ ≤ 1 + |M| := A.opNorm_le_bound (by positivity) fun e => by
      have h1 : |deriv g x.2| ≤ |M| := by
        rw [abs_of_pos (hg.deriv_pos _)]
        exact (hM _).trans (le_abs_self _)
      simp only [A, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        smul_apply, ContinuousLinearMap.coe_snd', Prod.norm_mk, Real.norm_eq_abs, smul_eq_mul,
        abs_mul, max_le_iff]
      have e₁ : |e.1| ≤ ‖e‖ := norm_fst_le e
      have e₂ : |e.2| ≤ ‖e‖ := norm_snd_le e
      constructor
      · nlinarith [mul_nonneg (abs_nonneg M) (norm_nonneg e)]
      · nlinarith [mul_le_mul h1 e₂ (abs_nonneg _) (abs_nonneg M), norm_nonneg e]
    obtain ⟨hs0, -, -⟩ := Punctured.scale_spec ({0, h} : Finset ℝ) x
    obtain ⟨hS0, -, hSU⟩ := Punctured.scale_spec ({0, H} : Finset ℝ) y
    have hB0 : 0 ≤ B := (norm_nonneg _).trans b₀
    calc Punctured.scale ({0, h} : Finset ℝ) x * ‖(fderiv ℝ N y).comp A‖
        ≤ Punctured.scale ({0, h} : Finset ℝ) x * (‖fderiv ℝ N y‖ * ‖A‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hs0.le
      _ = (Punctured.scale ({0, h} : Finset ℝ) x * Punctured.unscale ({0, H} : Finset ℝ) y) *
            (Punctured.scale ({0, H} : Finset ℝ) y * ‖fderiv ℝ N y‖) * ‖A‖ := by
          linear_combination (-(Punctured.scale ({0, h} : Finset ℝ) x * ‖fderiv ℝ N y‖ * ‖A‖)) * hSU
      _ ≤ 30 * B * (1 + |M|) := mul_le_mul (mul_le_mul (hg.scale_mul_unscale_le hh hH x) b₁
          (mul_nonneg hS0.le (norm_nonneg (fderiv ℝ N y))) (by norm_num)) hAn (norm_nonneg _)
          (by positivity)
  exact ⟨key hG.gauge, key hG.inverse,
    fun x hx => hG.isUnit _ (IsHeightMove.movePoint_mem_openStrip hx)⟩

variable (hg : IsHeightMove h H g) (hh : 1 / 5 ≤ h) (hH : 1 / 5 ≤ H) (hG : IsInvertibleGauge H G)
  (hG' : IsInvertibleGauge h fun x => G (movePoint g x))

/-- A move carries the sections in the frame to those in the moved frame. -/
theorem moveSections_gaugeSections (η : RectangleW d hH) :
    moveSections hg hh hH (gaugeSections hH hG η) =
      gaugeSections hh hG' (moveSections hg hh hH η) := by
  refine Subtype.ext (Lp.ext ?_)
  rw [coe_moveSections]
  filter_upwards [coeFn_moveJets hg hh hH
      (gaugeSections hH hG η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ))),
    coeFn_gaugeSections hh hG' (moveSections hg hh hH η),
    ae_movePoint hg hh hH (coeFn_gaugeSections hH hG η),
    coeFn_moveJets hg hh hH (η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ))),
    Punctured.ae_mem_interior ({0, h} : Finset ℝ)] with x h₁ h₂ h₃ h₄ hx
  rw [h₁, h₂, h₃, coe_moveSections, h₄]
  have hy : movePoint g x ∈ openStrip := IsHeightMove.movePoint_mem_openStrip
    (Punctured.interior_strip_eq_openStrip ▸ hx)
  set j := (η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ))) (movePoint g x)
  set y := movePoint g x with hydef
  have hd : HasFDerivAt (fun x => G (movePoint g x)) ((fderiv ℝ G y).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (deriv g x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ))) x :=
    ((hG.gauge.contDiffOn.contDiffAt (mem_of_superset (isOpen_openStrip.mem_nhds hy)
      fun z hz => Punctured.interior_strip_subset
        (Punctured.interior_strip_eq_openStrip ▸ hz))).differentiableAt
      (by simp)).hasFDerivAt.comp x
      (hasFDerivAt_fst.prodMk ((hg.hasDerivAt x.2).comp_hasFDerivAt x hasFDerivAt_snd))
  have hs : Punctured.scale ({0, h} : Finset ℝ) x =
      moveRatio h H g x * Punctured.scale ({0, H} : Finset ℝ) y := by
    rw [moveRatio, mul_assoc, mul_comm (Punctured.unscale _ _),
      (Punctured.scale_spec ({0, H} : Finset ℝ) y).2.2, mul_one]
  have e₁ : fderiv ℝ (fun x => G (movePoint g x)) x (1, 0) = fderiv ℝ G y (1, 0) := by
    rw [hd.fderiv]
    simp
  have e₂ : fderiv ℝ (fun x => G (movePoint g x)) x (0, 1) =
      deriv g x.2 • fderiv ℝ G y (0, 1) := by
    rw [hd.fderiv, ← map_smul]
    simp
  simp only [Punctured.gaugeField, CR.gaugeJet_apply, e₁, e₂, hs, ← hydef, map_smul, smul_apply,
    smul_add, smul_smul]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show _ + _ = _ + _
  congr 1
  congr 1
  ring

/-- A move carries the right-hand sides in the frame to those in the moved frame. -/
theorem moveFields_gaugeFields (f : RectangleE d H) :
    moveFields hg hh hH (gaugeFields hH hG f) = gaugeFields hh hG' (moveFields hg hh hH f) := by
  refine Lp.ext ?_
  rw [coe_moveFields, coe_moveFields]
  filter_upwards [coeFn_moveTarget hg hh hH (gaugeFields hH hG f),
    coeFn_gaugeFields hh hG' (moveTarget hg hh hH f),
    ae_movePoint hg hh hH (coeFn_gaugeFields hH hG f), coeFn_moveTarget hg hh hH f]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, map_smul]

/-- The inverse isomorphisms of the fields, moved. -/
theorem moveFields_gaugeFields_symm (f : RectangleE d H) :
    moveFields hg hh hH ((gaugeFields hH hG).symm f) =
      (gaugeFields hh hG').symm (moveFields hg hh hH f) := by
  rw [ContinuousLinearEquiv.eq_symm_apply, ← moveFields_gaugeFields hg hh hH hG hG',
    ContinuousLinearEquiv.apply_symm_apply]

/-- The sections in the moved frame, moved back. -/
theorem moveSections_symm_gaugeSections (η : RectangleW d hh) :
    (moveSections hg hh hH).symm (gaugeSections hh hG' η) =
      gaugeSections hH hG ((moveSections hg hh hH).symm η) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, moveSections_gaugeSections hg hh hH hG hG',
    ContinuousLinearEquiv.apply_symm_apply]

/-- **A move carries an operator in a frame to the moved one in the moved frame.** -/
theorem moveOperator_gaugeOperator (D : RectangleW d hH →L[ℝ] RectangleE d H) :
    moveOperator hg hh hH (gaugeOperator hH hG D) =
      conjOperator (gaugeSections hh hG').symm (gaugeFields hh hG').symm
        (moveOperator hg hh hH D) := by
  refine ContinuousLinearMap.ext fun η => ?_
  rw [moveOperator_apply]
  show moveFields hg hh hH ((gaugeFields hH hG).symm
      (D (gaugeSections hH hG ((moveSections hg hh hH).symm η)))) =
    (gaugeFields hh hG').symm (moveOperator hg hh hH D (gaugeSections hh hG' η))
  rw [moveOperator_apply, moveFields_gaugeFields_symm hg hh hH hG hG',
    moveSections_symm_gaugeSections hg hh hH hG hG']

/-- **A move carries a border in a frame to the moved one in the moved frame.** -/
theorem moveBorder_gaugeBorder (b : RectangleBorder d hH) :
    moveBorder hg hh hH (gaugeBorder hH hG b) =
      conjBorder (gaugeSections hh hG').symm (gaugeFields hh hG').symm
        (moveBorder hg hh hH b) :=
  push_comm (gaugeBorderEquiv hH hG) (moveBorderEquiv hg hh hH) (moveBorderEquiv hg hh hH)
    (conjBorderEquiv (gaugeSections hh hG').symm (gaugeFields hh hG').symm)
    (fun w => moveFields_gaugeFields_symm hg hh hH hG hG' w)
    (fun u => (moveSections_symm_gaugeSections hg hh hH hG hG' u).symm) b

end FloerTheory.RectangleSigns

end
