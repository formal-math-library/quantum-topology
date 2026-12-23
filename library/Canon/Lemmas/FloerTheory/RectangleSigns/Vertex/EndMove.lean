/-
Gluings at an infinite end read at another height.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.HeightSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.StretchMove
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.MovedChart
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndPatching

/-!
# Windows at an infinite end and moves of the height

There are moves of the height that fix all late and all early times.  They commute exactly with
long windows at the infinite ends, so a potential patched there from two pieces is, read at the
other height, patched from the moved piece and the same strip.

## Main results

* `FloerTheory.RectangleSigns.exists_isHeightMove_fixed`: such moves.
* `FloerTheory.RectangleSigns.endPatching_move`: they commute with the windows.
* `FloerTheory.RectangleSigns.isPatched_moveOperator`: moved configurations are patched.
* `FloerTheory.RectangleSigns.moveBorder_inverse`: moving back.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs (sideShift sideCut sidePart side_of_lt side_support IsLeadMap)
open scoped ENNReal ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h H R : ℝ} {g : ℝ → ℝ} {hh : 1 / 5 ≤ h} {hH : 1 / 5 ≤ H}

/-- **There are moves that fix the late and the early times.** -/
theorem exists_isHeightMove_fixed (hH : 1 / 5 ≤ H) :
    ∃ (g : ℝ → ℝ) (R : ℝ), IsHeightMove (1 / 5) H g ∧ ∀ t, R ≤ |t| → g t = t := by
  obtain ⟨K, hK⟩ := GLUA.exists_bound_deriv_smoothTransition
  set δ := H - 1 / 5 with hδdef
  have hδ : 0 ≤ δ := by rw [hδdef]; linarith
  set L := 2 * δ * |K| + 1 with hLdef
  have hL : 0 < L := by rw [hLdef]; positivity
  set S := Real.smoothTransition
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  have hd : ∀ u, HasDerivAt S (deriv S u) u := fun u =>
    (hS.differentiable (by simp) u).hasDerivAt
  set g : ℝ → ℝ := fun t => t + δ * (S (20 * t - 1) - S ((t - 1) / L)) with hgdef
  have hhi : ∀ t, 1 + L ≤ t → g t = t := fun t ht => by
    simp only [g, S]
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le ((one_le_div hL).2 (by linarith))]
    ring
  have hlo : ∀ t ≤ 1 / 20, g t = t := fun t ht => by
    simp only [g, S]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)]
    ring
  refine ⟨g, 1 + L, ⟨contDiff_id.add (contDiff_const.mul
      ((hS.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
        (hS.comp ((contDiff_id.sub contDiff_const).div_const L)))),
    ⟨1 / 2, one_half_pos, fun t => ?_⟩, hlo, fun t ht => ?_,
    1 + L, 0, fun t ht => by rw [hhi t ht, add_zero]⟩, fun t ht => ?_⟩
  · have h1 : HasDerivAt (fun t => S (20 * t - 1)) (deriv S (20 * t - 1) * 20) t :=
      (hd _).comp t (by simpa using ((hasDerivAt_id t).const_mul 20).sub_const 1)
    have h2 : HasDerivAt (fun t => S ((t - 1) / L)) (deriv S ((t - 1) / L) * (1 / L)) t :=
      (hd _).comp t (by simpa using ((hasDerivAt_id t).sub_const 1).div_const L)
    rw [show deriv g t = 1 + δ * (deriv S (20 * t - 1) * 20 - deriv S ((t - 1) / L) * (1 / L)) from
      ((hasDerivAt_id t).add ((h1.sub h2).const_mul δ)).deriv]
    have h3 : 0 ≤ deriv S (20 * t - 1) := Real.smoothTransition.monotone.deriv_nonneg
    have h4 : δ * (deriv S ((t - 1) / L) * (1 / L)) ≤ 1 / 2 := by
      rw [mul_one_div, mul_div_assoc', div_le_iff₀ hL]
      nlinarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hK ((t - 1) / L)).trans
        (le_abs_self K))) hδ]
    nlinarith
  · rw [abs_le] at ht
    simp only [g, S]
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)]
    rw [hδdef]
    ring
  · rcases le_abs.1 ht with h | h
    · exact hhi t h
    · exact hlo t (by linarith)

/-- Sections with the same values are equal. -/
theorem rectangleSections_ext {ξ η : RectangleW d hh}
    (he : ∀ x ∈ puncturedStrip ({0, h} : Finset ℝ), rep ξ x = rep η x) : ξ = η := by
  refine sub_eq_zero.1 (eq_zero_of_rep_ae (by norm_num) (by norm_num) ?_)
  filter_upwards [ae_mem_puncturedStrip ({0, h} : Finset ℝ)] with x hx
  rw [map_sub, Pi.sub_apply, he x hx, sub_self, Pi.zero_apply]

/-- **Isomorphisms that commute with the maps of two patchings** carry patched operators to
patched ones, as finely up to a factor. -/
theorem isPatched_conjugate {X X₀ X' Y Y₀ Y' : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup X₀]
    [NormedSpace ℝ X₀] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    {P : FarFloer.Signs.Patching X X' X Y Y' Y} {P₀ : FarFloer.Signs.Patching X₀ X' X₀ Y₀ Y' Y₀}
    (S : X₀ ≃L[ℝ] X) (F : Y₀ ≃L[ℝ] Y) {L L₁ : X₀ →L[ℝ] Y₀} {M M₁ : X →L[ℝ] Y}
    {L₂ M₂ : X' →L[ℝ] Y'} {c η c₀ η₀ : ℝ} (hη : 0 ≤ η) (hp : P₀.IsPatched L L₁ L₂ c η)
    (hb : P.IsPatched M M₁ M₂ c₀ η₀) (w : ∀ x, S (P₀.cutW x) = P.cutW (S x))
    (w' : ∀ v, S (P₀.cutW' v) = P.cutW' v) (r : ∀ x, S (P₀.resW x) = P.resW (S x))
    (r' : ∀ x, P.resW' (S x) = P₀.resW' x) (e : ∀ f, F (P₀.cutE f) = P.cutE (F f))
    (e' : ∀ v, F (P₀.cutE' v) = P.cutE' v) (s : ∀ f, F (P₀.resE f) = P.resE (F f))
    (s' : ∀ f, P.resE' (F f) = P₀.resE' f) :
    P.IsPatched (F.toContinuousLinearMap ∘L L ∘L S.symm.toContinuousLinearMap)
      (F.toContinuousLinearMap ∘L L₁ ∘L S.symm.toContinuousLinearMap) L₂ c₀
      ((1 + ‖F.toContinuousLinearMap‖) * (1 + ‖S.symm.toContinuousLinearMap‖) * η) := by
  set a := ‖F.toContinuousLinearMap‖
  set b := ‖S.symm.toContinuousLinearMap‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hF : ∀ (y : Y₀) {t : ℝ}, 0 ≤ t → ‖y‖ ≤ η * ((1 + b) * t) →
      ‖F y‖ ≤ (1 + a) * (1 + b) * η * t := fun y t ht hy => by
    refine (F.toContinuousLinearMap.le_opNorm y).trans
      ((mul_le_mul_of_nonneg_left hy ha).trans ?_)
    nlinarith [mul_nonneg hη (mul_nonneg (show (0 : ℝ) ≤ 1 + b by linarith) ht)]
  have hS : ∀ x, η * ‖x‖ ≤ η * ((1 + b) * ‖S x‖) := fun x => by
    refine mul_le_mul_of_nonneg_left ?_ hη
    have h' : ‖x‖ ≤ b * ‖S x‖ := by simpa using S.symm.toContinuousLinearMap.le_opNorm (S x)
    nlinarith [norm_nonneg (S x)]
  refine ⟨hb.one_le, hb.cutW_le, hb.resW_le, hb.resE_le, fun x => ?_, fun v => ?_, fun x => ?_,
    fun x => ?_⟩
  · obtain ⟨u, rfl⟩ := S.surjective x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ← w,
      ContinuousLinearEquiv.symm_apply_apply, ← e, ← map_sub]
    exact hF _ (norm_nonneg _) ((hp.ins u).trans (hS u))
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ← w',
      ContinuousLinearEquiv.symm_apply_apply, ← e', ← map_sub]
    exact hF _ (norm_nonneg _) ((hp.ins' v).trans (mul_le_mul_of_nonneg_left
      (by nlinarith [norm_nonneg v]) hη))
  · obtain ⟨u, rfl⟩ := S.surjective x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ← r,
      ContinuousLinearEquiv.symm_apply_apply, ← s, ← map_sub]
    exact hF _ (norm_nonneg _) ((hp.res u).trans (hS u))
  · obtain ⟨u, rfl⟩ := S.surjective x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, r', s']
    refine (hp.res' u).trans ((hS u).trans ?_)
    nlinarith [mul_nonneg hη (mul_nonneg (show (0 : ℝ) ≤ 1 + b by linarith) (norm_nonneg (S u)))]

section Commute

variable {χ : ℝ → ℝ} {τ : ℝ} (hg : IsHeightMove h H g)
include hg

/-- A move commutes with a cut-off that it keeps, on sections. -/
theorem moveSections_shiftSections_self
    (hhc : IsShiftCut ({0, h} : Finset ℝ) ({0, h} : Finset ℝ) χ 0)
    (hHc : IsShiftCut ({0, H} : Finset ℝ) ({0, H} : Finset ℝ) χ 0)
    (hχ : ∀ t, χ (g t) = χ t) (ξ : RectangleW d hH) :
    moveSections hg hh hH (shiftSections hHc ξ) =
      shiftSections hhc (moveSections hg hh hH ξ) := by
  refine rectangleSections_ext fun x hx => ?_
  rw [rep_moveSections]
  simp only
  rw [FarFloer.Signs.rep_shiftSections hHc ξ (hg.mapsTo_puncturedStrip hx),
    FarFloer.Signs.rep_shiftSections hhc _ hx, rep_moveSections]
  simp [movePoint, moveTime, hχ]

/-- A move commutes with a cut-off that it keeps, on right-hand sides. -/
theorem moveFields_shiftValue_self
    (hhc : IsShiftCut ({0, h} : Finset ℝ) ({0, h} : Finset ℝ) χ 0)
    (hHc : IsShiftCut ({0, H} : Finset ℝ) ({0, H} : Finset ℝ) χ 0)
    (hχ : ∀ t, χ (g t) = χ t) (f : RectangleE d H) :
    moveFields hg hh hH (shiftValue hHc f) = shiftValue hhc (moveFields hg hh hH f) := by
  rw [coe_moveFields, coe_moveFields]
  refine Lp.ext ?_
  filter_upwards [coeFn_moveTarget hg hh hH (shiftValue hHc f),
    ae_movePoint hg hh hH (coeFn_shiftValue_smul hHc f),
    coeFn_shiftValue_smul hhc (moveTarget hg hh hH f),
    ae_moveTime (coeFn_moveTarget hg hh hH f) ({0, h} : Finset ℝ) 0] with x e₁ e₂ e₃ e₄
  rw [e₁, e₂, e₃, e₄]
  simp [moveTime, scaleRatio, movePoint, hχ, (scale_spec _ _).2.2, smul_smul]
  ring_nf

/-- A strip inserted where the move is the identity is moved to itself. -/
theorem moveSections_shiftSections_insert
    (hhc : IsShiftCut (∅ : Finset ℝ) ({0, h} : Finset ℝ) χ τ)
    (hHc : IsShiftCut (∅ : Finset ℝ) ({0, H} : Finset ℝ) χ τ)
    (hχ : ∀ t, χ (g t) = χ t) (hfix : ∀ t, χ t ≠ 0 → g t = t)
    (v : PuncturedSections d isSpaced_empty 4) :
    moveSections hg hh hH (shiftSections hHc v) = shiftSections hhc v := by
  refine rectangleSections_ext fun x hx => ?_
  rw [rep_moveSections]
  simp only
  rw [FarFloer.Signs.rep_shiftSections hHc v (hg.mapsTo_puncturedStrip hx),
    FarFloer.Signs.rep_shiftSections hhc v hx]
  show χ (g x.2) • rep v (moveTime τ (movePoint g x)) = _
  rcases eq_or_ne (χ x.2) 0 with h0 | h0
  · rw [hχ, h0, zero_smul, zero_smul]
  · rw [show movePoint g x = x from Prod.ext rfl (hfix _ h0), hχ]

/-- A strip right-hand side inserted where the move is the identity is moved to itself. -/
theorem moveFields_shiftValue_insert
    (hhc : IsShiftCut (∅ : Finset ℝ) ({0, h} : Finset ℝ) χ τ)
    (hHc : IsShiftCut (∅ : Finset ℝ) ({0, H} : Finset ℝ) χ τ)
    (hχ : ∀ t, χ (g t) = χ t) (hfix : ∀ t, χ t ≠ 0 → g t = t ∧ deriv g t = 1)
    (v : Lp (Fin d → ℂ) 4 (puncturedMeasure (∅ : Finset ℝ))) :
    moveFields hg hh hH (shiftValue hHc v) = shiftValue hhc v := by
  rw [coe_moveFields]
  refine Lp.ext ?_
  filter_upwards [coeFn_moveTarget hg hh hH (shiftValue hHc v),
    ae_movePoint hg hh hH (coeFn_shiftValue_smul hHc v), coeFn_shiftValue_smul hhc v]
    with x e₁ e₂ e₃
  rw [e₁, e₂, e₃, show (movePoint g x).2 = g x.2 from rfl, hχ]
  rcases eq_or_ne (χ x.2) 0 with h0 | h0
  · simp [h0]
  obtain ⟨hp, hd⟩ := hfix _ h0
  rw [show movePoint g x = x from Prod.ext rfl hp, hd, mul_one, moveRatio,
    show movePoint g x = x from Prod.ext rfl hp]
  simp only [scaleRatio, smul_smul]
  refine congrArg (· • _) ?_
  have hs := (scale_spec ({0, H} : Finset ℝ) x).2.2
  linear_combination scale ({0, h} : Finset ℝ) x * χ x.2 *
    unscale (∅ : Finset ℝ) (moveTime τ x) * hs

/-- What is taken out where the move is the identity is taken out of the moved section. -/
theorem shiftSections_moveSections_take
    (hhc : IsShiftCut ({0, h} : Finset ℝ) (∅ : Finset ℝ) χ τ)
    (hHc : IsShiftCut ({0, H} : Finset ℝ) (∅ : Finset ℝ) χ τ)
    (hfix : ∀ t, χ t ≠ 0 → g (t - τ) = t - τ) (ξ : RectangleW d hH) :
    (shiftSections hhc (moveSections hg hh hH ξ) : PuncturedSections d isSpaced_empty 4) =
      shiftSections hHc ξ := by
  refine sub_eq_zero.1 (eq_zero_of_rep_ae (by norm_num) (by norm_num) ?_)
  filter_upwards [ae_mem_puncturedStrip (∅ : Finset ℝ)] with x hx
  rw [map_sub, Pi.sub_apply, FarFloer.Signs.rep_shiftSections hhc _ hx,
    FarFloer.Signs.rep_shiftSections hHc _ hx, rep_moveSections, sub_eq_zero.2, Pi.zero_apply]
  rcases eq_or_ne (χ x.2) 0 with h0 | h0
  · rw [h0, zero_smul, zero_smul]
  · simp [movePoint, moveTime, hfix _ h0]

/-- What is taken out where the move is the identity is taken out of the moved right-hand side. -/
theorem shiftValue_moveFields_take
    (hhc : IsShiftCut ({0, h} : Finset ℝ) (∅ : Finset ℝ) χ τ)
    (hHc : IsShiftCut ({0, H} : Finset ℝ) (∅ : Finset ℝ) χ τ)
    (hfix : ∀ t, χ t ≠ 0 → g (t - τ) = t - τ ∧ deriv g (t - τ) = 1) (f : RectangleE d H) :
    (shiftValue hhc (moveFields hg hh hH f) :
        Lp (Fin d → ℂ) 4 (puncturedMeasure (∅ : Finset ℝ))) = shiftValue hHc f := by
  rw [coe_moveFields]
  refine Lp.ext ?_
  filter_upwards [coeFn_shiftValue_smul hhc (moveTarget hg hh hH f), coeFn_shiftValue_smul hHc f,
    ae_moveTime (coeFn_moveTarget hg hh hH f) (∅ : Finset ℝ) τ] with x e₁ e₂ e₃
  rw [e₁, e₂, e₃]
  rcases eq_or_ne (χ x.2) 0 with h0 | h0
  · simp [h0]
  obtain ⟨hp, hd⟩ := hfix _ h0
  have hp' : movePoint g (moveTime τ x) = moveTime τ x := Prod.ext rfl hp
  rw [moveRatio, hp', show deriv g (moveTime τ x).2 = 1 from hd, mul_one]
  simp only [scaleRatio, smul_smul]
  refine congrArg (· • _) ?_
  have hs := (scale_spec ({0, h} : Finset ℝ) (moveTime τ x)).2.2
  linear_combination χ x.2 * scale (∅ : Finset ℝ) x *
    unscale ({0, H} : Finset ℝ) (moveTime τ x) * hs

end Commute

section Windows

variable {σ : ℤˣ} {U T : ℝ}

/-- A move that fixes the times beyond a quarter of the window keeps its cut-offs and fixes the
side of the strip. -/
theorem side_move (hg : IsHeightMove h H g) (hfix : ∀ t, R ≤ |t| → g t = t)
    (hRT : 4 * R < T) (hU : T ≤ U) (hT : 4 ≤ T) :
    (∀ k t, sideCut σ U T k (g t) = sideCut σ U T k t ∧
      sidePart σ U T k (g t) = sidePart σ U T k t) ∧
    ∀ t, sideCut σ U T true t ≠ 0 ∨ sidePart σ U T true t ≠ 0 → g t = t ∧ deriv g t = 1 := by
  have hσ : ∀ t, ((σ : ℤ) : ℝ) * t ≤ |t| := fun t =>
    (le_abs_self _).trans_eq (by rw [abs_mul, FarFloer.Signs.abs_coe_units, one_mul])
  have hin : ∀ t, |t| ≤ R → ((σ : ℤ) : ℝ) * t < 2 * U - 3 * T / 2 := fun t ht => by
    linarith [hσ t]
  have hmem : ∀ t, |t| ≤ R → |g t| ≤ R := fun t ht => by
    rw [abs_le] at ht ⊢
    have h1 := hg.strictMono.monotone ht.1
    have h2 := hg.strictMono.monotone ht.2
    rw [hfix R (le_abs_self R)] at h2
    rw [hfix (-R) (by rw [abs_neg]; exact le_abs_self R)] at h1
    exact ⟨h1, h2⟩
  refine ⟨fun k t => ?_, fun t ht => ?_⟩
  · by_cases hRt : R ≤ |t|
    · rw [hfix t hRt]
      exact ⟨rfl, rfl⟩
    · obtain ⟨a, b, c, e⟩ := side_of_lt (σ := σ) (U := U) hT (hin t (not_le.1 hRt).le)
      obtain ⟨a', b', c', e'⟩ := side_of_lt (σ := σ) (U := U) hT
        (hin (g t) (hmem t (not_le.1 hRt).le))
      cases k
      · exact ⟨a'.trans a.symm, c'.trans c.symm⟩
      · exact ⟨b'.trans b.symm, e'.trans e.symm⟩
  · have hRt : R < |t| := by
      have := ht.elim (fun h => (side_support hT).2.1 h) fun h => (side_support hT).2.2.2 h
      linarith [hσ t]
    refine ⟨hfix t hRt.le, ?_⟩
    rw [EventuallyEq.deriv_eq (f := id) ((continuous_abs.continuousAt.eventually_mem
      (Ioi_mem_nhds hRt)).mono fun s hs => hfix s (le_of_lt hs)), deriv_id]

/-- **A window at the end commutes with a move that fixes it.** -/
theorem endPatching_move (hg : IsHeightMove h H g) (hfix : ∀ t, R ≤ |t| → g t = t)
    (hRT : 4 * R < T) (hU : T ≤ U) (hT : 4 ≤ T) (hF : IsFarBelow ({0, h} : Finset ℝ) T)
    (hF' : IsFarBelow ({0, H} : Finset ℝ) T) :
    let P := endPatching d 4 σ (isSpaced_pair hh) hU hT hF
    let P' := endPatching d 4 σ (isSpaced_pair hH) hU hT hF'
    (∀ x, moveSections hg hh hH (P'.cutW x) = P.cutW (moveSections hg hh hH x)) ∧
    (∀ v, moveSections hg hh hH (P'.cutW' v) = P.cutW' v) ∧
    (∀ x, moveSections hg hh hH (P'.resW x) = P.resW (moveSections hg hh hH x)) ∧
    (∀ x, P.resW' (moveSections hg hh hH x) = P'.resW' x) ∧
    (∀ f, moveFields hg hh hH (P'.cutE f) = P.cutE (moveFields hg hh hH f)) ∧
    (∀ v, moveFields hg hh hH (P'.cutE' v) = P.cutE' v) ∧
    (∀ f, moveFields hg hh hH (P'.resE f) = P.resE (moveFields hg hh hH f)) ∧
    ∀ f, P.resE' (moveFields hg hh hH f) = P'.resE' f := by
  obtain ⟨hk, hs⟩ := side_move (σ := σ) hg hfix hRT hU hT
  have hback : ∀ t, sidePart σ U T true (t + sideShift σ U) ≠ 0 →
      g (t - -sideShift σ U) = t - -sideShift σ U ∧ deriv g (t - -sideShift σ U) = 1 :=
    fun t ht => by rw [sub_neg_eq_add]; exact hs _ (Or.inr ht)
  exact ⟨moveSections_shiftSections_self hg (isShiftCut_endCut_main hU hT hF)
      (isShiftCut_endCut_main hU hT hF') fun t => (hk false t).1,
    moveSections_shiftSections_insert hg (isShiftCut_endCut_strip hU hT hF)
      (isShiftCut_endCut_strip hU hT hF') (fun t => (hk true t).1)
      fun t ht => (hs t (Or.inl ht)).1,
    moveSections_shiftSections_self hg (isShiftCut_endPart_main hU hT hF)
      (isShiftCut_endPart_main hU hT hF') fun t => (hk false t).2,
    shiftSections_moveSections_take hg (isShiftCut_endPart_strip hU hT hF)
      (isShiftCut_endPart_strip hU hT hF') fun t ht => (hback t ht).1,
    moveFields_shiftValue_self hg (isShiftCut_endCut_main hU hT hF)
      (isShiftCut_endCut_main hU hT hF') fun t => (hk false t).1,
    moveFields_shiftValue_insert hg (isShiftCut_endCut_strip hU hT hF)
      (isShiftCut_endCut_strip hU hT hF') (fun t => (hk true t).1) fun t ht => hs t (Or.inl ht),
    moveFields_shiftValue_self hg (isShiftCut_endPart_main hU hT hF)
      (isShiftCut_endPart_main hU hT hF') fun t => (hk false t).2,
    shiftValue_moveFields_take hg (isShiftCut_endPart_strip hU hT hF)
      (isShiftCut_endPart_strip hU hT hF') hback⟩

/-- **Moved configurations are patched**, as finely up to a factor. -/
theorem isPatched_moveOperator (hg : IsHeightMove h H g) (hfix : ∀ t, R ≤ |t| → g t = t)
    (hRT : 4 * R < T) (hU : T ≤ U) (hT : 4 ≤ T)
    (hF : IsFarBelow ({0, h} : Finset ℝ) T) (hF' : IsFarBelow ({0, H} : Finset ℝ) T)
    {L L₁ : RectangleW d hH →L[ℝ] RectangleE d H}
    {L₂ : PuncturedSections d isSpaced_empty 4 →L[ℝ]
      Lp (Fin d → ℂ) 4 (puncturedMeasure (∅ : Finset ℝ))}
    {c η : ℝ} (hη : 0 ≤ η)
    (hp : (endPatching d 4 σ (isSpaced_pair hH) hU hT hF').IsPatched L L₁ L₂ c η)
    {M M₁ : RectangleW d hh →L[ℝ] RectangleE d h}
    {M₂ : PuncturedSections d isSpaced_empty 4 →L[ℝ]
      Lp (Fin d → ℂ) 4 (puncturedMeasure (∅ : Finset ℝ))}
    {c₀ η₀ : ℝ} (hb : (endPatching d 4 σ (isSpaced_pair hh) hU hT hF).IsPatched M M₁ M₂ c₀ η₀) :
    (endPatching d 4 σ (isSpaced_pair hh) hU hT hF).IsPatched (moveOperator hg hh hH L)
      (moveOperator hg hh hH L₁) L₂ c₀
      ((1 + ‖(moveFields (d := d) hg hh hH).toContinuousLinearMap‖) *
        (1 + ‖(moveSections (d := d) hg hh hH).symm.toContinuousLinearMap‖) * η) := by
  obtain ⟨w₁, w₁', r₁, r₁', e₁, e₁', s₁, s₁'⟩ :=
    endPatching_move (σ := σ) (d := d) (hh := hh) (hH := hH) hg hfix hRT hU hT hF hF'
  exact isPatched_conjugate (moveSections hg hh hH) (moveFields hg hh hH) hη hp hb w₁ w₁' r₁ r₁' e₁
    e₁' s₁ s₁'

end Windows

/-- A move without displacement keeps borders. -/
theorem moveBorder_eq_self {e : ℝ → ℝ} (he : IsHeightMove h h e) (hid : ∀ t, e t = t)
    (b : RectangleBorder d hh) : moveBorder he hh hh b = b := by
  have hW : ∀ u, (moveSections (d := d) he hh hh).symm u = u := fun u =>
    (moveSections he hh hh).symm_apply_eq.2 (Subtype.ext
      ((moveJets_eq_self (hh := hh) he hid _).symm.trans (coe_moveSections he hh hh u).symm))
  have h₁ : (fun j => moveFields he hh hh (b.ψ j)) = b.ψ := funext fun j => by
    rw [coe_moveFields, moveTarget_eq_self (hh := hh) he hid]
  have h₂ : (fun u => b.Q ((moveSections he hh hh).symm u)) = b.Q := funext fun u =>
    congrArg b.Q (hW u)
  show (⟨b.m, b.n, fun j => moveFields he hh hh (b.ψ j),
    fun u => b.Q ((moveSections he hh hh).symm u), b.M⟩ : RectangleBorder d hh) = b
  rw [h₁, h₂]
  rfl

/-- **Moving there and back keeps borders.** -/
theorem moveBorder_inverse (hg : IsHeightMove h H g) :
    (∀ b : RectangleBorder d hh,
      moveBorder hg hh hH (moveBorder hg.inverse hH hh b) = b) ∧
    ∀ b : RectangleBorder d hH, moveBorder hg.inverse hH hh (moveBorder hg hh hH b) = b :=
  ⟨fun b => (moveBorder_comp hg hh hH hg.inverse hh b).trans
      (moveBorder_eq_self _ hg.invFun_apply b),
    fun b => (moveBorder_comp hg.inverse hH hh hg hH b).trans
      (moveBorder_eq_self _ hg.apply_invFun b)⟩

end FloerTheory.RectangleSigns

end
