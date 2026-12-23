/-
Inverting an operator which almost splits into two invertible ones.
-/
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Operators with a parametrix and operators in two pieces

An operator with an approximate inverse on both sides is invertible, with a bound for the inverse.
So is an operator which two pairs of cut-off and glueing maps almost split into two invertible
operators: the glued inverses are an approximate inverse.  This does not use that the operator is
a Fredholm operator of index zero.

## Main results

* `FurtherProofs.PropertyP.exists_equiv_of_parametrix`: the inverse from an approximate one.
* `FurtherProofs.PropertyP.exists_equiv_of_pieces`: two pieces.
-/

namespace FurtherProofs.PropertyP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **An operator with an approximate inverse on both sides is invertible.** -/
theorem exists_equiv_of_parametrix (D : E →L[ℝ] F) (P : F →L[ℝ] E)
    (hr : ∀ w, ‖D (P w) - w‖ ≤ 1 / 2 * ‖w‖) (hl : ∀ u, ‖P (D u) - u‖ ≤ 1 / 2 * ‖u‖) :
    ∃ D' : E ≃L[ℝ] F, (D' : E →L[ℝ] F) = D ∧ ∀ w, ‖D'.symm w‖ ≤ 2 * ‖P‖ * ‖w‖ := by
  have hinj : Function.Injective D := (injective_iff_map_eq_zero D).2 fun u hu => by
    have h := hl u
    rw [hu, map_zero, zero_sub, norm_neg] at h
    exact norm_le_zero_iff.1 (by linarith)
  have hsurj : Function.Surjective D := by
    have hn : ‖(1 : F →L[ℝ] F) - D.comp P‖ ≤ 1 / 2 :=
      ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => by
        have h := hr w
        rw [norm_sub_rev] at h
        simpa using h
    obtain ⟨U, hU⟩ : IsUnit (D.comp P) := by
      simpa using isUnit_one_sub_of_norm_lt_one (hn.trans_lt (by norm_num))
    intro w
    refine ⟨P ((↑U⁻¹ : F →L[ℝ] F) w), ?_⟩
    have h := congrArg (fun T : F →L[ℝ] F => T w) U.mul_inv
    rw [hU] at h
    exact h
  refine ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 hsurj), ContinuousLinearMap.ext fun _ => rfl, fun w => ?_⟩
  set D' := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 hsurj)
  have hw : D (D'.symm w) = w := D'.apply_symm_apply w
  have h := hl (D'.symm w)
  rw [hw] at h
  have h1 : ‖D'.symm w‖ ≤ ‖P w‖ + 1 / 2 * ‖D'.symm w‖ :=
    (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl h)
  have h2 := P.le_opNorm w
  linarith

variable {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂]

/-- Cut-off maps `cut`, `cutF` to a model and glueing maps `glue`, `glueF` back, of norm at most
`2`, which intertwine the operator `D` with that of the model up to `ε`. -/
structure IsPiece (D : E →L[ℝ] F) (D₁ : E₁ →L[ℝ] F₁) (cut : E →L[ℝ] E₁) (cutF : F →L[ℝ] F₁)
    (glue : E₁ →L[ℝ] E) (glueF : F₁ →L[ℝ] F) (ε : ℝ) : Prop where
  norm_glue (v : E₁) : ‖glue v‖ ≤ 2 * ‖v‖
  norm_cutF (w : F) : ‖cutF w‖ ≤ ‖w‖
  norm_glueF (w : F₁) : ‖glueF w‖ ≤ ‖w‖
  comm_cut (u : E) : ‖D₁ (cut u) - cutF (D u)‖ ≤ ε * ‖u‖
  comm_glue (v : E₁) : ‖D (glue v) - glueF (D₁ v)‖ ≤ ε * ‖v‖

omit [CompleteSpace E] [CompleteSpace F] in
/-- The two estimates of one piece. -/
private theorem IsPiece.estimate {D : E →L[ℝ] F} {D₁ : E₁ ≃L[ℝ] F₁} {cut : E →L[ℝ] E₁}
    {cutF : F →L[ℝ] F₁} {glue : E₁ →L[ℝ] E} {glueF : F₁ →L[ℝ] F} {ε c : ℝ}
    (h : IsPiece D (D₁ : E₁ →L[ℝ] F₁) cut cutF glue glueF ε) (hε : 0 ≤ ε)
    (hc : ∀ w, ‖D₁.symm w‖ ≤ c * ‖w‖)
    (hc0 : 0 ≤ c) :
    (∀ w, ‖glue (D₁.symm (cutF w))‖ ≤ 2 * c * ‖w‖) ∧
    (∀ w, ‖D (glue (D₁.symm (cutF w))) - glueF (cutF w)‖ ≤ ε * c * ‖w‖) ∧
      ∀ u, ‖glue (D₁.symm (cutF (D u))) - glue (cut u)‖ ≤ 2 * c * ε * ‖u‖ := by
  have h1 : ∀ w, ‖D₁.symm (cutF w)‖ ≤ c * ‖w‖ := fun w =>
    (hc _).trans (mul_le_mul_of_nonneg_left (h.norm_cutF w) hc0)
  refine ⟨fun w => ?_, fun w => ?_, fun u => ?_⟩
  · calc _ ≤ 2 * ‖D₁.symm (cutF w)‖ := h.norm_glue _
      _ ≤ 2 * (c * ‖w‖) := mul_le_mul_of_nonneg_left (h1 w) zero_le_two
      _ = _ := by ring
  · have h2 := h.comm_glue (D₁.symm (cutF w))
    rw [ContinuousLinearEquiv.coe_coe, D₁.apply_symm_apply] at h2
    exact h2.trans ((mul_le_mul_of_nonneg_left (h1 w) hε).trans_eq (by ring))
  · have h3 : D₁.symm (cutF (D u)) - cut u = -D₁.symm (D₁ (cut u) - cutF (D u)) := by
      rw [map_sub, D₁.symm_apply_apply]
      abel
    rw [← map_sub, h3]
    calc _ ≤ 2 * ‖-D₁.symm (D₁ (cut u) - cutF (D u))‖ := h.norm_glue _
      _ ≤ 2 * (c * (ε * ‖u‖)) := by
          rw [norm_neg]
          exact mul_le_mul_of_nonneg_left ((hc _).trans
            (mul_le_mul_of_nonneg_left (h.comm_cut u) hc0)) zero_le_two
      _ = _ := by ring

/-- **An operator in two pieces** with invertible models is invertible if the errors are small,
with a bound which only depends on those of the models. -/
theorem exists_equiv_of_pieces {D : E →L[ℝ] F} {D₁ : E₁ ≃L[ℝ] F₁} {D₂ : E₂ ≃L[ℝ] F₂}
    {cut₁ : E →L[ℝ] E₁} {cutF₁ : F →L[ℝ] F₁} {glue₁ : E₁ →L[ℝ] E} {glueF₁ : F₁ →L[ℝ] F}
    {cut₂ : E →L[ℝ] E₂} {cutF₂ : F →L[ℝ] F₂} {glue₂ : E₂ →L[ℝ] E} {glueF₂ : F₂ →L[ℝ] F} {ε c : ℝ}
    (h₁ : IsPiece D (D₁ : E₁ →L[ℝ] F₁) cut₁ cutF₁ glue₁ glueF₁ ε)
    (h₂ : IsPiece D (D₂ : E₂ →L[ℝ] F₂) cut₂ cutF₂ glue₂ glueF₂ ε)
    (hsum : ∀ u, glue₁ (cut₁ u) + glue₂ (cut₂ u) = u)
    (hsumF : ∀ w, glueF₁ (cutF₁ w) + glueF₂ (cutF₂ w) = w) (hε : 0 ≤ ε) (hc0 : 0 ≤ c)
    (hc₁ : ∀ w, ‖D₁.symm w‖ ≤ c * ‖w‖) (hc₂ : ∀ w, ‖D₂.symm w‖ ≤ c * ‖w‖)
    (hsmall : 8 * (c * ε) ≤ 1) :
    ∃ D' : E ≃L[ℝ] F, (D' : E →L[ℝ] F) = D ∧ ∀ w, ‖D'.symm w‖ ≤ 8 * c * ‖w‖ := by
  obtain ⟨a₁, b₁, d₁⟩ := h₁.estimate hε hc₁ hc0
  obtain ⟨a₂, b₂, d₂⟩ := h₂.estimate hε hc₂ hc0
  let P : F →L[ℝ] E := glue₁.comp ((D₁.symm : F₁ →L[ℝ] E₁).comp cutF₁) +
    glue₂.comp ((D₂.symm : F₂ →L[ℝ] E₂).comp cutF₂)
  have hP : ∀ w, P w = glue₁ (D₁.symm (cutF₁ w)) + glue₂ (D₂.symm (cutF₂ w)) := fun w => rfl
  have hPn : ‖P‖ ≤ 4 * c := P.opNorm_le_bound (by positivity) fun w => by
    rw [hP]
    linarith [(norm_add_le (glue₁ (D₁.symm (cutF₁ w))) (glue₂ (D₂.symm (cutF₂ w)))), a₁ w, a₂ w]
  have hr : ∀ w, ‖D (P w) - w‖ ≤ 1 / 2 * ‖w‖ := fun w => by
    have h : D (P w) - w = (D (glue₁ (D₁.symm (cutF₁ w))) - glueF₁ (cutF₁ w)) +
        (D (glue₂ (D₂.symm (cutF₂ w))) - glueF₂ (cutF₂ w)) := by
      rw [sub_add_sub_comm, hsumF, hP, map_add]
    rw [h]
    refine (norm_add_le _ _).trans ((add_le_add (b₁ w) (b₂ w)).trans ?_)
    nlinarith [norm_nonneg w]
  have hl : ∀ u, ‖P (D u) - u‖ ≤ 1 / 2 * ‖u‖ := fun u => by
    have h : P (D u) - u = (glue₁ (D₁.symm (cutF₁ (D u))) - glue₁ (cut₁ u)) +
        (glue₂ (D₂.symm (cutF₂ (D u))) - glue₂ (cut₂ u)) := by
      rw [sub_add_sub_comm, hsum, hP]
    rw [h]
    refine (norm_add_le _ _).trans ((add_le_add (d₁ u) (d₂ u)).trans ?_)
    nlinarith [norm_nonneg u]
  obtain ⟨D', hD', hb⟩ := exists_equiv_of_parametrix D P hr hl
  exact ⟨D', hD', fun w => (hb w).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w))⟩

end FurtherProofs.PropertyP
