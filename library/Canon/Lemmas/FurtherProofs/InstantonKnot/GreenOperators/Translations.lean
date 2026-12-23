/-
Operators with a Green operator over a line which are moved in the time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.KeptSigns

/-!
# Translations in the time

Translations in the time carry operators `1 + b R` to such operators with the same signs.  So it
does not matter where paths are cut.  If the time is read backwards, then paths are cut in the same
way, and the pieces change their places.

## Main definitions

* `FurtherProofs.InstantonKnot.movePath c`: paths are moved by the time `c`.
* `FurtherProofs.InstantonKnot.timeTranslations H`: the translations in the time.

## Main results

* `FurtherProofs.InstantonKnot.IsGreenLine.areKept`: translations keep coherent signs.
* `FurtherProofs.InstantonKnot.areMoved_timePieces`: the place of the first cut does not matter.
* `FurtherProofs.InstantonKnot.areMoved_swap_timePieces`: **paths which are read backwards**.
* `FurtherProofs.InstantonKnot.IsGreenLine.multiplies`: signs multiply for each place of the cut.
-/

open scoped BoundedContinuousFunction
open Set Filter MeasureTheory
open FurtherProofs.PropertyP
open FloerAnalysis (fibreMul)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Move

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Paths are moved by the time `c`. -/
def movePath (c : ℝ) : SquarePaths H ≃ₗᵢ[ℝ] SquarePaths H :=
  have h (c : ℝ) (f : SquarePaths H) : cutPath 1 (-c) (cutPath 1 c f) = f :=
    (cutPath_cutPath (fun _ => (one_mul (1 : ℝ)).symm) (neg_add_cancel c) f).trans (cutPath_one f)
  { toFun := cutPath 1 c
    invFun := cutPath 1 (-c)
    map_add' := map_add _
    map_smul' := map_smul _
    left_inv := h c
    right_inv := fun f => by simpa using h (-c) f
    norm_map' := fun f => by
      have h1 (c : ℝ) (f : SquarePaths H) : ‖cutPath 1 c f‖ ≤ ‖f‖ :=
        norm_cutPath_le (fun _ => abs_one.le) f
      exact (h1 c f).antisymm ((congrArg norm (h c f)).symm.trans_le (h1 _ _)) }

theorem movePath_apply (c : ℝ) (f : SquarePaths H) : movePath c f = cutPath 1 c f := rfl

/-- A path which is moved is cut off. -/
theorem cutPath_movePath {θ θ' : ℝ →ᵇ ℝ} {c c' d d' : ℝ} (h : ∀ t, θ' t = θ (t + d'))
    (hc : c' + d = d' + c) (f : SquarePaths H) :
    cutPath θ' c' (movePath d f) = movePath d' (cutPath θ c f) :=
  (cutPath_cutPath (fun _ => (mul_one _).symm) hc f).trans
    (cutPath_cutPath (fun t => (h t).trans (one_mul _).symm) rfl f).symm

end Move

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (H) in
/-- The translations in the time. -/
def timeTranslations : Set ((SquarePaths H ≃ₗᵢ[ℝ] SquarePaths H) ×
    (SquarePaths H ≃ₗᵢ[ℝ] SquarePaths H)) := range fun c => (movePath c, movePath c)

section Pieces

variable {σ : ℝ} (hσ : σ * σ = 1)

private theorem neckPath_eq {s b s' b' t t' : ℝ} (h : s * t + b = s' * t' + b') :
    neckPath s b t = neckPath s' b' t' := by
  rw [neckPath_apply, neckPath_apply, h]

private theorem isCarried_timePieces (a a' : ℝ) (r : Ioi (0 : ℝ)) :
    (timePieces (H := H) hσ a r).IsCarried (timePieces hσ a' r)
      (movePath (σ * (2 * a' - 2 * a))).toContinuousLinearEquiv
      (movePath (σ * (2 * a' - 2 * a))).toContinuousLinearEquiv
      ((movePath (σ * (2 * a' - 2 * a))).toContinuousLinearEquiv.prodCongr
        (movePath 0).toContinuousLinearEquiv)
      ((movePath (σ * (2 * a' - 2 * a))).toContinuousLinearEquiv.prodCongr
        (movePath 0).toContinuousLinearEquiv) := by
  have h0 (t : ℝ) : neckPath (σ / r) (2 * a' / r - 1) t =
      neckPath (σ / r) (2 * a / r - 1) (t + σ * (2 * a' - 2 * a)) :=
    neckPath_eq (by linear_combination -(2 * a' - 2 * a) / r * hσ)
  have h1 (u : SquarePaths H) : (timePieces hσ a' r).cut (movePath (σ * (2 * a' - 2 * a)) u) =
      (movePath (σ * (2 * a' - 2 * a)) ((timePieces hσ a r).cut u).1,
        movePath 0 ((timePieces hσ a r).cut u).2) :=
    Prod.ext (cutPath_movePath h0 (by ring) u)
      (cutPath_movePath (fun t => by rw [add_zero]) (by ring) u)
  have h2 (v : SquarePaths H × SquarePaths H) : (timePieces hσ a' r).glue
      (movePath (σ * (2 * a' - 2 * a)) v.1, movePath 0 v.2) =
        movePath (σ * (2 * a' - 2 * a)) ((timePieces hσ a r).glue v) :=
    (congrArg₂ (· + ·) (cutPath_movePath h0 (by ring) v.1) (cutPath_movePath (fun t =>
      neckPath_eq (by linear_combination (2 * a' - 2 * a) / r * hσ)) (by ring) v.2)).trans
        (map_add _ _ _).symm
  exact ⟨h1, h1, h2, h2⟩

private theorem isCarried_swap {σ' : ℝ} (hσ' : σ' * σ' = 1) (hσσ' : σ' = -σ) (a : ℝ)
    (r : Ioi (0 : ℝ)) :
    (timePieces (H := H) hσ a r).swap.IsCarried (timePieces hσ' a r)
      (movePath (σ * (2 * r - 4 * a))).toContinuousLinearEquiv
      (movePath (σ * (2 * r - 4 * a))).toContinuousLinearEquiv
      ((movePath (-(2 * a * σ))).toContinuousLinearEquiv.prodCongr
        (movePath (-(2 * a * σ))).toContinuousLinearEquiv)
      ((movePath (-(2 * a * σ))).toContinuousLinearEquiv.prodCongr
        (movePath (-(2 * a * σ))).toContinuousLinearEquiv) := by
  subst hσσ'
  have h1 (u : SquarePaths H) : (timePieces hσ' a r).cut (movePath (σ * (2 * r - 4 * a)) u) =
      (movePath (-(2 * a * σ)) ((timePieces hσ a r).cut u).2,
        movePath (-(2 * a * σ)) ((timePieces hσ a r).cut u).1) :=
    Prod.ext (cutPath_movePath (fun t => neckPath_eq (by linear_combination -2 * a / r * hσ))
      (by ring) u) (cutPath_movePath (fun t => neckPath_eq
        (by linear_combination 2 * a / r * hσ)) (by ring) u)
  have h2 (v : SquarePaths H × SquarePaths H) : (timePieces hσ' a r).glue
      (movePath (-(2 * a * σ)) v.1, movePath (-(2 * a * σ)) v.2) =
        movePath (σ * (2 * r - 4 * a)) ((timePieces hσ a r).glue v.swap) := by
    have hr : (r : ℝ) ≠ 0 := r.2.ne'
    refine (congrArg₂ (· + ·) (cutPath_movePath (fun t => neckPath_eq ?_) ?_ v.1)
      (cutPath_movePath (fun t => neckPath_eq ?_) ?_ v.2)).trans
        ((add_comm _ _).trans (map_add _ _ _).symm)
    · field_simp
      linear_combination (2 * r - 4 * a) * hσ
    · ring
    · field_simp
      linear_combination -(2 * r - 4 * a) * hσ
    · ring
  exact ⟨h1, h1, h2, h2⟩

/-- **The place of the first cut** does not matter. -/
theorem areMoved_timePieces (a a' : ℝ) :
    AreMoved atTop (timePieces hσ a) (timePieces hσ a') (timeTranslations H) :=
  ⟨_, mem_range_self _, _, mem_range_self _,
    .of_forall fun r => ⟨_, mem_range_self _, isCarried_timePieces hσ a a' r⟩⟩

/-- **Paths which are read backwards** are cut in the same way, and the pieces change their
places. -/
theorem areMoved_swap_timePieces {σ' : ℝ} (hσ' : σ' * σ' = 1) (hσσ' : σ' = -σ) (a : ℝ) :
    AreMoved atTop (fun r => (timePieces hσ a r).swap) (timePieces hσ' a) (timeTranslations H) :=
  ⟨_, mem_range_self _, _, mem_range_self _,
    .of_forall fun r => ⟨_, mem_range_self _, isCarried_swap hσ hσ' hσσ' a r⟩⟩

end Pieces

variable {R : SquarePaths H →L[ℝ] SquarePaths H} {σ : ℝ} {β₀ β₁ : H →L[ℝ] H}

theorem IsGreen.apply_movePath (hR : IsGreen R) (c : ℝ) (f : SquarePaths H) :
    R (movePath c f) = movePath c (R f) := by
  obtain ⟨C, hC⟩ := hR.exists_norm_sub_le
  have h1 := hC 1 c 0 contDiff_const (fun _ => abs_one.le) (fun t => ?_) f
  · rw [mul_zero, zero_mul] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  · rw [BoundedContinuousFunction.coe_one, Pi.one_def, deriv_const, abs_zero]

/-- Operators which are moved in the time. -/
theorem IsGreen.movePath_comp_mem_greenHull (hR : IsGreen R) (hσ : σ * σ = 1)
    {T : SquarePaths H →L[ℝ] SquarePaths H} (hT : T ∈ greenHull σ R β₀ β₁) (c : ℝ) :
    ((movePath (H := H) c).symm : SquarePaths H →L[ℝ] SquarePaths H) ∘L T ∘L
      (movePath (H := H) c : SquarePaths H →L[ℝ] SquarePaths H) ∈ greenHull σ R β₀ β₁ := by
  obtain ⟨_, ⟨b, h₀, h₁, rfl⟩, hK⟩ := hT
  have h1 (t : ℝ) : b (σ * (t + -(σ * c))) = b (σ * t - c) :=
    congrArg b (by linear_combination -c * hσ)
  refine ⟨greenOperator R (b.compContinuous ⟨(· - c), by fun_prop⟩), ⟨_, ?_, ?_, rfl⟩, ?_⟩
  · exact (h₀.comp (tendsto_atBot_add_const_right _ (-(σ * c)) tendsto_id)).congr h1
  · exact (h₁.comp (tendsto_atTop_add_const_right _ (-(σ * c)) tendsto_id)).congr h1
  · convert comp_mem_approximable ((movePath (H := H) c).symm : SquarePaths H →L[ℝ] SquarePaths H)
      (mem_approximable_comp hK (movePath (H := H) c : SquarePaths H →L[ℝ] SquarePaths H)) using 1
    refine ContinuousLinearMap.ext fun f => ?_
    have h2 := norm_fibreMul_cutPath_sub_le (b := b.compContinuous ⟨(· - c), by fun_prop⟩)
      (b' := b) (θ := 1) (c := c) le_rfl (fun _ => abs_one.le) (fun t _ => ?_) (R f)
    · rw [zero_mul] at h2
      have h3 := congrArg (movePath c f + ·) (sub_eq_zero.1 (norm_le_zero_iff.1 h2))
      refine congrArg ((movePath c).symm (T (movePath c f)) - ·) ?_ |>.trans (map_sub _ _ _).symm
      refine ((movePath c).symm_apply_apply _).symm.trans (congrArg (movePath c).symm ?_)
      refine (map_add _ _ _).trans (h3.symm.trans ?_)
      exact congrArg (movePath c f + fibreMul volume 2 b ·) (hR.apply_movePath c f).symm
    · exact (norm_eq_zero.2 (sub_eq_zero.2 (congrArg b (add_sub_cancel_right t c).symm))).le

variable [CompleteSpace H] {hσ : σ * σ = 1} {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- **Translations keep coherent signs.** -/
theorem IsGreenLine.areKept (h : IsGreenLine hσ R β τ) (s t : 𝓛) :
    AreKept (timeTranslations H) (greenHull σ R (β s) (β t)) (τ s t) := by
  rintro _ ⟨c, rfl⟩
  have h1 (f : SquarePaths H) : movePath (c / 2) (movePath (c / 2) f) = movePath c f :=
    cutPath_cutPath (fun _ => (one_mul (1 : ℝ)).symm) (add_halves c) f
  exact (h.isSignedLine.orients s t).keepsSigns (h.isSignedLine.isOperatorClass s t)
    (fun T hT => h.isGreen.movePath_comp_mem_greenHull hσ hT (c / 2)) h1 h1

/-- **Signs multiply**, wherever paths are cut first. -/
theorem IsGreenLine.multiplies (h : IsGreenLine hσ R β τ) (a : ℝ) (r s t : 𝓛) :
    Multiplies atTop (timePieces hσ a) 1 (greenHull σ R (β r) (β t)) (τ r t)
      (greenHull σ R (β r) (β s)) (τ r s) (greenHull σ R (β s) (β t)) (τ s t) := by
  obtain ⟨a', h1⟩ := (h.isSignedLine.multiplies r s t).exists
  exact h1.of_areMoved (isExhausting_timePieces hσ a') (areMoved_timePieces hσ a' a)
    (h.areKept r t) (h.areKept r s) (h.areKept s t)

end FurtherProofs.InstantonKnot
