/-
Kept signs of operators over a line for paths with other values and the other direction of time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Rebased
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Reflected
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedLines

/-!
# Kept signs of paths with other values

An isometry of the values carries signs which are kept by a turn to signs which are kept by the turn
of the other values.  The paths may also be read backwards.

## Main results

* `FurtherProofs.InstantonKnot.IsTurnedLine.turned`: **kept signs** on these paths.
* `FurtherProofs.InstantonKnot.IsTurnedLine.neg`: the opposite Green operator.
* `FurtherProofs.InstantonKnot.IsTurnedLine.comp_symm`: the Green operator of another static
  operator.
-/

open scoped BoundedContinuousFunction
open MeasureTheory
open FloerAnalysis (fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H H' 𝓧 : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {ε σ σ' : ℝ} (hε : ε * ε = 1) {hσ : σ * σ = 1} (hσ' : σ' * σ' = 1)
  {R : PathOperator H} {v : (H →L[ℝ] H)ˣ} {w : H →L[ℝ] H} {v' : (H' →L[ℝ] H')ˣ}
  {β : 𝓧 × ℤ → H →L[ℝ] H} {τ : 𝓧 × ℤ → 𝓧 × ℤ → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- Turned unknowns are carried to turned values. -/
private theorem turn_comm (h : IsTurn R (constTurn v) (.const ℝ w)) (f : SquarePaths H) :
    R (turnedUnknowns R (constTurn v) (.const ℝ w) f) =
      fibreMul volume 2 (constTurn v).1 (R f) := by
  rw [turnedUnknowns_apply]
  exact (h.comm f).symm

/-- Unknowns which are turned back are carried to values which are turned back. -/
private theorem turn_comm_inv (h : IsTurn R (constTurn v) (.const ℝ w)) (f : SquarePaths H) :
    R (turnedUnknowns R (constTurn v⁻¹) (.const ℝ (-(v⁻¹.1 * w * v⁻¹.1))) f) =
      fibreMul volume 2 (constTurn v⁻¹).1 (R f) := by
  have h1 : constTurn v⁻¹ = (constTurn v)⁻¹ := Units.ext rfl
  have h2 : (.const ℝ (-(v⁻¹.1 * w * v⁻¹.1)) : ℝ →ᵇ H →L[ℝ] H) =
      -((constTurn v)⁻¹.1 * .const ℝ w * (constTurn v)⁻¹.1) :=
    BoundedContinuousFunction.ext fun _ => rfl
  obtain ⟨f, rfl⟩ := h.unknowns.surjective f
  have h3 : turnedUnknowns R (constTurn v)⁻¹
      (-((constTurn v)⁻¹.1 * .const ℝ w * (constTurn v)⁻¹.1)) (h.unknowns f) = f :=
    h.unknowns.symm_apply_apply f
  have h4 : R (h.unknowns f) = fibreMul volume 2 (constTurn v).1 (R f) := turn_comm h f
  rw [h1, h2, h3, h4]
  exact ((turnValues (constTurn v)).symm_apply_apply (R f)).symm

/-- Turns from the turned unknowns. -/
private theorem isTurn_of_comm
    (h1 : ∀ f, R (turnedUnknowns R (constTurn v) (.const ℝ w) f) =
      fibreMul volume 2 (constTurn v).1 (R f))
    (h2 : ∀ f, R (turnedUnknowns R (constTurn v⁻¹) (.const ℝ (-(v⁻¹.1 * w * v⁻¹.1))) f) =
      fibreMul volume 2 (constTurn v⁻¹).1 (R f)) : IsTurn R (constTurn v) (.const ℝ w) := by
  simp only [turnedUnknowns_apply] at h1 h2
  refine ⟨fun f => (h1 f).symm, (constTurn v⁻¹).1, .const ℝ (-(v⁻¹.1 * w * v⁻¹.1)),
    fun _ => v.mul_inv, fun _ => v.inv_mul, fun _ => ?_, fun f => (h2 f).symm⟩
  change v.1 * -(v⁻¹.1 * w * v⁻¹.1) + w * v⁻¹.1 = 0
  rw [mul_neg, mul_assoc, Units.mul_inv_cancel_left, neg_add_cancel]

/-- The unknowns of the other paths are turned. -/
private theorem turnPath_turnedUnknowns (e : H ≃ₗᵢ[ℝ] H') (hv : ∀ x, v'.1 (e x) = e (v.1 x))
    {w' : H' →L[ℝ] H'} (hw : ∀ x, w' (e x) = e (w x)) (f : SquarePaths H) :
    turnedUnknowns ((turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv R)
      (constTurn v') (.const ℝ w') (turnPath hε e f) =
        turnPath hε e (turnedUnknowns R (constTurn v) (.const ℝ w) f) := by
  rw [turnedUnknowns_apply, turnedUnknowns_apply, map_add, conj_turnPath_apply,
    turnPath_fibreMul hε e (b := (constTurn v).1) (b' := (constTurn v').1) fun _ => hv,
    turnPath_fibreMul hε e (b := .const ℝ w) (b' := .const ℝ w') fun _ => hw]

/-- **Turns** of the other values. -/
private theorem IsTurn.turned (h : IsTurn R (constTurn v) (.const ℝ w)) (e : H ≃ₗᵢ[ℝ] H')
    (hv : ∀ x, v'.1 (e x) = e (v.1 x)) :
    IsTurn ((turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv R) (constTurn v')
      (.const ℝ (e.toContinuousLinearEquiv.conjContinuousAlgEquiv w)) := by
  have h1 {v : (H →L[ℝ] H)ˣ} {v' : (H' →L[ℝ] H')ˣ} {w : H →L[ℝ] H} {w' : H' →L[ℝ] H'}
      (h : ∀ f, R (turnedUnknowns R (constTurn v) (.const ℝ w) f) =
        fibreMul volume 2 (constTurn v).1 (R f)) (hv : ∀ x, v'.1 (e x) = e (v.1 x))
      (hw : ∀ x, w' (e x) = e (w x)) (f : SquarePaths H') :
      (turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv R (turnedUnknowns
        ((turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv R) (constTurn v')
          (.const ℝ w') f) = fibreMul volume 2 (constTurn v').1
            ((turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv R f) := by
    obtain ⟨f, rfl⟩ := (turnPath hε e).surjective f
    rw [turnPath_turnedUnknowns hε e hv hw, conj_turnPath_apply, h, conj_turnPath_apply,
      turnPath_fibreMul hε e (b := (constTurn v).1) (b' := (constTurn v').1) fun _ => hv]
  have h2 (x : H) : v'⁻¹.1 (e x) = e (v⁻¹.1 x) := by
    have h3 : v'.1 (e (v⁻¹.1 x)) = e x :=
      (hv _).trans (congrArg e (DFunLike.congr_fun v.mul_inv x))
    rw [← h3]
    exact DFunLike.congr_fun v'.inv_mul _
  have h3 (x : H) : e.toContinuousLinearEquiv.conjContinuousAlgEquiv w (e x) = e (w x) :=
    congrArg (fun x => e (w x)) (e.symm_apply_apply x)
  refine isTurn_of_comm (h1 (turn_comm h) hv h3) (h1 (v := v⁻¹) (v' := v'⁻¹)
    (w := -(v⁻¹.1 * w * v⁻¹.1))
    (w' := -(v'⁻¹.1 * e.toContinuousLinearEquiv.conjContinuousAlgEquiv w * v'⁻¹.1))
    (turn_comm_inv h) h2 fun x => ?_)
  simp only [neg_apply, mul_apply_eq_comp, h2, h3, map_neg]

variable [CompleteSpace H']

include hσ' in
/-- **Kept signs** on the other paths. -/
theorem IsTurnedLine.turned (h : IsTurnedLine hσ R β v w τ) (hσε : σ' = ε * σ) (e : H ≃ₗᵢ[ℝ] H')
    (hv : ∀ x, v'.1 (e x) = e (v.1 x)) :
    IsTurnedLine hσ' ((turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv R)
      (fun s => e.toContinuousLinearEquiv.conjContinuousAlgEquiv (β s)) v'
        (e.toContinuousLinearEquiv.conjContinuousAlgEquiv w) fun s t =>
          (τ s t).carried (turnPath hε e).toContinuousLinearEquiv
            (turnPath hε e).toContinuousLinearEquiv where
  toIsGreenLine := h.toIsGreenLine.turned hε hσ' hσε e
  isTurn := h.isTurn.turned hε e hv
  turnedLimit_eq x k := by
    have h1 : v' = Units.map (e.toContinuousLinearEquiv.conjContinuousAlgEquiv :
        (H →L[ℝ] H) →* H' →L[ℝ] H') v := Units.ext <| ContinuousLinearMap.ext fun x => by
      obtain ⟨x, rfl⟩ := e.surjective x
      exact (hv x).trans (congrArg (fun x => e (v.1 x)) (e.symm_apply_apply x)).symm
    rw [h.turnedLimit_eq, h1, map_mul, map_sub, map_mul]
    rfl
  keepsLine := by
    have h1 := h.keepsLine.conj (turnPath hε e).toContinuousLinearEquiv
      (turnPath hε e).toContinuousLinearEquiv
    simp only [carriedClass_turnPath_greenHull hε hσε e] at h1
    convert h1 using 1
    · refine ContinuousLinearEquiv.ext (funext fun f => ?_)
      obtain ⟨f, rfl⟩ := (turnPath hε e).surjective f
      refine (turnPath_turnedUnknowns hε e hv
        (fun x => congrArg (fun x => e (w x)) (e.symm_apply_apply x)) f).trans ?_
      exact congrArg (fun f => turnPath hε e (h.isTurn.unknowns f))
        ((turnPath hε e).symm_apply_apply f).symm
    · refine ContinuousLinearEquiv.ext (funext fun f => ?_)
      obtain ⟨f, rfl⟩ := (turnPath hε e).surjective f
      refine (turnPath_fibreMul hε e (b := (constTurn v).1) (b' := (constTurn v').1) (fun _ => hv)
        f).symm.trans ?_
      exact congrArg (fun f => turnPath hε e (turnValues (constTurn v) f))
        ((turnPath hε e).symm_apply_apply f).symm

omit [CompleteSpace H'] in
private theorem turnedUnknowns_neg (R : PathOperator H) (U : (ℝ →ᵇ H →L[ℝ] H)ˣ)
    (w : H →L[ℝ] H) : turnedUnknowns (-R) U (.const ℝ (-w)) = turnedUnknowns R U (.const ℝ w) := by
  have h1 : (.const ℝ (-w) : ℝ →ᵇ H →L[ℝ] H) = -.const ℝ w := rfl
  rw [turnedUnknowns, turnedUnknowns, h1, map_neg, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.comp_neg, neg_neg]

omit [CompleteSpace H'] in
/-- **The opposite Green operator.** -/
theorem IsTurnedLine.neg [CompleteSpace H] (h : IsTurnedLine hσ R β v w τ) :
    IsTurnedLine hσ (-R) (fun s => -β s) v (-w) τ := by
  have h1 : IsTurn (-R) (constTurn v) (.const ℝ (-w)) := by
    have h2 : -(v⁻¹.1 * -w * v⁻¹.1) = -(-(v⁻¹.1 * w * v⁻¹.1)) := by simp
    refine isTurn_of_comm (fun f => ?_) fun f => ?_
    · rw [turnedUnknowns_neg, neg_apply, turn_comm h.isTurn, neg_apply, map_neg]
    · rw [h2, turnedUnknowns_neg, neg_apply, turn_comm_inv h.isTurn, neg_apply, map_neg]
  refine ⟨h.toIsGreenLine.neg, h1, fun x k => ?_, ?_⟩
  · rw [h.turnedLimit_eq, mul_neg, neg_sub_neg, ← neg_mul, neg_sub]
  · simp only [greenHull_neg_neg]
    convert h.keepsLine using 1
    exact ContinuousLinearEquiv.ext (funext fun f =>
      DFunLike.congr_fun (turnedUnknowns_neg R (constTurn v) w) f)

section Rebased

variable {γ : H →L[ℝ] H} {G : SquarePaths H ≃L[ℝ] SquarePaths H}
  (hG : G.toContinuousLinearMap = greenOperator R (.const ℝ γ))
include hG

omit [CompleteSpace H'] in
/-- The turned unknowns over the other Green operator. -/
private theorem turnedUnknowns_comp_symm (hv : Commute v.1 γ)
    (h : ∀ f, R (turnedUnknowns R (constTurn v) (.const ℝ w) f) =
      fibreMul volume 2 (constTurn v).1 (R f)) (f : SquarePaths H) :
    turnedUnknowns (R ∘L G.symm.toContinuousLinearMap) (constTurn v) (.const ℝ w) (G f) =
      G (turnedUnknowns R (constTurn v) (.const ℝ w) f) := by
  have h1 (f : SquarePaths H) : G f = f + fibreMul volume 2 (.const ℝ γ) (R f) :=
    DFunLike.congr_fun hG f
  have h2 : (constTurn v).1 * .const ℝ γ = .const ℝ γ * (constTurn v).1 :=
    BoundedContinuousFunction.ext fun _ => hv.eq
  have h3 : (R ∘L G.symm.toContinuousLinearMap) (G f) = R f := congrArg R (G.symm_apply_apply f)
  rw [turnedUnknowns_apply, h3, h1, map_add, ← fibreMul_mul, h2, fibreMul_mul, ← h, h1,
    turnedUnknowns_apply]
  abel

omit [CompleteSpace H'] in
/-- **Kept signs** over the other Green operator. -/
theorem IsTurnedLine.comp_symm [CompleteSpace H] (h : IsTurnedLine hσ R β v w τ)
    (hv : Commute v.1 γ) :
    IsTurnedLine hσ (R ∘L G.symm.toContinuousLinearMap) (fun s => β s - γ) v w fun s t =>
      (τ s t).carried G (.refl ℝ _) := by
  have hv' : Commute v⁻¹.1 γ := hv.units_inv_left
  have h1 {v : (H →L[ℝ] H)ˣ} {w : H →L[ℝ] H} (hv : Commute v.1 γ)
      (h : ∀ f, R (turnedUnknowns R (constTurn v) (.const ℝ w) f) =
        fibreMul volume 2 (constTurn v).1 (R f)) (f : SquarePaths H) :
      (R ∘L G.symm.toContinuousLinearMap) (turnedUnknowns (R ∘L G.symm.toContinuousLinearMap)
        (constTurn v) (.const ℝ w) f) = fibreMul volume 2 (constTurn v).1
          ((R ∘L G.symm.toContinuousLinearMap) f) := by
    obtain ⟨f, rfl⟩ := G.surjective f
    rw [turnedUnknowns_comp_symm hG hv h]
    change R (G.symm (G _)) = fibreMul volume 2 _ (R (G.symm (G f)))
    rw [G.symm_apply_apply, G.symm_apply_apply, h]
  have h2 : IsTurn (R ∘L G.symm.toContinuousLinearMap) (constTurn v) (.const ℝ w) :=
    isTurn_of_comm (h1 hv (turn_comm h.isTurn))
      (h1 (v := v⁻¹) (w := -(v⁻¹.1 * w * v⁻¹.1)) hv' (turn_comm_inv h.isTurn))
  refine ⟨h.toIsGreenLine.comp_symm hG, h2, fun x k => ?_, ?_⟩
  · have h3 : v.1 * γ * v⁻¹.1 = γ := by rw [hv.eq, mul_assoc, v.mul_inv, mul_one]
    rw [h.turnedLimit_eq, mul_sub, sub_right_comm, sub_mul _ (v.1 * γ), h3]
  · have h3 := h.keepsLine.conj G (.refl ℝ _)
    simp only [carriedClass_refl_greenHull hG] at h3
    convert h3 using 1
    · refine ContinuousLinearEquiv.ext (funext fun f => ?_)
      obtain ⟨f, rfl⟩ := G.surjective f
      refine (turnedUnknowns_comp_symm hG hv (turn_comm h.isTurn) f).trans ?_
      exact congrArg (fun f => G (h.isTurn.unknowns f)) (G.symm_apply_apply f).symm
    · rfl

end Rebased

end FurtherProofs.InstantonKnot
