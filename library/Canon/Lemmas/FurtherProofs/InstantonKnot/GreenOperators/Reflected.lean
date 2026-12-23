/-
Coherent signs of operators over a line for paths with other values and the other direction of time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Rebased

/-!
# Paths with other values, and paths which are read backwards

An isometry of the values carries coherent signs of the operators `1 + b R` to such signs. The paths
may also be read backwards, if the operators over the line are, too: then no signs appear.

## Main definition

* `FurtherProofs.InstantonKnot.turnPath hε e`: the paths `t ↦ e (f (ε t))`, where `ε` is a sign.

## Main results

* `FurtherProofs.InstantonKnot.IsGreenLine.turned`: **coherent signs** on these paths.
* `FurtherProofs.InstantonKnot.IsGreenLine.neg`: the opposite Green operator.
-/

open scoped ContDiff BoundedContinuousFunction
open Set Filter MeasureTheory Topology
open FurtherProofs.PropertyP
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

private theorem measurePreserving_sign {ε : ℝ} (hε : ε * ε = 1) :
    MeasurePreserving (fun t : ℝ => ε * t) volume volume := by
  obtain rfl | rfl := mul_self_eq_one_iff.1 hε
  · simp only [one_mul]
    exact .id _
  · simpa only [neg_one_mul] using Measure.measurePreserving_neg (volume : Measure ℝ)

section Paths

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {ε : ℝ} (hε : ε * ε = 1)

private def turnMap (e : H ≃ₗᵢ[ℝ] H') : SquarePaths H →L[ℝ] SquarePaths H' :=
  (e : H →L[ℝ] H').compLpL 2 volume ∘L
    (Lp.compMeasurePreservingₗᵢ ℝ (ε * ·) (measurePreserving_sign hε)).toContinuousLinearMap

private theorem coeFn_turnMap (e : H ≃ₗᵢ[ℝ] H') (f : SquarePaths H) :
    turnMap hε e f =ᵐ[volume] fun t => e (f (ε * t)) := by
  filter_upwards [(e : H →L[ℝ] H').coeFn_compLpL (p := 2)
      (Lp.compMeasurePreservingₗᵢ ℝ (ε * ·) (measurePreserving_sign hε) f),
    Lp.coeFn_compMeasurePreserving f (measurePreserving_sign hε)] with t h1 h2
  exact h1.trans (congrArg e h2)

private theorem turnMap_turnMap (e : H ≃ₗᵢ[ℝ] H') (f : SquarePaths H) :
    turnMap hε e.symm (turnMap hε e f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_turnMap hε e.symm (turnMap hε e f),
    (measurePreserving_sign hε).quasiMeasurePreserving.ae (coeFn_turnMap hε e f)] with t h1 h2
  rw [h1, h2, e.symm_apply_apply, ← mul_assoc, hε, one_mul]

private theorem norm_turnMap_le (e : H ≃ₗᵢ[ℝ] H') (f : SquarePaths H) : ‖turnMap hε e f‖ ≤ ‖f‖ := by
  rw [← Lp.norm_compMeasurePreserving f (measurePreserving_sign hε)]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [coeFn_turnMap hε e f,
    Lp.coeFn_compMeasurePreserving f (measurePreserving_sign hε)] with t h1 h2
  rw [h1, h2, e.norm_map, Function.comp_apply]

/-- The paths `t ↦ e (f (ε t))`, where `ε` is a sign and `e` an isometry of the values. -/
def turnPath (e : H ≃ₗᵢ[ℝ] H') : SquarePaths H ≃ₗᵢ[ℝ] SquarePaths H' where
  toFun := turnMap hε e
  invFun := turnMap hε e.symm
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := turnMap_turnMap hε e
  right_inv := turnMap_turnMap hε e.symm
  norm_map' f := (norm_turnMap_le hε e f).antisymm
    ((congrArg norm (turnMap_turnMap hε e f)).symm.trans_le (norm_turnMap_le hε e.symm _))

theorem coeFn_turnPath (e : H ≃ₗᵢ[ℝ] H') (f : SquarePaths H) :
    turnPath hε e f =ᵐ[volume] fun t => e (f (ε * t)) :=
  coeFn_turnMap hε e f

theorem turnPath_symm (e : H ≃ₗᵢ[ℝ] H') : (turnPath hε e).symm = turnPath hε e.symm := rfl

/-- **Paths are cut** at the other times. -/
theorem turnPath_cutPath (e : H ≃ₗᵢ[ℝ] H') {θ θ' : ℝ →ᵇ ℝ} {c c' : ℝ} (hθ : ∀ t, θ' t = θ (ε * t))
    (hc : c' = ε * c) (f : SquarePaths H) :
    turnPath hε e (cutPath θ c f) = cutPath θ' c' (turnPath hε e f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_turnPath hε e (cutPath θ c f),
    (measurePreserving_sign hε).quasiMeasurePreserving.ae (coeFn_cutPath θ c f),
    coeFn_cutPath θ' c' (turnPath hε e f),
    (measurePreserving_add_right (volume : Measure ℝ) c').quasiMeasurePreserving.ae
      (coeFn_turnPath hε e f)] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4, hθ, map_smul, hc, mul_add, ← mul_assoc ε ε c, hε, one_mul]

/-- **Terms** on the other paths. -/
theorem turnPath_fibreMul (e : H ≃ₗᵢ[ℝ] H') {b : ℝ →ᵇ H →L[ℝ] H} {b' : ℝ →ᵇ H' →L[ℝ] H'}
    (hb : ∀ t x, b' t (e x) = e (b (ε * t) x)) (f : SquarePaths H) :
    turnPath hε e (fibreMul volume 2 b f) = fibreMul volume 2 b' (turnPath hε e f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_turnPath hε e (fibreMul volume 2 b f),
    (measurePreserving_sign hε).quasiMeasurePreserving.ae (coeFn_fibreMul b f),
    coeFn_fibreMul b' (turnPath hε e f), coeFn_turnPath hε e f] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4, hb]

/-- Operators are carried to the other paths. -/
theorem conj_turnPath_apply (e : H ≃ₗᵢ[ℝ] H') (R : PathOperator H) (f : SquarePaths H) :
    (turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv R (turnPath hε e f) =
      turnPath hε e (R f) :=
  congrArg (fun f => turnPath hε e (R f)) ((turnPath hε e).symm_apply_apply f)

/-- A function of the time, at the other times. -/
private def turnFunction {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (θ : ℝ →ᵇ X) : ℝ →ᵇ X :=
  θ.compContinuous ⟨(ε * ·), by fun_prop⟩

include hε in
private theorem turnFunction_mul {X : Type*} [PseudoMetricSpace X] (θ : ℝ →ᵇ X) (t : ℝ) :
    turnFunction ε θ (ε * t) = θ t :=
  congrArg θ ((mul_assoc ε ε t).symm.trans (by rw [hε, one_mul]))

/-- The term `b` on the other paths. -/
private def turnTerm (ε : ℝ) (e : H ≃ₗᵢ[ℝ] H') (b : ℝ →ᵇ H →L[ℝ] H) : ℝ →ᵇ H' →L[ℝ] H' :=
  (e.toContinuousLinearEquiv.conjContinuousAlgEquiv :
    (H →L[ℝ] H) →L[ℝ] H' →L[ℝ] H').compLeftContinuousBounded ℝ (turnFunction ε b)

private theorem turnTerm_apply (e : H ≃ₗᵢ[ℝ] H') (b : ℝ →ᵇ H →L[ℝ] H) (t : ℝ) :
    turnTerm ε e b t = e.toContinuousLinearEquiv.conjContinuousAlgEquiv (b (ε * t)) := rfl

/-- **Operators** on the other paths. -/
private theorem conj_greenOperator (e : H ≃ₗᵢ[ℝ] H') (R : PathOperator H) (b : ℝ →ᵇ H →L[ℝ] H) :
    (turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv (greenOperator R b) =
      greenOperator ((turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv R)
        (turnTerm ε e b) := by
  refine ContinuousLinearMap.ext fun f => ?_
  obtain ⟨f, rfl⟩ := (turnPath hε e).surjective f
  rw [conj_turnPath_apply]
  change turnPath hε e (f + fibreMul volume 2 b (R f)) = turnPath hε e f +
    fibreMul volume 2 (turnTerm ε e b)
      ((turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv R (turnPath hε e f))
  rw [map_add, turnPath_fibreMul hε e (b' := turnTerm ε e b), conj_turnPath_apply]
  intro t x
  exact congrArg (fun x => e (b (ε * t) x)) (e.symm_apply_apply x)

/-- **Green operators** on the other paths. -/
theorem IsGreen.turned {R : PathOperator H} (hR : IsGreen R) (e : H ≃ₗᵢ[ℝ] H') :
    IsGreen ((turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv R) where
  exists_norm_sub_le := by
    obtain ⟨C, hC⟩ := hR.exists_norm_sub_le
    refine ⟨C, fun θ c s hθ h1 hs f => ?_⟩
    obtain ⟨f, rfl⟩ := (turnPath hε e).surjective f
    have hc : c = ε * (ε * c) := by rw [← mul_assoc, hε, one_mul]
    have h2 (t : ℝ) := (turnFunction_mul hε θ t).symm
    have h3 (t : ℝ) : |deriv (turnFunction ε θ) t| ≤ s := by
      have h4 : HasDerivAt (turnFunction ε θ) (deriv θ (ε * t) * ε) t := by
        have h5 := (hasDerivAt_id t).const_mul ε
        rw [mul_one] at h5
        exact ((hθ.differentiable (by simp)) _).hasDerivAt.comp t h5
      have h5 : |ε| = 1 := by
        rcases mul_self_eq_one_iff.1 hε with h | h <;> simp [h]
      rw [h4.deriv, abs_mul, h5, mul_one]
      exact hs _
    have h4 := hC (turnFunction ε θ) (ε * c) s (hθ.comp (contDiff_const.mul contDiff_id))
      (fun t => h1 _) h3 f
    rwa [conj_turnPath_apply, ← turnPath_cutPath hε e h2 hc, ← turnPath_cutPath hε e h2 hc,
      conj_turnPath_apply, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  mem_approximable {θ} hθ := by
    have h1 : HasCompactSupport (turnFunction ε θ) := by
      have h2 : IsUnit ε := .of_mul_eq_one _ hε
      exact hθ.comp_homeomorph (Homeomorph.mulLeft₀ ε h2.ne_zero)
    have h2 : cutPath θ 0 ∘L (turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv R =
        (turnPath hε e).toContinuousLinearEquiv.toContinuousLinearMap ∘L
          (cutPath (turnFunction ε θ) 0 ∘L R) ∘L
            (turnPath hε e).toContinuousLinearEquiv.symm.toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun f => ?_
      exact (turnPath_cutPath hε e (fun t => (turnFunction_mul hε θ t).symm)
        (mul_zero ε).symm _).symm
    rw [h2]
    exact comp_mem_approximable _ (mem_approximable_comp (hR.mem_approximable h1) _)

/-- Operators with given limits on the other paths. -/
private theorem conj_mem_greenHull {R T : PathOperator H} {σ σ' : ℝ} {β₀ β₁ : H →L[ℝ] H}
    (hσ : σ' = ε * σ) (e : H ≃ₗᵢ[ℝ] H') (hT : T ∈ greenHull σ R β₀ β₁) :
    (turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv T ∈
      greenHull σ' ((turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv R)
        (e.toContinuousLinearEquiv.conjContinuousAlgEquiv β₀)
        (e.toContinuousLinearEquiv.conjContinuousAlgEquiv β₁) := by
  obtain ⟨_, ⟨b, h₀, h₁, rfl⟩, hK⟩ := hT
  have h1 (t : ℝ) : turnTerm ε e b (σ' * t) =
      e.toContinuousLinearEquiv.conjContinuousAlgEquiv (b (σ * t)) := by
    rw [turnTerm_apply, hσ, ← mul_assoc, ← mul_assoc, hε, one_mul]
  have h2 := e.toContinuousLinearEquiv.conjContinuousAlgEquiv.continuous
  refine ⟨_, ⟨turnTerm ε e b, ?_, ?_, rfl⟩, ?_⟩
  · simp only [h1]
    exact (h2.tendsto _).comp h₀
  · simp only [h1]
    exact (h2.tendsto _).comp h₁
  · rw [← conj_greenOperator, ← map_sub]
    exact comp_mem_approximable _ (mem_approximable_comp hK _)

theorem carriedClass_turnPath_greenHull {σ σ' : ℝ} (hσ : σ' = ε * σ) (e : H ≃ₗᵢ[ℝ] H')
    (R : PathOperator H) (β₀ β₁ : H →L[ℝ] H) : carriedClass (turnPath hε e).toContinuousLinearEquiv
      (turnPath hε e).toContinuousLinearEquiv (greenHull σ R β₀ β₁) =
        greenHull σ' ((turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv R)
          (e.toContinuousLinearEquiv.conjContinuousAlgEquiv β₀)
          (e.toContinuousLinearEquiv.conjContinuousAlgEquiv β₁) := by
  refine Set.ext fun T => ⟨fun hT => ?_, fun hT => ?_⟩
  · have h1 := conj_mem_greenHull hε hσ e hT
    have h2 : (turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv
        ((turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv.symm T) = T :=
      (turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv.apply_symm_apply T
    exact h2 ▸ h1
  · have h2 := conj_mem_greenHull hε (σ' := σ) (by rw [hσ, ← mul_assoc, hε, one_mul]) e.symm hT
    have h3 (β : H →L[ℝ] H) : e.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv
        (e.toContinuousLinearEquiv.conjContinuousAlgEquiv β) = β :=
      e.toContinuousLinearEquiv.conjContinuousAlgEquiv.symm_apply_apply β
    have h4 : (turnPath hε e.symm).toContinuousLinearEquiv.conjContinuousAlgEquiv
        ((turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv R) = R :=
      (turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv.symm_apply_apply R
    rwa [h3, h3, h4] at h2

end Paths

variable {H H' 𝓛 : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H'] {ε σ σ' : ℝ} (hε : ε * ε = 1)
  {hσ : σ * σ = 1} (hσ' : σ' * σ' = 1) {R : PathOperator H} {β : 𝓛 → H →L[ℝ] H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

include hσ' in
/-- **Coherent signs** on the other paths. -/
theorem IsGreenLine.turned (h : IsGreenLine hσ R β τ) (hσε : σ' = ε * σ) (e : H ≃ₗᵢ[ℝ] H') :
    IsGreenLine hσ' ((turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv R)
      (fun s => e.toContinuousLinearEquiv.conjContinuousAlgEquiv (β s)) fun s t =>
        (τ s t).carried (turnPath hε e).toContinuousLinearEquiv
          (turnPath hε e).toContinuousLinearEquiv := by
  have h1 (s : 𝓛) : (greenOperator
      ((turnPath hε e).toContinuousLinearEquiv.conjContinuousAlgEquiv R)
        (.const ℝ (e.toContinuousLinearEquiv.conjContinuousAlgEquiv (β s)))).IsInvertible := by
    have h2 : turnTerm ε e (.const ℝ (β s)) =
      .const ℝ (e.toContinuousLinearEquiv.conjContinuousAlgEquiv (β s)) := rfl
    rw [← h2, ← conj_greenOperator, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
    exact .comp ⟨_, rfl⟩ (.comp (h.isInvertible s) ⟨_, rfl⟩)
  refine ⟨h.isGreen.turned hε e, h1, h.isSignedLine.carried (fun r s t => .of_forall fun a =>
    ((h.isGreen.turned hε e).isGlueing hσ' a (h1 r) (h1 s) (h1 t)).hull) (fun s t T hT => ?_)
      (.of_forall fun a η hη => .of_forall fun r => Pieces.IsCarried.isNearlyCarried ?_ hη.le)⟩
  · rwa [← carriedClass_turnPath_greenHull hε hσε e] at hT
  · have h2 (x t : ℝ) : neckPath (σ' / r) x t = neckPath (σ / r) x (ε * t) :=
      congrArg (fun y => neckLeft (y + x)) (by rw [hσε]; ring)
    have h3 (x t : ℝ) : neckPath (-σ' / r) x t = neckPath (-σ / r) x (ε * t) :=
      congrArg (fun y => neckLeft (y + x)) (by rw [hσε]; ring)
    have h4 (c : ℝ) : σ' * c = ε * (σ * c) := by rw [hσε, mul_assoc]
    have h5 (f : SquarePaths H) : (timePieces hσ' a r).cut (turnPath hε e f) =
        Prod.map (turnPath hε e) (turnPath hε e) ((timePieces hσ a r).cut f) :=
      Prod.ext (turnPath_cutPath hε e (h2 _) (mul_zero ε).symm f).symm
        (turnPath_cutPath hε e (h3 _) (h4 _) f).symm
    have h6 (f : SquarePaths H × SquarePaths H) :
        (timePieces hσ' a r).glue (Prod.map (turnPath hε e) (turnPath hε e) f) =
          turnPath hε e ((timePieces hσ a r).glue f) :=
      ((map_add (turnPath hε e) _ _).trans (congrArg₂ (· + ·)
        (turnPath_cutPath hε e (h2 _) (mul_zero ε).symm f.1)
          (turnPath_cutPath hε e (h3 _) (by rw [h4, mul_neg]) f.2))).symm
    exact ⟨h5, h5, h6, h6⟩

omit [CompleteSpace H'] in
/-- Opposite terms for the opposite Green operator. -/
theorem greenOperator_neg_neg (R : PathOperator H) (b : ℝ →ᵇ H →L[ℝ] H) :
    greenOperator (-R) (-b) = greenOperator R b := by
  rw [greenOperator, greenOperator, map_neg, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.comp_neg, neg_neg]

omit [CompleteSpace H'] in
private theorem greenOperators_neg (σ : ℝ) (R : PathOperator H) (β₀ β₁ : H →L[ℝ] H) :
    greenOperators σ (-R) (-β₀) (-β₁) = greenOperators σ R β₀ β₁ := by
  refine Set.ext fun K => ⟨?_, ?_⟩
  · rintro ⟨b, h₀, h₁, rfl⟩
    refine ⟨-b, by simpa using h₀.neg, by simpa using h₁.neg, ?_⟩
    rw [← greenOperator_neg_neg R, neg_neg]
  · rintro ⟨b, h₀, h₁, rfl⟩
    exact ⟨-b, h₀.neg, h₁.neg, (greenOperator_neg_neg R b).symm⟩

omit [CompleteSpace H'] in
/-- Operators with opposite limits for the opposite Green operator. -/
theorem greenHull_neg_neg (σ : ℝ) (R : PathOperator H) (β₀ β₁ : H →L[ℝ] H) :
    greenHull σ (-R) (-β₀) (-β₁) = greenHull σ R β₀ β₁ :=
  congrArg _ (greenOperators_neg σ R β₀ β₁)

/-- **The opposite Green operator.** -/
theorem IsGreenLine.neg (h : IsGreenLine hσ R β τ) :
    IsGreenLine hσ (-R) (fun s => -β s) τ where
  isGreen := by
    obtain ⟨C, hC⟩ := h.isGreen.exists_norm_sub_le
    refine ⟨⟨C, fun θ c s hθ h1 h2 f => ?_⟩, fun hθ => ?_⟩
    · rw [neg_apply, neg_apply, map_neg, neg_sub_neg, norm_sub_rev]
      exact hC θ c s hθ h1 h2 f
    · rw [ContinuousLinearMap.comp_neg]
      exact neg_mem (h.isGreen.mem_approximable hθ)
  isInvertible s := by
    have h1 := greenOperator_neg_neg R (.const ℝ (β s))
    exact h1 ▸ h.isInvertible s
  isSignedLine := by simpa only [greenHull_neg_neg] using h.isSignedLine

end FurtherProofs.InstantonKnot
