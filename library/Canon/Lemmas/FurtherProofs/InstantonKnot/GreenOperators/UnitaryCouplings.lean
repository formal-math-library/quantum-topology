/-
Isometries of the values for coupled operators over a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedPartners
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.UnitaryTurns

/-!
# Unitary turns of coupled operators

An operator over a line is coupled to the adjoint of a second one.  Isometries of the values of the
second operator which come to rest carry the coupling along, and so they carry its static limits.

## Main definition

* `FurtherProofs.InstantonKnot.CoupledEnd.turned`: the limits after an isometry of the values.

## Main results

* `FurtherProofs.InstantonKnot.IsTurn.sum_of_forall_eq`: direct sums of turns which move.
* `FurtherProofs.InstantonKnot.IsUnitaryPath.coupledOperator_mem_greenHull`: **the limits of
  turned coupled operators.**
-/

open ContinuousLinearMap (adjoint)
open Filter MeasureTheory WithLp
open FloerAnalysis (fibreMul)
open scoped BoundedContinuousFunction Topology
open private exists_eq_termSum lpProd_fibreMul tendsto_termSum from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Sum
open private fibreMul_fibreMul from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedValues

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Sum

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace ℝ H₂] {R₁ : PathOperator H₁} {R₂ : PathOperator H₂} {γ₁ c₁ : ℝ →ᵇ H₁ →L[ℝ] H₁}
  {γ₂ c₂ : ℝ →ᵇ H₂ →L[ℝ] H₂} {γ c : ℝ →ᵇ WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)}

/-- Direct sums of turns which move act on the unknowns part by part. -/
private theorem lpProd_turnUnknowns_of_forall_eq (hγ : ∀ t, γ t = termSum (γ₁ t) (γ₂ t))
    (hc : ∀ t, c t = termSum (c₁ t) (c₂ t)) (f : SquarePaths (WithLp 2 (H₁ × H₂))) :
    lpProd H₁ H₂ volume (turnUnknowns (greenSum R₁ R₂) γ c f) =
      (turnUnknowns R₁ γ₁ c₁).prodMap (turnUnknowns R₂ γ₂ c₂) (lpProd H₁ H₂ volume f) := by
  rw [turnUnknowns_apply, map_add, lpProd_fibreMul hγ, lpProd_fibreMul hc, lpProd_greenSum]
  rfl

private theorem comm_sum (hγ : ∀ t, γ t = termSum (γ₁ t) (γ₂ t))
    (hc : ∀ t, c t = termSum (c₁ t) (c₂ t))
    (h₁ : ∀ f, fibreMul volume 2 γ₁ (R₁ f) = R₁ (turnUnknowns R₁ γ₁ c₁ f))
    (h₂ : ∀ f, fibreMul volume 2 γ₂ (R₂ f) = R₂ (turnUnknowns R₂ γ₂ c₂ f))
    (f : SquarePaths (WithLp 2 (H₁ × H₂))) :
    fibreMul volume 2 γ (greenSum R₁ R₂ f) =
      greenSum R₁ R₂ (turnUnknowns (greenSum R₁ R₂) γ c f) := by
  refine (lpProd H₁ H₂ volume).injective (Eq.trans ?_ (lpProd_greenSum _).symm)
  rw [lpProd_turnUnknowns_of_forall_eq hγ hc, lpProd_fibreMul hγ, lpProd_greenSum]
  exact Prod.ext (h₁ _) (h₂ _)

/-- **Direct sums of turns which move** are turns. -/
theorem IsTurn.sum_of_forall_eq (h₁ : IsTurn R₁ γ₁ c₁) (h₂ : IsTurn R₂ γ₂ c₂)
    (hγ : ∀ t, γ t = termSum (γ₁ t) (γ₂ t)) (hc : ∀ t, c t = termSum (c₁ t) (c₂ t)) :
    IsTurn (greenSum R₁ R₂) γ c where
  comm := comm_sum hγ hc h₁.comm h₂.comm
  exists_inverse := by
    obtain ⟨κ₁, d₁, a1, a2, a3, a4⟩ := h₁.exists_inverse
    obtain ⟨κ₂, d₂, b1, b2, b3, b4⟩ := h₂.exists_inverse
    obtain ⟨κ, hκ⟩ := exists_eq_termSum κ₁ κ₂
    obtain ⟨d, hd⟩ := exists_eq_termSum d₁ d₂
    refine ⟨κ, d, fun t => ?_, fun t => ?_, fun t => ?_, comm_sum hκ hd a4 b4⟩
    all_goals refine ContinuousLinearMap.ext fun x => ofLp_injective 2 ?_
    · rw [hγ, hκ]
      exact Prod.ext (DFunLike.congr_fun (a1 t) x.fst) (DFunLike.congr_fun (b1 t) x.snd)
    · rw [hγ, hκ]
      exact Prod.ext (DFunLike.congr_fun (a2 t) x.fst) (DFunLike.congr_fun (b2 t) x.snd)
    · rw [hγ, hκ, hc, hd]
      exact Prod.ext (DFunLike.congr_fun (a3 t) x.fst) (DFunLike.congr_fun (b3 t) x.snd)

end Sum

universe u

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The static limits of coupled operators after the isometry `g.1` of the values of the second
one. -/
def CoupledEnd.turned (g : (H₂ →L[ℝ] H₂) × (H₂ →L[ℝ] H₂)) (s : CoupledEnd H₁ H₂) :
    CoupledEnd H₁ H₂ :=
  ⟨s.β₁, unitaryLimit g s.β₂, adjoint g.1 ∘L s.n, adjoint g.1 ∘L s.n'⟩

private theorem path_turned (s : CoupledEnd H₁ H₂) {g : (H₂ →L[ℝ] H₂) × (H₂ →L[ℝ] H₂)}
    (h : g.1 ∘L adjoint g.1 = .id ℝ H₂) (κ : ℝ) (z : unitInterval) :
    termSum (.id ℝ H₁) g.1 ∘L (s.turned g).path κ z =
      termSum 0 (g.1 ∘L adjoint g.2 ∘L g.1) + s.path κ z ∘L termSum (.id ℝ H₁) g.1 := by
  refine CoupledEnd.termSum_comp_path (zero_add _).symm ?_ (congrArg (· ∘L s.n) h) ?_ κ z
  · change g.1 ∘L adjoint (adjoint g.1 ∘L (g.2 + s.β₂ ∘L g.1)) = _
    rw [ContinuousLinearMap.adjoint_comp, map_add, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add]
    exact congrArg (_ + ·) (congrArg (· ∘L adjoint s.β₂ ∘L g.1) h)
  · change .id ℝ H₁ ∘L adjoint (adjoint g.1 ∘L s.n') = _
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    rfl

variable {R₁ : PathOperator H₁} {R₂ : PathOperator H₂} {N N' : SquarePaths H₁ →L[ℝ] SquarePaths H₂}
  {b₁ : ℝ →ᵇ H₁ →L[ℝ] H₁} {b₂ : ℝ →ᵇ H₂ →L[ℝ] H₂} {κ : ℝ}

/-- Turned coupled operators are conjugate to the operators themselves. -/
private theorem comp_coupledOperator {γ c : ℝ →ᵇ H₂ →L[ℝ] H₂} (h : IsTurn R₂ γ c)
    (hγ : ∀ t x, ‖γ t x‖ = ‖x‖) {Γ C : ℝ →ᵇ WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)}
    (hΓ : ∀ t, Γ t = termSum ((.const ℝ (.id ℝ H₁) : ℝ →ᵇ H₁ →L[ℝ] H₁) t) (γ t))
    (hC : ∀ t, C t = termSum ((.const ℝ 0 : ℝ →ᵇ H₁ →L[ℝ] H₁) t) ((γ * adjointTerm c * γ) t)) :
    fibreMul volume 2 Γ ∘L coupledOperator R₁ R₂ (fibreMul volume 2 (adjointTerm γ) ∘L N)
        (fibreMul volume 2 (adjointTerm γ) ∘L N') b₁ (unitaryTerm γ c b₂) κ =
      coupledOperator R₁ R₂ N N' b₁ b₂ κ ∘L turnUnknowns (greenSum R₁ (adjoint R₂)) Γ C := by
  have h0 (f : SquarePaths H₂) : fibreMul volume 2 γ (fibreMul volume 2 (adjointTerm γ) f) = f :=
    fibreMul_fibreMul (DFunLike.congr_fun (h.mul_adjointTerm hγ)) f
  have h1 := h.adjoint_of_norm_eq hγ
  have h3 (f : SquarePaths H₁) : fibreMul volume 2 (.const ℝ (.id ℝ H₁)) f = f :=
    Lp.ext ((FloerAnalysis.coeFn_fibreMul _ _).mono fun _ h => h)
  have h3' (f : SquarePaths H₁) : fibreMul volume 2 (.const ℝ (0 : H₁ →L[ℝ] H₁)) f = 0 :=
    DFunLike.congr_fun (map_zero (fibreMul volume 2)) f
  have h2 (f : SquarePaths H₁) (g : SquarePaths H₂) :
      turnUnknowns (greenSum R₁ (adjoint R₂)) Γ C ((lpProd H₁ H₂ volume).symm (f, g)) =
        (lpProd H₁ H₂ volume).symm (f, turnUnknowns (adjoint R₂) γ (γ * adjointTerm c * γ) g) := by
    refine ((lpProd H₁ H₂ volume).eq_symm_apply).2
      ((lpProd_turnUnknowns_of_forall_eq hΓ hC _).trans ?_)
    rw [ContinuousLinearEquiv.apply_symm_apply]
    refine Prod.ext ?_ rfl
    exact (congrArg₂ (· + ·) (h3 f) (h3' _)).trans (add_zero f)
  have h4 (f : SquarePaths H₁) (g : SquarePaths H₂) := (lpProd_fibreMul hΓ _).trans
    (congrArg _ (lpProd_coupledOperator (R₁ := R₁) (R₂ := R₂) (b₁ := b₁) (b₂ := unitaryTerm γ c b₂)
      (N := fibreMul volume 2 (adjointTerm γ) ∘L N) (N' := fibreMul volume 2 (adjointTerm γ) ∘L N')
        (κ := κ) f g))
  have h5 (f : SquarePaths H₁) (g : SquarePaths H₂) := (congrArg (fun x => lpProd H₁ H₂ volume
    (coupledOperator R₁ R₂ N N' b₁ b₂ κ x)) (h2 f g)).trans (lpProd_coupledOperator _ _)
  have h6 (g : SquarePaths H₂) : adjoint (fibreMul volume 2 (adjointTerm γ) ∘L N') (adjoint R₂ g) =
      adjoint N' (adjoint R₂ (turnUnknowns (adjoint R₂) γ (γ * adjointTerm c * γ) g)) := by
    rw [h1.apply_turnUnknowns, ContinuousLinearMap.adjoint_comp, ← adjoint_fibreMul,
      ContinuousLinearMap.adjoint_adjoint]
    rfl
  have h7 (f : SquarePaths H₁) (g : SquarePaths H₂) : fibreMul volume 2 γ
      (greenOperator (adjoint R₂) (adjointTerm (unitaryTerm γ c b₂)) g +
        κ • (fibreMul volume 2 (adjointTerm γ) ∘L N) (R₁ f)) = greenOperator (adjoint R₂)
          (adjointTerm b₂) (turnUnknowns (adjoint R₂) γ (γ * adjointTerm c * γ) g) +
            κ • N (R₁ f) := by
    rw [map_add, map_smul, adjointTerm_unitaryTerm hγ]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun (h1.comp_unitaryTerm hγ) g)
      (congrArg (κ • ·) (h0 _))
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨⟨f, g⟩, rfl⟩ := (lpProd H₁ H₂ volume).symm.surjective x
  refine (lpProd H₁ H₂ volume).injective ((h4 f g).trans (Eq.trans ?_ (h5 f g).symm))
  exact Prod.ext ((h3 _).trans (congrArg (fun x => greenOperator R₁ b₁ f - κ • x) (h6 g))) (h7 f g)

omit [CompleteSpace H₁] in
/-- The limits of isometries beside the identity. -/
private theorem tendsto_besideIdentity {l : Filter ℝ} {γ c : ℝ →ᵇ H₂ →L[ℝ] H₂}
    {g : (H₂ →L[ℝ] H₂) × (H₂ →L[ℝ] H₂)} (h : Tendsto (fun t => (γ (1 * t), c (1 * t))) l (𝓝 g))
    {Γ C : ℝ →ᵇ WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)}
    (hΓ : ∀ t, Γ t = termSum ((.const ℝ (.id ℝ H₁) : ℝ →ᵇ H₁ →L[ℝ] H₁) t) (γ t))
    (hC : ∀ t, C t = termSum ((.const ℝ 0 : ℝ →ᵇ H₁ →L[ℝ] H₁) t) ((γ * adjointTerm c * γ) t)) :
    Tendsto (fun t => (Γ (1 * t), C (1 * t))) l
      (𝓝 (termSum (.id ℝ H₁) g.1, termSum 0 (g.1 ∘L adjoint g.2 ∘L g.1))) := by
  have h1 : Tendsto (fun t => γ (1 * t)) l (𝓝 g.1) := (continuous_fst.tendsto _).comp h
  have h2 : Tendsto (fun t => c (1 * t)) l (𝓝 g.2) := (continuous_snd.tendsto _).comp h
  have h3 := ((adjoint (𝕜 := ℝ) (E := H₂) (F := H₂)).continuous.tendsto g.2).comp h2
  simp only [hΓ, hC]
  exact (tendsto_termSum tendsto_const_nhds h1).prodMk_nhds
    (tendsto_termSum tendsto_const_nhds ((h1.mul h3).mul h1))

/-- **The limits of turned coupled operators.** -/
theorem IsUnitaryPath.coupledOperator_mem_greenHull {γ c : unitInterval → ℝ →ᵇ H₂ →L[ℝ] H₂}
    {g₀ g₁ : unitInterval → (H₂ →L[ℝ] H₂) × (H₂ →L[ℝ] H₂)} (h : IsUnitaryPath R₂ γ c g₀ g₁)
    {s t : CoupledEnd H₁ H₂} (hK : coupledOperator R₁ R₂ N N' b₁ b₂ κ ∈
      greenHull 1 (greenSum R₁ (adjoint R₂)) (s.path κ 1) (t.path κ 1)) (r : unitInterval) :
    coupledOperator R₁ R₂ (fibreMul volume 2 (adjointTerm (γ r)) ∘L N)
        (fibreMul volume 2 (adjointTerm (γ r)) ∘L N') b₁ (unitaryTerm (γ r) (c r) b₂) κ ∈
      greenHull 1 (greenSum R₁ (adjoint R₂)) ((s.turned (g₀ r)).path κ 1)
        ((t.turned (g₁ r)).path κ 1) := by
  have h1 {g : unitInterval → (H₂ →L[ℝ] H₂) × (H₂ →L[ℝ] H₂)}
      (h : IsUnitaryPath R₂ (fun r => .const ℝ (g r).1) (fun r => .const ℝ (g r).2) g g) :
      IsTurn (greenSum R₁ (adjoint R₂)) (.const ℝ (termSum (.id ℝ H₁) (g r).1))
        (.const ℝ (termSum 0 ((g r).1 ∘L adjoint (g r).2 ∘L (g r).1))) ∧
      (g r).1 ∘L adjoint (g r).1 = .id ℝ H₂ :=
    ⟨(isTurn_id R₁).sum ((h.isTurnPath.isTurn r).adjoint_of_norm_eq (h.norm_apply r)),
      DFunLike.congr_fun ((h.isTurnPath.isTurn r).mul_adjointTerm (h.norm_apply r)) 0⟩
  obtain ⟨Γ, hΓ⟩ := exists_eq_termSum (.const ℝ (.id ℝ H₁)) (γ r)
  obtain ⟨C, hC⟩ := exists_eq_termSum (.const ℝ (0 : H₁ →L[ℝ] H₁)) (γ r * adjointTerm (c r) * γ r)
  exact ((isTurn_id R₁).sum_of_forall_eq ((h.isTurnPath.isTurn r).adjoint_of_norm_eq
    (h.norm_apply r)) hΓ hC).mem_greenHull
      (tendsto_besideIdentity (h.isTurnPath.tendsto_atBot r) hΓ hC)
      (tendsto_besideIdentity (h.isTurnPath.tendsto_atTop r) hΓ hC) (h1 h.limit_atBot).1
      (h1 h.limit_atTop).1 (path_turned s (h1 h.limit_atBot).2 κ 1)
      (path_turned t (h1 h.limit_atTop).2 κ 1) hK
      (comp_coupledOperator (h.isTurnPath.isTurn r) (h.norm_apply r) hΓ hC)

end FurtherProofs.InstantonKnot
