/-
Coherent signs of operators over a line which act on a part of the values.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.KeptValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SlowClocks
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedSums

/-!
# Signs of operators on a part of the values

Let `H'` be a part of the Hilbert space `H`. Operators over a line with values in `H'` are operators
with values in `H` which do nothing off this part. So coherent signs of the ones are coherent signs
of the others.

## Main definition

* `FurtherProofs.InstantonKnot.partTerm J P b`: the terms `b` on a part of the values.

## Main result

* `FurtherProofs.InstantonKnot.IsTurnedLine.exists_part`: **coherent signs**.
-/

open scoped Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory WithLp
open FloerAnalysis (fibreMul coeFn_fibreMul)
open FurtherProofs.PropertyP

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {J : H' →L[ℝ] H} {P : H →L[ℝ] H'}

/-- The terms `b` on the part `H'` of the values. -/
def partTerm (J : H' →L[ℝ] H) (P : H →L[ℝ] H') (b : ℝ →ᵇ H' →L[ℝ] H') : ℝ →ᵇ H →L[ℝ] H :=
  (ContinuousLinearMap.compL ℝ H H' H J ∘L
    (ContinuousLinearMap.compL ℝ H H' H').flip P).compLeftContinuousBounded ℝ b

theorem partTerm_apply (b : ℝ →ᵇ H' →L[ℝ] H') (t : ℝ) : partTerm J P b t = J ∘L b t ∘L P := rfl

section Isometry

variable (hP : ∀ x, P (J x) = x) (hP1 : ‖P‖ ≤ 1) (hJ1 : ‖J‖ ≤ 1)

include hP hP1 hJ1

private theorem norm_apply_eq (x : H') : ‖J x‖ = ‖x‖ := by
  have h1 := J.le_of_opNorm_le hJ1 x
  have h2 := P.le_of_opNorm_le hP1 (J x)
  rw [hP] at h2
  linarith

/-- The part is orthogonal to the kernel of the projection. -/
private theorem inner_eq_zero (x : H') {y : H} (hy : P y = 0) : ⟪J x, y⟫ = 0 := by
  have h1 (t : ℝ) : 0 ≤ 2 * (t * ⟪J x, y⟫) + t ^ 2 * ‖y‖ ^ 2 := by
    have h2 := P.le_of_opNorm_le hP1 (J x + t • y)
    rw [map_add, hP, map_smul, hy, smul_zero, add_zero, one_mul] at h2
    have h3 := pow_le_pow_left₀ (norm_nonneg x) h2 2
    rw [norm_add_sq_real, norm_apply_eq hP hP1 hJ1, inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs] at h3
    linarith
  by_contra h2
  have h3 : 0 < ‖y‖ ^ 2 + 1 := by positivity
  have h4 := h1 (-⟪J x, y⟫ / (‖y‖ ^ 2 + 1))
  have h5 : 2 * (-⟪J x, y⟫ / (‖y‖ ^ 2 + 1) * ⟪J x, y⟫) +
      (-⟪J x, y⟫ / (‖y‖ ^ 2 + 1)) ^ 2 * ‖y‖ ^ 2 =
        -(⟪J x, y⟫ / (‖y‖ ^ 2 + 1)) ^ 2 * (‖y‖ ^ 2 + 2) := by
    field_simp
    ring
  rw [h5] at h4
  have h6 : 0 < (⟪J x, y⟫ / (‖y‖ ^ 2 + 1)) ^ 2 := by positivity
  nlinarith [sq_nonneg ‖y‖]

/-- The values are the part and the kernel of the projection. -/
private theorem exists_isometry : ∃ e : WithLp 2 (H' × P.ker) ≃ₗᵢ[ℝ] H,
    (∀ x, e x = J x.fst + x.snd) ∧ ∀ y, (e.symm y).fst = P y := by
  let e : WithLp 2 (H' × P.ker) ≃ₗ[ℝ] H :=
    { toFun x := J x.fst + x.snd
      map_add' x y := by
        simp only [add_fst, add_snd, map_add, Submodule.coe_add]
        abel
      map_smul' c x := by
        simp only [smul_fst, smul_snd, map_smul, Submodule.coe_smul, RingHom.id_apply, smul_add]
      invFun y := toLp 2 (P y, ⟨y - J (P y), by simp [hP]⟩)
      left_inv x := by
        have h1 : P x.snd = 0 := x.snd.2
        refine (WithLp.ofLp_injective 2 (Prod.ext ?_ (Subtype.ext ?_)))
        · change P (J x.fst + x.snd) = x.fst
          rw [map_add, hP, h1, add_zero]
        · change J x.fst + x.snd - J (P (J x.fst + x.snd)) = x.snd
          rw [map_add, hP, h1, add_zero, add_sub_cancel_left]
      right_inv y := add_sub_cancel _ _ }
  refine ⟨⟨e, fun x => ?_⟩, fun x => rfl, fun y => rfl⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), prod_norm_sq_eq_of_L2]
  change ‖J x.fst + x.snd‖ ^ 2 = _
  rw [norm_add_sq_real, inner_eq_zero hP hP1 hJ1 _ x.snd.2, norm_apply_eq hP hP1 hJ1]
  simp

end Isometry

section Pairs

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {ι : K →L[ℝ] H}
  {e : WithLp 2 (H' × K) ≃ₗᵢ[ℝ] H} {R : PathOperator H'} {n : ℕ}

/-- Pairs of paths in the part and off it. -/
private theorem turnPath_lpProd_symm (he : ∀ x, e x = J x.fst + ι x.snd) (f : SquarePaths H')
    (g : SquarePaths K) : turnPath (one_mul (1 : ℝ)) e ((lpProd H' K volume).symm (f, g)) =
      J.compLpL 2 volume f + ι.compLpL 2 volume g := by
  obtain ⟨x, hx⟩ : ∃ x, x = (lpProd H' K volume).symm (f, g) := ⟨_, rfl⟩
  have h5 : lpProd H' K volume x = (f, g) := by rw [hx, ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
  rw [← hx]
  refine Lp.ext ?_
  filter_upwards [coeFn_turnPath (one_mul (1 : ℝ)) e x,
    Lp.coeFn_add (J.compLpL 2 volume ((fstL 2 ℝ H' K).compLpL 2 volume x))
      (ι.compLpL 2 volume ((sndL 2 ℝ H' K).compLpL 2 volume x)),
    J.coeFn_compLpL (p := 2) ((fstL 2 ℝ H' K).compLpL 2 volume x),
    ι.coeFn_compLpL (p := 2) ((sndL 2 ℝ H' K).compLpL 2 volume x),
    (fstL 2 ℝ H' K).coeFn_compLpL (p := 2) x, (sndL 2 ℝ H' K).coeFn_compLpL (p := 2) x]
    with t k1 k2 k3 k4 k5 k6
  refine k1.trans (Eq.trans ?_ k2.symm)
  rw [Pi.add_apply, k3, k4, k5, k6, one_mul, he]
  rfl

/-- The part of a pair of paths. -/
private theorem compLpL_turnPath (he : ∀ y, (e.symm y).fst = P y)
    (f : SquarePaths (WithLp 2 (H' × K))) :
    P.compLpL 2 volume (turnPath (one_mul (1 : ℝ)) e f) = (lpProd H' K volume f).1 := by
  refine Lp.ext ?_
  filter_upwards [P.coeFn_compLpL (p := 2) (turnPath (one_mul (1 : ℝ)) e f),
    coeFn_turnPath (one_mul (1 : ℝ)) e f, (fstL 2 ℝ H' K).coeFn_compLpL (p := 2) f]
    with t h4 h5 h6
  rw [h4, h5, one_mul]
  refine Eq.trans ?_ h6.symm
  rw [← he, e.symm_apply_apply]
  rfl

/-- The Green operator of the part. -/
private theorem conj_greenSum (he : ∀ x, e x = J x.fst + ι x.snd)
    (he' : ∀ y, (e.symm y).fst = P y) (R : PathOperator H') :
    (turnPath (one_mul (1 : ℝ)) e).toContinuousLinearEquiv.conjContinuousAlgEquiv (greenSum R 0) =
      J.compLpL 2 volume ∘L R ∘L P.compLpL 2 volume := by
  refine ContinuousLinearMap.ext fun f => ?_
  obtain ⟨x, rfl⟩ := (turnPath (one_mul (1 : ℝ)) e).surjective f
  rw [conj_turnPath_apply]
  refine (turnPath_lpProd_symm he (R (lpProd H' K volume x).1) 0).trans ?_
  rw [map_zero, add_zero, ← compLpL_turnPath he']
  rfl

/-- The static terms of the part. -/
private theorem conj_termSum (he : ∀ x, e x = J x.fst + ι x.snd)
    (he' : ∀ y, (e.symm y).fst = P y) (β : H' →L[ℝ] H') :
    e.toContinuousLinearEquiv.conjContinuousAlgEquiv (termSum β 0) = J ∘L β ∘L P := by
  refine ContinuousLinearMap.ext fun y => ?_
  refine (he (termSum β 0 (e.symm y))).trans ?_
  change J (β (e.symm y).fst) + ι 0 = J (β (P y))
  rw [map_zero, add_zero, he']

/-- The part of paths in the part. -/
private theorem part_compLpL (hP : ∀ x, P (J x) = x) (f : SquarePaths H') :
    P.compLpL 2 volume (J.compLpL 2 volume f) = f := by
  refine Lp.ext ?_
  filter_upwards [P.coeFn_compLpL (p := 2) (J.compLpL 2 volume f), J.coeFn_compLpL (p := 2) f]
    with t h1 h2
  rw [h1, h2, hP]

/-- The terms on the part. -/
private theorem fibreMul_partTerm (hP : ∀ x, P (J x) = x) (b : ℝ →ᵇ H' →L[ℝ] H')
    (f : SquarePaths H') : fibreMul volume 2 (partTerm J P b) (J.compLpL 2 volume f) =
      J.compLpL 2 volume (fibreMul volume 2 b f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul (partTerm J P b) (J.compLpL 2 volume f),
    J.coeFn_compLpL (p := 2) f, J.coeFn_compLpL (p := 2) (fibreMul volume 2 b f),
    coeFn_fibreMul b f] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4, partTerm_apply]
  exact congrArg (fun x => J (b t x)) (hP _)

private theorem carried_apply {E F E' F' U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F')
    (S : E × U →L[ℝ] F × V) (x : E) (p : U) :
    carried a b S (a x, p) = (b (S (x, p)).1, (S (x, p)).2) := by
  simp [carried]
  rfl

/-- The direct sum with an operator without borders. -/
private theorem together_withoutBorder {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (S : E₁ × (Fin 0 → ℝ) →L[ℝ] F₁ × (Fin n → ℝ)) (K : E₂ →L[ℝ] F₂) (x : E₁ × E₂)
    (p : Fin (0 + 0) → ℝ) :
    together S (withoutBorder K) (x, p) = (((S (x.1, 0)).1, K x.2), (S (x.1, 0)).2) := by
  have h1 := together_apply (S₁ := S) (S₂ := withoutBorder K) x 0 0
  have h2 : append 0 0 (0, 0) = p := Subsingleton.elim (α := Fin 0 → ℝ) _ _
  rw [h2] at h1
  exact h1.trans (Prod.ext rfl ((append_apply _ _ _).trans (funext fun i => Fin.append_left _ _ i)))

private theorem greenTogether_withoutBorder
    (S : SquarePaths H × (Fin 0 → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)) (M : PathOperator H')
    (x : SquarePaths (WithLp 2 (H × H'))) (p : Fin (0 + 0) → ℝ) :
    greenTogether S (withoutBorder M) (x, p) = ((lpProd H H' volume).symm
      ((S ((lpProd H H' volume x).1, 0)).1, M (lpProd H H' volume x).2),
        (S ((lpProd H H' volume x).1, 0)).2) := by
  have h1 := carried_apply (lpProd H H' volume).symm (lpProd H H' volume).symm
    (together S (withoutBorder M)) (lpProd H H' volume x) p
  rwa [ContinuousLinearEquiv.symm_apply_apply, together_withoutBorder] at h1

/-- Operators on the part beside one which does nothing. -/
private theorem carried_greenTogether_apply
    (he : ∀ x, e x = J x.fst + ι x.snd) (he' : ∀ y, (e.symm y).fst = P y)
    (S : SquarePaths H' × (Fin 0 → ℝ) →L[ℝ] SquarePaths H' × (Fin n → ℝ)) {M : PathOperator K}
    (hM : ∀ f, M f = f) (y : SquarePaths H)
    (p : Fin (0 + 0) → ℝ) : carried (turnPath (one_mul (1 : ℝ)) e).toContinuousLinearEquiv
      (turnPath (one_mul (1 : ℝ)) e).toContinuousLinearEquiv (greenTogether S
        (withoutBorder M)) (y, p) =
      (y + J.compLpL 2 volume ((S (P.compLpL 2 volume y, 0)).1 - P.compLpL 2 volume y),
        (S (P.compLpL 2 volume y, 0)).2) := by
  obtain ⟨x, rfl⟩ := (turnPath (one_mul (1 : ℝ)) e).surjective y
  refine (carried_apply (turnPath (one_mul (1 : ℝ)) e).toContinuousLinearEquiv
    (turnPath (one_mul (1 : ℝ)) e).toContinuousLinearEquiv _ x p).trans ?_
  have h1 := turnPath_lpProd_symm he (lpProd H' K volume x).1 (lpProd H' K volume x).2
  rw [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply] at h1
  rw [greenTogether_withoutBorder, hM, compLpL_turnPath he']
  refine Prod.ext ((turnPath_lpProd_symm he _ _).trans ?_) rfl
  rw [h1, map_sub, add_right_comm, add_sub_cancel]

/-- Operators with clocks on the part. -/
private theorem clockOperator_part (hP : ∀ x, P (J x) = x) (b : ℝ →ᵇ H' →L[ℝ] H')
    (c : SquarePaths H' →L[ℝ] Fin n → ℝ) (y : SquarePaths H) :
    clockOperator (J.compLpL 2 volume ∘L R ∘L P.compLpL 2 volume) (partTerm J P b)
      (c ∘L P.compLpL 2 volume) y = (y + J.compLpL 2 volume (fibreMul volume 2 b
        (R (P.compLpL 2 volume y))), c (R (P.compLpL 2 volume y))) :=
  Prod.ext (congrArg (y + ·) (fibreMul_partTerm hP b _)) (congrArg c (part_compLpL hP _))

/-- Operators with clocks on the part beside one which does nothing. -/
private theorem carried_greenTogether (hP : ∀ x, P (J x) = x) (he : ∀ x, e x = J x.fst + ι x.snd)
    (he' : ∀ y, (e.symm y).fst = P y) (b : ℝ →ᵇ H' →L[ℝ] H') (c : SquarePaths H' →L[ℝ] Fin n → ℝ)
    {M : PathOperator K} (hM : ∀ f, M f = f) :
    carried (turnPath (one_mul (1 : ℝ)) e).toContinuousLinearEquiv
      (turnPath (one_mul (1 : ℝ)) e).toContinuousLinearEquiv
        (greenTogether (clockOperator R b c ∘L .fst ℝ _ (Fin 0 → ℝ)) (withoutBorder M)) =
      clockOperator (J.compLpL 2 volume ∘L R ∘L P.compLpL 2 volume) (partTerm J P b)
        (c ∘L P.compLpL 2 volume) ∘L .fst ℝ _ (Fin 0 → ℝ) := by
  refine ContinuousLinearMap.ext fun y => ?_
  refine (carried_greenTogether_apply he he' _ hM y.1 y.2).trans
    (Eq.trans ?_ (clockOperator_part hP b c y.1).symm)
  refine Prod.ext (congrArg (fun f => y.1 + J.compLpL 2 volume f) ?_) rfl
  exact add_sub_cancel_left _ _

end Pairs

/-- No operator is a Green operator. -/
private theorem isGreen_zero : IsGreen (0 : PathOperator H) where
  exists_norm_sub_le := ⟨0, fun _ _ _ _ _ _ _ => by simp⟩
  mem_approximable _ := by
    rw [ContinuousLinearMap.comp_zero]
    exact zero_mem _

/-- Operators with further equations and no further unknowns. -/
theorem isInvertible_comp_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : E →L[ℝ] F} (hS : S.IsInvertible) :
    (S ∘L .fst ℝ E (Fin 0 → ℝ)).IsInvertible :=
  hS.comp ⟨.prodUnique ℝ E (Fin 0 → ℝ), rfl⟩

variable {R : PathOperator H'} {𝓧 : Type*} {σ : ℝ} {hσ : σ * σ = 1} {β : 𝓧 × ℤ → H' →L[ℝ] H'}
  {v : (H' →L[ℝ] H')ˣ} {w : H' →L[ℝ] H'}
  {τ : 𝓧 × ℤ → 𝓧 × ℤ → BorderFunction (SquarePaths H') (SquarePaths H')} [CompleteSpace H']

/-- **Kept signs of operators beside a static one.** -/
private theorem IsTurnedLine.exists_beside {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] (h : IsTurnedLine hσ R β v w τ) :
    ∃ τ', IsTurnedLine hσ (greenSum R (0 : PathOperator K)) (fun s => termSum (β s) 0) (unitSum v 1)
      (termSum w 0) τ' ∧ ∀ {s t p q} {S : SquarePaths H' × (Fin p → ℝ) →L[ℝ]
        SquarePaths H' × (Fin q → ℝ)}, corner S ∈ greenHull σ R (β s) (β t) → S.IsInvertible →
          τ' s t (greenTogether S (withoutBorder (greenOperator (0 : PathOperator K)
            (.const ℝ 0)))) = τ s t S := by
  have h0 : greenOperator (0 : PathOperator K) (.const ℝ 0) = .id ℝ _ := by
    rw [greenOperator, ContinuousLinearMap.comp_zero, add_zero]
  have hβ : (greenOperator (0 : PathOperator K) (.const ℝ 0)).IsInvertible := h0 ▸ ⟨.refl ℝ _, rfl⟩
  have hR := isGreen_zero (H := K)
  have hM : greenOperator (0 : PathOperator K) (.const ℝ 0) ∈ greenHull σ 0 0 0 :=
    subset_hull _ (const_mem_greenOperators σ 0 0)
  obtain ⟨σ₂, h₂, h3⟩ := exists_isSignedLine_const (𝓧 × ℤ) (l := atTop)
    (Y := fun a : Ioi (0 : ℝ) => timePieces hσ a) hM hβ
    (.of_forall fun a => (hR.isGlueing hσ a hβ hβ hβ).hull)
    (.of_forall fun a => hR.isSplitting hσ a (const_mem_greenOperators σ 0 0))
  obtain ⟨τ', hτ, h4, h5⟩ := h.toIsGreenLine.exists_sum (β₂ := fun _ => 0) ⟨hR, fun _ => hβ, h₂⟩
    (d := fun _ => 0) fun s t => (h₂.isOperatorClass s t).hasParity_zero hM hβ
  refine ⟨τ', ⟨hτ, h.isTurn.sum_const (isTurn_one 0), fun x k => ?_, ?_⟩,
    fun {s t p q S} hS hS' => ?_⟩
  · rw [h.turnedLimit_eq]
    exact ContinuousLinearMap.ext fun x => ofLp_injective 2 (Prod.ext rfl (sub_self (0 : K)).symm)
  · have h6 : KeepsLine (fun s : 𝓧 × ℤ => (s.1, s.2 + 1)) (isTurn_one (0 : PathOperator K)).unknowns
        (turnValues (constTurn 1)) (fun _ _ => greenHull σ 0 0 0) fun _ _ => σ₂ := by
      rw [unknowns_one, turnValues_one]
      exact ⟨id, fun _ _ => rfl⟩
    have h7 := h5 h.keepsLine h6 fun _ => rfl
    rwa [h.isTurn.pairIso_unknowns, pairIso_turnValues] at h7
  · rw [h4 (S₂ := withoutBorder (greenOperator (0 : PathOperator K) (.const ℝ 0))) hS hM hS'
      (isInvertible_withoutBorder hβ), h3]
    simp

variable [CompleteSpace H]

/-- **Coherent signs of operators on a part of the values.** -/
theorem IsTurnedLine.exists_part (h : IsTurnedLine hσ R β v w τ) (hP : ∀ x, P (J x) = x)
    (hP1 : ‖P‖ ≤ 1) (hJ1 : ‖J‖ ≤ 1) {v' : (H →L[ℝ] H)ˣ} (hv : ∀ x, v'.1 (J x) = J (v.1 x))
    (hv' : ∀ y, P y = 0 → v'.1 y = y) :
    ∃ τ', IsTurnedLine hσ (J.compLpL 2 volume ∘L R ∘L P.compLpL 2 volume) (fun s => J ∘L β s ∘L P)
      v' (J ∘L w ∘L P) τ' ∧ ∀ {s t n} {b : ℝ →ᵇ H' →L[ℝ] H'} {c : SquarePaths H' →L[ℝ] Fin n → ℝ},
        greenOperator R b ∈ greenHull σ R (β s) (β t) → (clockOperator R b c).IsInvertible →
          τ' s t (clockOperator (J.compLpL 2 volume ∘L R ∘L P.compLpL 2 volume) (partTerm J P b)
            (c ∘L P.compLpL 2 volume) ∘L .fst ℝ _ (Fin 0 → ℝ)) =
              τ s t (clockOperator R b c ∘L .fst ℝ _ (Fin 0 → ℝ)) := by
  obtain ⟨e, he, he'⟩ := exists_isometry hP hP1 hJ1
  have : CompleteSpace P.ker := P.isClosed_ker.completeSpace_coe
  have h0 : greenOperator (0 : PathOperator P.ker) (.const ℝ 0) = .id ℝ _ := by
    rw [greenOperator, ContinuousLinearMap.comp_zero, add_zero]
  obtain ⟨τ₁, h1, h2⟩ := h.exists_beside (K := P.ker)
  have h3 := h1.turned (one_mul (1 : ℝ)) hσ (one_mul σ).symm e (v' := v') fun x => by
    have h4 : P x.snd = 0 := x.snd.2
    rw [he, map_add, hv, hv' _ h4, he]
    rfl
  rw [conj_greenSum (ι := P.ker.subtypeL) he he', conj_termSum (ι := P.ker.subtypeL) he he'] at h3
  simp only [conj_termSum (ι := P.ker.subtypeL) he he'] at h3
  refine ⟨_, h3, fun {s t n b c} hb hc => ?_⟩
  rw [← h2 (S := clockOperator R b c ∘L .fst ℝ _ (Fin 0 → ℝ)) hb
    (isInvertible_comp_fst hc), ← carried_greenTogether (ι := P.ker.subtypeL)
      (M := greenOperator 0 (.const ℝ 0)) hP he he' b c (DFunLike.congr_fun h0)]
  exact BorderFunction.carried_apply _ _ _ _

end FurtherProofs.InstantonKnot
