/-
Signs of operators with slow terms and clocks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BesideIdentity
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SlowClocks

/-!
# Signs of operators with slow terms

Let the Hilbert space `H'` be a part of `H`.  Operators over a line on paths in `H'` are continued
to paths in `H`, with large terms off the part `H'` which move slowly.  Coherent signs are continued
along with them, and operators with clocks keep their signs.

## Main definition

* `FurtherProofs.InstantonKnot.IsSlowSum`: a slow term and a bounded one.

## Main results

* `FurtherProofs.InstantonKnot.IsGreenLine.exists_slowSum`: **the signs of operators with slow
  terms.**
-/

open scoped Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory
open AffineMap (lineMap lineMap_apply_module')
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {G : H →L[ℝ] H} {G' : H' →L[ℝ] H'} {J : H' →L[ℝ] H} {P : H →L[ℝ] H'}
  {C A ε : ℝ}

/-- The term `b` is the sum of a slow term off the part `H'` of the values and of a bounded term
near the term `b'` on this part. -/
def IsSlowSum (G : H →L[ℝ] H) (G' : H' →L[ℝ] H') (J : H' →L[ℝ] H) (P : H →L[ℝ] H') (C A ε : ℝ)
    (b' : ℝ →ᵇ H' →L[ℝ] H') (b : ℝ →ᵇ H →L[ℝ] H) : Prop :=
  ∃ w w' e : ℝ →ᵇ H →L[ℝ] H,
    (∀ τ ∈ Icc (0 : ℝ) 1, IsSlowTerm G (J ∘L G' ∘L P) C ε (τ • w) (τ • w')) ∧
      (∀ t x, w t (J x) = 0) ∧ (∀ t x, P (w t x) = 0) ∧ (∀ t, ‖e t‖ ≤ A) ∧ (∀ t, ‖b' t‖ ≤ A) ∧
        (∀ t x, ‖P (e t (J x)) - b' t x‖ ≤ ε * ‖x‖) ∧ b = w + e

private theorem lineMap_apply_apply (L L' : H →L[ℝ] H) (z : ℝ) (y : H) :
    lineMap L L' z y = L y + z • (L' y - L y) := by
  rw [lineMap_apply_module', add_comm]
  rfl

private theorem two_mul_le {a b c ε z X : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hεC : 2 * (ε * C) ≤ 1) (hz : z ∈ Icc (0 : ℝ) 1) (hX : 2 * X ≤ a ^ 2 + (C * b) ^ 2)
    (h : b ≤ c + (1 - z) * (ε * a)) : 2 * (z * X) ≤ a ^ 2 + (2 * C * c) ^ 2 := by
  have h0 : 0 ≤ 1 - z := sub_nonneg.2 hz.2
  have h1 := mul_nonneg h0 ha
  have h2 : 2 * (C * b) ≤ 2 * (C * c) + (1 - z) * a := by
    have h3 := mul_le_mul_of_nonneg_left h hC
    have h4 := mul_le_mul_of_nonneg_right hεC h1
    linarith
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  have h4 := mul_le_mul_of_nonneg_left hX hz.1
  have h5 : z * (C * b) ^ 2 ≤ (C * b) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hz.2
  have h6 : (1 - z) ^ 2 * a ^ 2 ≤ (1 - z) * a ^ 2 := mul_le_mul_of_nonneg_right
    (pow_le_of_le_one h0 (by linarith [hz.1]) two_ne_zero) (sq_nonneg a)
  nlinarith [sq_nonneg (C * c), mul_nonneg h0 (sq_nonneg a), sq_nonneg (2 * (C * c) - (1 - z) * a)]

/-- Slow terms off the part stay slow, while the static inverse moves to the one of the part. -/
private theorem isSlowTerm_lineMap {w w' : ℝ →ᵇ H →L[ℝ] H}
    (hw : ∀ τ ∈ Icc (0 : ℝ) 1, IsSlowTerm G (J ∘L G' ∘L P) C ε (τ • w) (τ • w'))
    (hwJ : ∀ t x, w t (J x) = 0) (hwP : ∀ t x, P (w t x) = 0) (hC : 0 ≤ C)
    (hεC : 2 * (ε * C) ≤ 1) {z τ : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsSlowTerm (lineMap (J ∘L G' ∘L P) G z) (J ∘L G' ∘L P) (2 * C) ε (τ • w) (τ • w') := by
  have h1 (y : H) : lineMap (J ∘L G' ∘L P) G z y = J (G' (P y)) + z • (G y - J (G' (P y))) :=
    lineMap_apply_apply _ _ z y
  have h2 (t : ℝ) (y : H) : y + (τ • w) t (lineMap (J ∘L G' ∘L P) G z y) =
      y + ((τ * z) • w) t (G y) := by
    simp [h1, hwJ, smul_smul]
  have h3 := hw (τ * z) ⟨mul_nonneg hτ.1 hz.1, mul_le_one₀ hτ.2 hz.1 hz.2⟩
  have h4 (t : ℝ) : HasDerivAt w (w' t) t := by
    have h4 := (hw 1 (by simp)).hasDerivAt t
    rwa [one_smul, one_smul] at h4
  have h5 (t : ℝ) (x : H') : w' t (J x) = 0 := by
    have h5 := (ContinuousLinearMap.apply ℝ H (J x)).hasFDerivAt.comp_hasDerivAt t (h4 t)
    refine h5.unique ((hasDerivAt_const t 0).congr_of_eventuallyEq (.of_forall fun t => hwJ t x))
  have h6 (t : ℝ) (x : H') (v : H) : ⟪J x, w' t v⟫ = 0 := by
    have h6 := (innerSL ℝ (J x) ∘L ContinuousLinearMap.apply ℝ H v).hasFDerivAt.comp_hasDerivAt t
      (h4 t)
    refine h6.unique ((hasDerivAt_const t 0).congr_of_eventuallyEq (.of_forall fun t => ?_))
    have h7 := (hw 1 (by simp)).isSymmetric t (J x) v
    rw [one_smul] at h7
    exact h7.symm.trans ((congrArg (⟪·, v⟫) (hwJ t x)).trans (inner_zero_left v))
  have h7 (t : ℝ) (y : H) : (J ∘L G' ∘L P) (y + ((τ * z) • w) t (G y)) = J (G' (P y)) := by
    simp [hwP]
  refine ⟨(hw τ hτ).hasDerivAt, (hw τ hτ).isSymmetric, fun t y => ?_, fun t y => ?_⟩
  · have h8 := h3.abs_inner_le t y
    have h9 := h3.norm_sub_le t y
    have h10 : ⟪lineMap (J ∘L G' ∘L P) G z y, (τ • w') t (lineMap (J ∘L G' ∘L P) G z y)⟫ =
        z * ⟪G y, ((τ * z) • w') t (G y)⟫ := by
      simp [h1, h5, h6, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_right]
      ring
    rw [h2, h10, abs_mul, abs_of_nonneg hz.1]
    rw [h7] at h9
    set f := y + ((τ * z) • w) t (G y)
    have h11 : ‖G y‖ ≤ ‖lineMap (J ∘L G' ∘L P) G z y‖ + (1 - z) * (ε * ‖f‖) := by
      have h11 : G y = lineMap (J ∘L G' ∘L P) G z y + (1 - z) • (G y - J (G' (P y))) := by
        rw [h1]
        module
      refine (congrArg norm h11).trans_le ((norm_add_le _ _).trans (add_le_add_right ?_ _))
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hz.2)]
      exact mul_le_mul_of_nonneg_left h9 (sub_nonneg.2 hz.2)
    exact two_mul_le (norm_nonneg _) (norm_nonneg _) hC hεC hz h8 h11
  · rw [h2, h7, h1, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hz.1]
    have h8 := h3.norm_sub_le t y
    rw [h7] at h8
    exact (mul_le_of_le_one_left (norm_nonneg _) hz.2).trans h8

/-- A term on the part `H'` as a term on `H`. -/
private def partTerm (J : H' →L[ℝ] H) (P : H →L[ℝ] H') : (H' →L[ℝ] H') →L[ℝ] H →L[ℝ] H :=
  ContinuousLinearMap.compL ℝ H H' H J ∘L (ContinuousLinearMap.compL ℝ H H' H').flip P

private theorem isSymmetric_lineMap {L L' : H →L[ℝ] H} (hL : L.toLinearMap.IsSymmetric)
    (hL' : L'.toLinearMap.IsSymmetric) (z : ℝ) : (lineMap L L' z).toLinearMap.IsSymmetric :=
  fun x y => by
    have h1 := hL x y
    have h2 := hL' x y
    simp only [ContinuousLinearMap.coe_coe, lineMap_apply_apply, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right] at h1 h2 ⊢
    rw [h1, h2]
    rfl

private theorem isBelow_of_isInvertible {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F} (h : T.IsInvertible) : IsBelow T := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨(‖e.symm.toContinuousLinearMap‖ + 1)⁻¹, by positivity, fun x => ?_⟩
  have h := e.symm.toContinuousLinearMap.le_of_opNorm_le (lt_add_one _).le (e x)
  rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h
  exact (inv_mul_le_iff₀ (by positivity)).2 h

private theorem isInvertible_clockOperator_iff {R : SquarePaths H →L[ℝ] SquarePaths H}
    {b : ℝ →ᵇ H →L[ℝ] H} {c : SquarePaths H →L[ℝ] Fin 0 → ℝ} :
    (clockOperator R b c).IsInvertible ↔ (greenOperator R b).IsInvertible :=
  (ContinuousLinearMap.isInvertible_equiv_comp (e := .prodUnique ℝ (SquarePaths H) _)).symm

private theorem corner_coprod {m n : ℕ} (R : SquarePaths H →L[ℝ] SquarePaths H)
    (b : ℝ →ᵇ H →L[ℝ] H) (c : SquarePaths H →L[ℝ] Fin n → ℝ)
    (N : (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)) :
    corner ((clockOperator R b c).coprod N) = greenOperator R b :=
  ContinuousLinearMap.ext fun x =>
    (congrArg (greenOperator R b x + ·.1) (map_zero N)).trans (add_zero _)

/-- Operators with clocks and further unknowns on the part, beside the identity. -/
private theorem besideIdentity_coprod (hP : ∀ x, P (J x) = x)
    (R : SquarePaths H' →L[ℝ] SquarePaths H') (b' : ℝ →ᵇ H' →L[ℝ] H') {m n : ℕ}
    (θ : SquarePaths H' →L[ℝ] Fin n → ℝ) (N : (Fin m → ℝ) →L[ℝ] SquarePaths H' × (Fin n → ℝ)) :
    besideIdentity J P ((clockOperator R b' θ).coprod N) =
      (clockOperator (J.compLpL 2 volume ∘L R ∘L P.compLpL 2 volume)
        ((partTerm J P).compLeftContinuousBounded ℝ b') (θ ∘L P.compLpL 2 volume)).coprod
          ((J.compLpL 2 volume).prodMap (.id ℝ (Fin n → ℝ)) ∘L N) := by
  have hPJ (x : SquarePaths H') : P.compLpL 2 volume (J.compLpL 2 volume x) = x := by
    refine Lp.ext ?_
    filter_upwards [P.coeFn_compLpL (p := 2) (J.compLpL 2 volume x), J.coeFn_compLpL (p := 2) x]
      with t h1 h2
    rw [h1, h2, hP]
  have hb (x : SquarePaths H') : fibreMul volume 2 ((partTerm J P).compLeftContinuousBounded ℝ b')
      (J.compLpL 2 volume x) = J.compLpL 2 volume (fibreMul volume 2 b' x) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_fibreMul ((partTerm J P).compLeftContinuousBounded ℝ b')
      (J.compLpL 2 volume x), J.coeFn_compLpL (p := 2) x,
      J.coeFn_compLpL (p := 2) (fibreMul volume 2 b' x), coeFn_fibreMul b' x] with t h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    exact congrArg (fun x => J (b' t x)) (hP _)
  refine ContinuousLinearMap.ext fun ⟨f, a⟩ => Prod.ext ?_ ?_
  · change J.compLpL 2 volume (P.compLpL 2 volume f + fibreMul volume 2 b'
      (R (P.compLpL 2 volume f)) + (N a).1) + (f - J.compLpL 2 volume (P.compLpL 2 volume f)) =
        f + fibreMul volume 2 ((partTerm J P).compLeftContinuousBounded ℝ b')
          (J.compLpL 2 volume (R (P.compLpL 2 volume f))) + J.compLpL 2 volume (N a).1
    rw [hb, map_add, map_add]
    abel
  · exact (add_zero _).trans (congrArg (θ · + (N a).2) (hPJ _).symm)

variable [CompleteSpace H] [CompleteSpace H']

/-- **Operators with clocks stay invertible** while the terms move to the ones on the part. -/
private theorem IsSlowSum.isInvertible_coprod {F U : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    {b' : ℝ →ᵇ H' →L[ℝ] H'} {b : ℝ →ᵇ H →L[ℝ] H} {θ : SquarePaths H' →L[ℝ] F}
    {N : U →L[ℝ] SquarePaths H' × F}
    (h : IsSlowSum G G' J P C A ε b' b) (hG : G.toLinearMap.IsSymmetric)
    (hG' : G'.toLinearMap.IsSymmetric) (hJP : (J ∘L G' ∘L P).toLinearMap.IsSymmetric) (hA : 1 ≤ A)
    (hε : 0 ≤ ε) (hAε : 60 * A ^ 6 * ε ≤ 1) (hC : 0 ≤ C) (hCA : 2 * C ≤ A) (hG'A : ‖G'‖ ≤ A)
    (hP : ∀ x, P (J x) = x) (hP1 : ‖P‖ ≤ 1) (hJ1 : ‖J‖ ≤ 1) (hθ : ‖θ‖ ≤ A) (hN : ‖N‖ ≤ A)
    (hT : ((clockOperator (timeGreen G') b' θ).coprod N).IsInvertible)
    (hTA : ∀ x, ‖x‖ ≤ A * ‖(clockOperator (timeGreen G') b' θ).coprod N x‖) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) :
    ((clockOperator (timeGreen (lineMap (J ∘L G' ∘L P) G z))
      (lineMap ((partTerm J P).compLeftContinuousBounded ℝ b') b z)
        (θ ∘L P.compLpL 2 volume)).coprod
          ((J.compLpL 2 volume).prodMap (.id ℝ F) ∘L N)).IsInvertible := by
  obtain ⟨w, w', e, hw, hwJ, hwP, he, hb', heb, rfl⟩ := h
  have h1 : lineMap ((partTerm J P).compLeftContinuousBounded ℝ b') (w + e) z =
      z • w + lineMap ((partTerm J P).compLeftContinuousBounded ℝ b') e z := by
    rw [lineMap_apply_module', lineMap_apply_module']
    module
  have h2 (t : ℝ) : lineMap ((partTerm J P).compLeftContinuousBounded ℝ b') e z t =
      lineMap (J ∘L b' t ∘L P) (e t) z := by
    rw [lineMap_apply_module', lineMap_apply_module']
    rfl
  have h3 : 2 * (ε * C) ≤ 1 := by
    have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (show 1 ≤ 6 by norm_num)) hε
    have h4 := mul_le_mul_of_nonneg_left hCA hε
    linarith
  rw [h1]
  refine (IsSlowTerm.isInvertible_coprod (w' := z • w') (C := 2 * C) (fun τ hτ => ?_)
    (isSymmetric_lineMap hJP hG z) hG' hJP hA hε hAε (by positivity) hCA hG'A hP hP1 hJ1 hθ
      (fun t => ?_) (fun t x => ?_) hN hT hTA).1
  · rw [smul_smul, smul_smul]
    exact isSlowTerm_lineMap hw hwJ hwP hC h3 hz
      ⟨mul_nonneg hτ.1 hz.1, mul_le_one₀ hτ.2 hz.1 hz.2⟩
  · rw [h2, ← mem_closedBall_zero_iff]
    refine (convex_closedBall 0 A).lineMap_mem ?_ (mem_closedBall_zero_iff.2 (he t)) hz
    refine mem_closedBall_zero_iff.2 ((J.opNorm_comp_le _).trans ?_)
    refine (mul_le_of_le_one_left (norm_nonneg _) hJ1).trans (((b' t).opNorm_comp_le _).trans ?_)
    exact (mul_le_of_le_one_right (norm_nonneg _) hP1).trans (hb' t)
  · have h4 : P (lineMap (J ∘L b' t ∘L P) (e t) z (J x)) - b' t x =
        z • (P (e t (J x)) - b' t x) := by
      simp [lineMap_apply_apply, hP]
    rw [h2, h4, norm_smul, Real.norm_of_nonneg hz.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz.2).trans (heb t x)

variable {σ : ℝ} {hσ : σ * σ = 1} {𝓛 : Type*}
  {β' : 𝓛 → H' →L[ℝ] H'} {β : 𝓛 → H →L[ℝ] H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H') (SquarePaths H')}

/-- **The signs of operators with slow terms.**  Operators with clocks and further unknowns keep
their signs. -/
theorem IsGreenLine.exists_slowSum (h : IsGreenLine hσ (timeGreen G') β' τ)
    (hG : G.toLinearMap.IsSymmetric) (hGc : IsCompactOperator G) (hG' : G'.toLinearMap.IsSymmetric)
    (hG'c : IsCompactOperator G') (hJP : (J ∘L G' ∘L P).toLinearMap.IsSymmetric) (hA : 1 ≤ A)
    (hε : 0 ≤ ε) (hAε : 60 * A ^ 6 * ε ≤ 1) (hC : 0 ≤ C) (hCA : 2 * C ≤ A) (hG'A : ‖G'‖ ≤ A)
    (hP : ∀ x, P (J x) = x) (hP1 : ‖P‖ ≤ 1) (hJ1 : ‖J‖ ≤ 1)
    (hβ : ∀ s, IsSlowSum G G' J P C A ε (.const ℝ (β' s)) (.const ℝ (β s)))
    (hβ' : ∀ s x, ‖x‖ ≤ A * ‖greenOperator (timeGreen G') (.const ℝ (β' s)) x‖) :
    ∃ τ', IsGreenLine hσ (timeGreen G) β τ' ∧ ∀ {s t : 𝓛} {m n : ℕ} {b' : ℝ →ᵇ H' →L[ℝ] H'}
        {b : ℝ →ᵇ H →L[ℝ] H} {θ : SquarePaths H' →L[ℝ] Fin n → ℝ}
        {N : (Fin m → ℝ) →L[ℝ] SquarePaths H' × (Fin n → ℝ)},
      Tendsto (fun t => b' (σ * t)) atBot (𝓝 (β' s)) →
      Tendsto (fun t => b' (σ * t)) atTop (𝓝 (β' t)) →
      Tendsto (fun t => b (σ * t)) atBot (𝓝 (β s)) →
      Tendsto (fun t => b (σ * t)) atTop (𝓝 (β t)) → IsSlowSum G G' J P C A ε b' b → ‖θ‖ ≤ A →
      ‖N‖ ≤ A →
        let S' := (clockOperator (timeGreen G') b' θ).coprod N
        let S := (clockOperator (timeGreen G) b (θ ∘L P.compLpL 2 volume)).coprod
          ((J.compLpL 2 volume).prodMap (.id ℝ (Fin n → ℝ)) ∘L N)
        S'.IsInvertible → (∀ x, ‖x‖ ≤ A * ‖S' x‖) → S.IsInvertible ∧ τ' s t S = τ s t S' := by
  obtain ⟨τ₁, h1, h2⟩ := h.exists_besideIdentity hP
  have h3 : timeGreen (J ∘L G' ∘L P) =
      J.compLpL 2 volume ∘L timeGreen G' ∘L P.compLpL 2 volume :=
    ContinuousLinearMap.ext (timeGreen_eq_comp hJP hG' hP fun _ => rfl)
  rw [← h3] at h1
  have hs (z : ℝ) := isSymmetric_lineMap hJP hG z
  have hK : Continuous fun z : ℝ => lineMap (J ∘L G' ∘L P) G z := AffineMap.lineMap_continuous
  have hR : Continuous fun z : ℝ => timeGreen (lineMap (J ∘L G' ∘L P) G z) := by
    refine continuous_iff_continuousAt.2 fun z => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    exact squeeze_zero (fun _ => norm_nonneg _) (fun z' => norm_timeGreen_sub_le (hs z') (hs z))
      (tendsto_iff_norm_sub_tendsto_zero.1 (hK.tendsto z))
  have hc (z : ℝ) : IsCompactOperator (lineMap (J ∘L G' ∘L P) G z) := by
    rw [AffineMap.lineMap_apply_module]
    exact ((((hG'c.clm_comp J).comp_clm P).smul (1 - z)).add (hGc.smul z) :)
  have hb (s : 𝓛) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
      IsBelow (greenOperator (timeGreen (lineMap (J ∘L G' ∘L P) G z))
        (.const ℝ (lineMap (J ∘L β' s ∘L P) (β s) z))) := by
    have h4 := (hβ s).isInvertible_coprod (θ := (0 : SquarePaths H' →L[ℝ] Fin 0 → ℝ))
      (N := (0 : (Fin 0 → ℝ) →L[ℝ] _)) hG hG' hJP hA hε hAε hC hCA hG'A hP hP1 hJ1
      (by simpa using zero_le_one.trans hA) (by simpa using zero_le_one.trans hA)
      (isInvertible_coprod_iff.2 (isInvertible_clockOperator_iff.2 (h.isInvertible s)))
      (fun ⟨x, y⟩ => ?_) hz
    · have h5 : lineMap ((partTerm J P).compLeftContinuousBounded ℝ (.const ℝ (β' s)))
          (.const ℝ (β s)) z = .const ℝ (lineMap (J ∘L β' s ∘L P) (β s) z) := by
        rw [lineMap_apply_module', lineMap_apply_module']
        rfl
      rw [h5] at h4
      exact isBelow_of_isInvertible
        (isInvertible_clockOperator_iff.1 (isInvertible_coprod_iff.1 h4))
    · rw [Subsingleton.elim y 0, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
      refine (hβ' s x).trans (mul_le_mul_of_nonneg_left ((norm_fst_le (clockOperator (timeGreen G')
        (.const ℝ (β' s)) (0 : SquarePaths H' →L[ℝ] Fin 0 → ℝ) x)).trans_eq ?_)
          (zero_le_one.trans hA))
      simp
  obtain ⟨τ', h4, h5⟩ := IsGreenLine.exists_moved (hσ := hσ) (τ := τ₁)
    (R := fun z : unitInterval => timeGreen (lineMap (J ∘L G' ∘L P) G (z : ℝ)))
    (β := fun z s => lineMap (J ∘L β' s ∘L P) (β s) (z : ℝ)) (hR.comp continuous_subtype_val)
    (fun z => isGreen_timeGreen (hs z) (hc z)) (by simpa using h1)
    (fun s => AffineMap.lineMap_continuous.comp continuous_subtype_val) fun s z => hb s z.2
  refine ⟨τ', by simpa using h4, fun {s t m n b' b θ N} h₀' h₁' h₀ h₁ hw hθ hN => ?_⟩
  intro S' S hS hSA
  have h6 {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) := hw.isInvertible_coprod hG hG' hJP hA hε hAε hC
    hCA hG'A hP hP1 hJ1 hθ hN hS hSA hz
  set b'' := (partTerm J P).compLeftContinuousBounded ℝ b'
  let T (z : ℝ) : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ) :=
    (clockOperator (timeGreen (lineMap (J ∘L G' ∘L P) G z)) (lineMap b'' b z)
      (θ ∘L P.compLpL 2 volume)).coprod ((J.compLpL 2 volume).prodMap (.id ℝ (Fin n → ℝ)) ∘L N)
  have h8 : Continuous T := by
    have h8 : Continuous fun z => greenOperator (timeGreen (lineMap (J ∘L G' ∘L P) G z))
        (lineMap b'' b z) := continuous_const.add
      (((fibreMul volume 2).continuous.comp AffineMap.lineMap_continuous).clm_comp hR)
    simp only [T, ← ContinuousLinearMap.comp_fst_add_comp_snd]
    exact (((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (h8.prodMk ((continuous_const
      (y := θ ∘L P.compLpL 2 volume)).clm_comp hR))).clm_comp continuous_const).add continuous_const
  have h9 (z : ℝ) : corner (T z) ∈ greenHull σ (timeGreen (lineMap (J ∘L G' ∘L P) G z))
      (lineMap (J ∘L β' s ∘L P) (β s) z) (lineMap (J ∘L β' t ∘L P) (β t) z) := by
    have h9 := (partTerm J P).continuous.tendsto
    exact subset_hull _ ⟨lineMap b'' b z, ((h9 _).comp h₀').lineMap h₀ tendsto_const_nhds,
      ((h9 _).comp h₁').lineMap h₁ tendsto_const_nhds, corner_coprod _ _ _ _⟩
  have h10 := h5 (T := fun z => T z) (h8.comp continuous_subtype_val) (fun z => h9 z)
    (h6 (by simp)) fun z => isBelow_of_isInvertible (h6 z.2)
  have h11 : T 0 = besideIdentity J P S' := by
    simp only [T, AffineMap.lineMap_apply_zero, h3]
    exact (besideIdentity_coprod hP _ b' θ N).symm
  have h12 : T 1 = S := by simp only [T, S, AffineMap.lineMap_apply_one]
  refine ⟨by simpa using h6 (right_mem_Icc.2 zero_le_one), ?_⟩
  rw [Icc.coe_one, Icc.coe_zero, h11, h12] at h10
  exact h10.trans (h2 (subset_hull _ ⟨b', h₀', h₁', corner_coprod _ _ _ _⟩) hS)

end FurtherProofs.InstantonKnot
