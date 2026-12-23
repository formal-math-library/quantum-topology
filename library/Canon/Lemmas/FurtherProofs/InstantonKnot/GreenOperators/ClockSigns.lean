/-
Coherent signs of operators with slow terms and clocks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SlowClocks
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedLines

/-!
# Signs of operators with slow terms and clocks

Operators over a line with a clock stay invertible if large slow terms are added off a part of the
values. So their signs are those of the operators on this part. If the signs are kept by a turn of
this part, then they are kept by the turn of all values which does nothing else.

## Main definition

* `FurtherProofs.InstantonKnot.IsNearPart`: an operator with slow terms and a clock, near an
  operator on a part of the values.

## Main results

* `FurtherProofs.InstantonKnot.IsTurnedLine.exists_movedClock`: kept signs of operators with
  clocks are continued.
* `FurtherProofs.InstantonKnot.IsTurnedLine.exists_nearPart`: **the signs of operators with slow
  terms.**
-/

open scoped Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory
open AffineMap (lineMap lineMap_apply_zero lineMap_apply_one lineMap_apply_module')
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {σ : ℝ}
  {hσ : σ * σ = 1} {𝓧 : Type*}

/-- **Kept signs of operators with clocks** are continued. -/
theorem IsTurnedLine.exists_movedClock {R : unitInterval → PathOperator H} (hR : Continuous R)
    (hG : ∀ z, IsGreen (R z)) {β : unitInterval → 𝓧 × ℤ → H →L[ℝ] H}
    {v : unitInterval → (H →L[ℝ] H)ˣ} {w : unitInterval → H →L[ℝ] H}
    (hv : ∀ z, IsTurn (R z) (constTurn (v z)) (.const ℝ (w z))) (hvc : Continuous v)
    (hwc : Continuous w)
    (hβ : ∀ z x k, β z (x, k + 1) = ((v z).1 * β z (x, k) - w z) * (v z)⁻¹.1)
    {τ : 𝓧 × ℤ → 𝓧 × ℤ → BorderFunction (SquarePaths H) (SquarePaths H)}
    (h : IsTurnedLine hσ (R 0) (β 0) (v 0) (w 0) τ) (hβc : ∀ x, Continuous fun z => β z (x, 0))
    (hi : ∀ x z, (greenOperator (R z) (.const ℝ (β z (x, 0)))).IsInvertible) :
    ∃ τ', IsTurnedLine hσ (R 1) (β 1) (v 1) (w 1) τ' ∧ ∀ {s t n} {b : unitInterval → ℝ →ᵇ H →L[ℝ] H}
      {c : unitInterval → SquarePaths H →L[ℝ] Fin n → ℝ}, Continuous b → Continuous c →
        (∀ z, Tendsto (fun t => b z (σ * t)) atBot (𝓝 (β z s))) →
        (∀ z, Tendsto (fun t => b z (σ * t)) atTop (𝓝 (β z t))) →
        (∀ z, (clockOperator (R z) (b z) (c z)).IsInvertible) →
          τ' s t (clockOperator (R 1) (b 1) (c 1) ∘L .fst ℝ _ (Fin 0 → ℝ)) =
            τ s t (clockOperator (R 0) (b 0) (c 0) ∘L .fst ℝ _ (Fin 0 → ℝ)) := by
  obtain ⟨τ', h1, h2⟩ := h.exists_moved hR hG hv hvc hwc hβ hβc hi
  refine ⟨τ', h1, fun {s t n b c} hb hc h₀ h₁ hT => ?_⟩
  refine h2 (T := fun z => clockOperator (R z) (b z) (c z) ∘L .fst ℝ _ (Fin 0 → ℝ)) ?_ (fun z => ?_)
    fun z => isInvertible_comp_fst (hT z)
  · have h3 : Continuous fun z => greenOperator (R z) (b z) :=
      continuous_const.add (((fibreMul volume 2).continuous.comp hb).clm_comp hR)
    exact ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
      (h3.prodMk (hc.clm_comp hR))).clm_comp continuous_const
  · exact subset_hull _ ⟨b z, h₀ z, h₁ z, rfl⟩

/-- Green operators of static operators which move. -/
theorem continuous_timeGreen {Z : Type*} [TopologicalSpace Z] {G : Z → H →L[ℝ] H}
    (hG : ∀ z, (G z).toLinearMap.IsSymmetric) (hc : Continuous G) :
    Continuous fun z => timeGreen (G z) := by
  refine continuous_iff_continuousAt.2 fun z => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  exact squeeze_zero (fun _ => norm_nonneg _) (fun z' => norm_timeGreen_sub_le (hG z') (hG z))
    (tendsto_iff_norm_sub_tendsto_zero.1 (hc.tendsto z))

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  {J : H' →L[ℝ] H} {P : H →L[ℝ] H'} {G : H →L[ℝ] H} {G' : H' →L[ℝ] H'} {A ε C : ℝ}
  {w w' b : ℝ →ᵇ H →L[ℝ] H} {b' : ℝ →ᵇ H' →L[ℝ] H'}

/-- The operator with the slow terms `w`, the terms `b` and the clock `c` is near the operator with
the terms `b'` on a part of the values. -/
structure IsNearPart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : H →L[ℝ] H)
    (G' : H' →L[ℝ] H') (J : H' →L[ℝ] H) (P : H →L[ℝ] H') (A ε C : ℝ) (w w' b : ℝ →ᵇ H →L[ℝ] H)
    (b' : ℝ →ᵇ H' →L[ℝ] H') (c : SquarePaths H' →L[ℝ] F) : Prop where
  isSlowTerm {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsSlowTerm G (J ∘L G' ∘L P) C ε (τ • w) (τ • w')
  norm_clock_le : ‖c‖ ≤ A
  norm_term_le (t : ℝ) : ‖b t‖ ≤ A
  norm_part_le (t : ℝ) : ‖b' t‖ ≤ A
  norm_sub_le (t : ℝ) (x : H') : ‖P (b t (J x)) - b' t x‖ ≤ ε * ‖x‖
  isInvertible : (clockOperator (timeGreen G') b' c).IsInvertible
  norm_le (x : SquarePaths H') : ‖x‖ ≤ A * ‖clockOperator (timeGreen G') b' c x‖

omit [CompleteSpace H] [CompleteSpace H'] in
private theorem norm_partTerm_le (hP1 : ‖P‖ ≤ 1) (hJ1 : ‖J‖ ≤ 1) (hb : ∀ t, ‖b' t‖ ≤ A) (t : ℝ) :
    ‖partTerm J P b' t‖ ≤ A := by
  rw [partTerm_apply]
  calc ‖J ∘L b' t ∘L P‖ ≤ ‖J‖ * (‖b' t‖ * ‖P‖) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖b' t‖ * 1) := by gcongr
    _ ≤ A := by rw [one_mul, mul_one]; exact hb t

private theorem lineMap_apply_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : ℝ →ᵇ E) (z t : ℝ) : lineMap u v z t = lineMap (u t) (v t) z := by
  simp only [lineMap_apply_module', BoundedContinuousFunction.coe_add,
    BoundedContinuousFunction.coe_smul, BoundedContinuousFunction.coe_sub, Pi.add_apply,
    Pi.sub_apply]

omit [CompleteSpace H] in
private theorem isInvertible_fst {R : SquarePaths H →L[ℝ] SquarePaths H} {b : ℝ →ᵇ H →L[ℝ] H}
    {c : SquarePaths H →L[ℝ] Fin 0 → ℝ}
    (h : (clockOperator R b c).IsInvertible) : (greenOperator R b).IsInvertible := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.trans (.prodUnique ℝ (SquarePaths H) (Fin 0 → ℝ)), ContinuousLinearMap.ext fun x =>
    congrArg Prod.fst (DFunLike.congr_fun he x)⟩

omit [CompleteSpace H] in
/-- Near inverses, without terms. -/
private theorem isSlowTerm_zero {G₁ G₂ : H →L[ℝ] H} (h : ∀ y, ‖G₁ y - G₂ y‖ ≤ ε * ‖y‖) :
    IsSlowTerm G₁ G₂ C ε 0 0 where
  hasDerivAt t := hasDerivAt_const t 0
  isSymmetric t x y := by simp
  abs_inner_le t y := by
    rw [BoundedContinuousFunction.coe_zero, Pi.zero_apply, zero_apply,
      inner_zero_right, abs_zero, mul_zero]
    positivity
  norm_sub_le t y := by
    rw [BoundedContinuousFunction.coe_zero, Pi.zero_apply, zero_apply, add_zero]
    exact h y

/-- Operators with slow terms and clocks are invertible if they are near invertible ones on a part
of the values. -/
private theorem isInvertible_slowClock {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : SquarePaths H' →L[ℝ] F}
    (hw : ∀ τ ∈ Icc (0 : ℝ) 1, IsSlowTerm G (J ∘L G' ∘L P) C ε (τ • w) (τ • w'))
    (hG : G.toLinearMap.IsSymmetric) (hG' : G'.toLinearMap.IsSymmetric)
    (hJP : (J ∘L G' ∘L P).toLinearMap.IsSymmetric) (hA : 1 ≤ A) (hε : 0 ≤ ε)
    (hAε : 60 * A ^ 6 * ε ≤ 1) (hC : 0 ≤ C) (hCA : C ≤ A) (hG'A : ‖G'‖ ≤ A)
    (hP : ∀ x, P (J x) = x) (hP1 : ‖P‖ ≤ 1) (hJ1 : ‖J‖ ≤ 1) (hc : ‖c‖ ≤ A) (hb : ∀ t, ‖b t‖ ≤ A)
    (hbb' : ∀ t x, ‖P (b t (J x)) - b' t x‖ ≤ ε * ‖x‖)
    (hi : (clockOperator (timeGreen G') b' c).IsInvertible)
    (hn : ∀ x, ‖x‖ ≤ A * ‖clockOperator (timeGreen G') b' c x‖) :
    (clockOperator (timeGreen G) (w + b) (c ∘L P.compLpL 2 volume)).IsInvertible := by
  refine isInvertible_coprod_iff.1 (IsSlowTerm.isInvertible_coprod (U := Fin 0 → ℝ) (N := 0) hw hG
    hG' hJP hA hε hAε hC hCA hG'A hP hP1 hJ1 hc hb hbb' (by simpa using zero_le_one.trans hA)
    (isInvertible_coprod_iff.2 hi) fun x => ?_).1
  rw [Prod.norm_def, Subsingleton.elim x.2 0, norm_zero, max_eq_left (norm_nonneg _)]
  simpa using hn x.1

section Near

variable (hG : G.toLinearMap.IsSymmetric) (hG' : G'.toLinearMap.IsSymmetric)
  (hJP : (J ∘L G' ∘L P).toLinearMap.IsSymmetric) (hA : 1 ≤ A) (hε : 0 ≤ ε)
  (hAε : 60 * A ^ 6 * ε ≤ 1) (hC : 0 ≤ C) (hCA : C ≤ A) (hG'A : ‖G'‖ ≤ A)
  (hP : ∀ x, P (J x) = x) (hP1 : ‖P‖ ≤ 1) (hJ1 : ‖J‖ ≤ 1) {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {c : SquarePaths H' →L[ℝ] F}
  (h : IsNearPart G G' J P A ε C w w' b b' c) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1)

include hG hG' hJP hA hε hAε hC hCA hG'A hP hP1 hJ1 h hz

omit hG hz in
/-- The operators of the part, for another inverse. -/
private theorem IsNearPart.isInvertible_partTerm {G₁ : H →L[ℝ] H}
    (hG₁ : ∀ y, ‖G₁ y - J (G' (P y))‖ ≤ ε * ‖y‖) (hG₁s : G₁.toLinearMap.IsSymmetric) :
    (clockOperator (timeGreen G₁) (partTerm J P b') (c ∘L P.compLpL 2 volume)).IsInvertible := by
  have h1 := isInvertible_slowClock (w := 0) (w' := 0) (b := partTerm J P b')
    (fun τ _ => by simpa only [smul_zero] using isSlowTerm_zero hG₁)
    hG₁s hG' hJP hA hε hAε hC hCA hG'A hP hP1 hJ1 h.norm_clock_le
    (norm_partTerm_le hP1 hJ1 h.norm_part_le) (fun t x => by
      rw [partTerm_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hP, hP,
        sub_self, norm_zero]
      positivity) h.isInvertible h.norm_le
  rwa [zero_add] at h1

/-- The operators of the part, with more and more of the slow terms. -/
private theorem IsNearPart.isInvertible_smul :
    (clockOperator (timeGreen G) (z • w + lineMap (partTerm J P b') b z)
      (c ∘L P.compLpL 2 volume)).IsInvertible := by
  refine isInvertible_slowClock (w := z • w) (w' := z • w') (fun τ hτ => ?_)
    hG hG' hJP hA hε hAε hC hCA hG'A hP hP1 hJ1 h.norm_clock_le (fun t => ?_) (fun t x => ?_)
      h.isInvertible h.norm_le
  · rw [smul_smul, smul_smul]
    exact h.isSlowTerm ⟨mul_nonneg hτ.1 hz.1, mul_le_one₀ hτ.2 hz.1 hz.2⟩
  · have h1 := (convex_closedBall (0 : H →L[ℝ] H) A).lineMap_mem
      (mem_closedBall_zero_iff.2 (norm_partTerm_le hP1 hJ1 h.norm_part_le t))
      (mem_closedBall_zero_iff.2 (h.norm_term_le t)) hz
    exact lineMap_apply_apply (partTerm J P b') b z t ▸ mem_closedBall_zero_iff.1 h1
  · have h1 : P (lineMap (partTerm J P b') b z t (J x)) - b' t x =
        z • (P (b t (J x)) - b' t x) := by
      rw [lineMap_apply_apply, lineMap_apply_module', partTerm_apply]
      simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, map_add,
        map_smul, map_sub, hP, add_sub_cancel_right]
    rw [h1, norm_smul, Real.norm_of_nonneg hz.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz.2).trans (h.norm_sub_le t x)

end Near

omit [CompleteSpace H] in
/-- Limits on a line are turned to limits on a line. -/
private theorem turnedLimit_lineMap {v : (H →L[ℝ] H)ˣ} {u W W' : H →L[ℝ] H}
    (hW : v.1 * W = W' * v.1) (β β' : H →L[ℝ] H) (z : ℝ) :
    (v.1 * (z • W + lineMap β β' z) - u) * v⁻¹.1 =
      z • W' + lineMap ((v.1 * β - u) * v⁻¹.1) ((v.1 * β' - u) * v⁻¹.1) z := by
  have h1 : W' = v.1 * W * v⁻¹.1 := by
    rw [hW, mul_assoc, v.mul_inv, mul_one]
  rw [h1]
  simp only [lineMap_apply_module', mul_add, add_mul, sub_mul, mul_sub, mul_smul_comm,
    smul_mul_assoc, smul_sub]
  abel

/-- **The signs of operators with slow terms** and clocks are those of the operators on a part of
the values. -/
theorem IsTurnedLine.exists_nearPart {β' : 𝓧 × ℤ → H' →L[ℝ] H'} {v' : (H' →L[ℝ] H')ˣ}
    {u' : H' →L[ℝ] H'} {τ' : 𝓧 × ℤ → 𝓧 × ℤ → BorderFunction (SquarePaths H') (SquarePaths H')}
    (h : IsTurnedLine hσ (timeGreen G') β' v' u' τ') {Γ : unitInterval → H →L[ℝ] H}
    (hΓ : Continuous Γ) (hΓ0 : Γ 0 = J ∘L G' ∘L P) (hΓs : ∀ z, (Γ z).toLinearMap.IsSymmetric)
    (hΓc : ∀ z, IsCompactOperator (Γ z)) (hΓε : ∀ z y, ‖Γ z y - J (G' (P y))‖ ≤ ε * ‖y‖)
    {v : (H →L[ℝ] H)ˣ} (hv : ∀ z, IsTurn (timeGreen (Γ z)) (constTurn v) (.const ℝ (J ∘L u' ∘L P)))
    (hvJ : ∀ x, v.1 (J x) = J (v'.1 x)) (hvP : ∀ y, P y = 0 → v.1 y = y)
    (hG' : G'.toLinearMap.IsSymmetric) (hA : 1 ≤ A) (hε : 0 ≤ ε)
    (hAε : 60 * A ^ 6 * ε ≤ 1) (hC : 0 ≤ C) (hCA : C ≤ A) (hG'A : ‖G'‖ ≤ A)
    (hP : ∀ x, P (J x) = x) (hP1 : ‖P‖ ≤ 1) (hJ1 : ‖J‖ ≤ 1) {W B : 𝓧 × ℤ → H →L[ℝ] H}
    (hW : ∀ x k, v.1 * W (x, k) = W (x, k + 1) * v.1)
    (hB : ∀ x k, B (x, k + 1) = (v.1 * B (x, k) - J ∘L u' ∘L P) * v⁻¹.1)
    (hs : ∀ x, IsNearPart (Γ 1) G' J P A ε C (.const ℝ (W (x, 0))) 0 (.const ℝ (B (x, 0)))
      (.const ℝ (β' (x, 0))) (0 : SquarePaths H' →L[ℝ] Fin 0 → ℝ)) :
    ∃ τ, IsTurnedLine hσ (timeGreen (Γ 1)) (fun s => W s + B s) v (J ∘L u' ∘L P) τ ∧
      ∀ {s t n} {w w' b : ℝ →ᵇ H →L[ℝ] H} {b' : ℝ →ᵇ H' →L[ℝ] H'}
        {c : SquarePaths H' →L[ℝ] Fin n → ℝ}, IsNearPart (Γ 1) G' J P A ε C w w' b b' c →
        Tendsto (fun t => w (σ * t)) atBot (𝓝 (W s)) →
        Tendsto (fun t => w (σ * t)) atTop (𝓝 (W t)) →
        Tendsto (fun t => b (σ * t)) atBot (𝓝 (B s)) →
        Tendsto (fun t => b (σ * t)) atTop (𝓝 (B t)) →
        Tendsto (fun t => b' (σ * t)) atBot (𝓝 (β' s)) →
        Tendsto (fun t => b' (σ * t)) atTop (𝓝 (β' t)) →
          τ s t (clockOperator (timeGreen (Γ 1)) (w + b) (c ∘L P.compLpL 2 volume) ∘L
            .fst ℝ _ (Fin 0 → ℝ)) =
              τ' s t (clockOperator (timeGreen G') b' c ∘L .fst ℝ _ (Fin 0 → ℝ)) := by
  have hJP : (J ∘L G' ∘L P).toLinearMap.IsSymmetric := hΓ0 ▸ hΓs 0
  -- the part
  obtain ⟨τ₁, h1, h1'⟩ := h.exists_part hP hP1 hJ1 hvJ hvP
  have hR : J.compLpL 2 volume ∘L timeGreen G' ∘L P.compLpL 2 volume =
      timeGreen (J ∘L G' ∘L P) :=
    ContinuousLinearMap.ext fun x => (timeGreen_eq_comp hJP hG' hP (fun _ => rfl) x).symm
  rw [hR, ← hΓ0] at h1 h1'
  have hconst (s : 𝓧 × ℤ) : partTerm J P (.const ℝ (β' s)) = .const ℝ (J ∘L β' s ∘L P) :=
    BoundedContinuousFunction.ext fun t => partTerm_apply _ t
  have hterm (z : ℝ) (w b b' : ℝ →ᵇ H →L[ℝ] H) (t : ℝ) :
      (z • w + lineMap b' b z) t = z • w t + lineMap (b' t) (b t) z := by
    rw [BoundedContinuousFunction.coe_add, Pi.add_apply, lineMap_apply_apply]
    rfl
  -- the inverse moves
  obtain ⟨τ₂, h2, h2'⟩ := IsTurnedLine.exists_movedClock (hσ := hσ) (R := fun z => timeGreen (Γ z))
    (β := fun _ s => J ∘L β' s ∘L P) (τ := τ₁) (v := fun _ => v) (w := fun _ => J ∘L u' ∘L P)
    (continuous_timeGreen hΓs hΓ) (fun z => isGreen_timeGreen (hΓs z) (hΓc z)) hv continuous_const
    continuous_const (fun _ => h1.turnedLimit_eq) h1 (fun x => continuous_const) fun x z => by
      have h3 := isInvertible_fst ((hs x).isInvertible_partTerm hG' hJP hA hε hAε hC hCA hG'A hP hP1
        hJ1 (hΓε z) (hΓs z))
      rwa [hconst] at h3
  -- the terms move
  obtain ⟨τ₃, h3, h3'⟩ := IsTurnedLine.exists_movedClock (hσ := hσ)
    (R := fun z : unitInterval => timeGreen (Γ 1)) (v := fun _ => v) (w := fun _ => J ∘L u' ∘L P)
    (β := fun z s => (z : ℝ) • W s + lineMap (J ∘L β' s ∘L P) (B s) (z : ℝ)) (τ := τ₂)
    continuous_const (fun z => isGreen_timeGreen (hΓs 1) (hΓc 1)) (fun _ => hv 1) continuous_const
    continuous_const (fun z x k => by rw [turnedLimit_lineMap (hW x k), hB, h1.turnedLimit_eq])
    (by simpa using h2)
    (fun s => by
      simp only [lineMap_apply_module']
      fun_prop)
    fun s z => by
      have h3 := isInvertible_fst ((hs s).isInvertible_smul (hΓs 1) hG' hJP hA hε hAε hC hCA hG'A hP
        hP1 hJ1 z.2)
      rw [hconst] at h3
      have h4 : (z : ℝ) • BoundedContinuousFunction.const ℝ (W (s, 0)) +
          lineMap (.const ℝ (J ∘L β' (s, 0) ∘L P)) (.const ℝ (B (s, 0))) (z : ℝ) =
            .const ℝ ((z : ℝ) • W (s, 0) + lineMap (J ∘L β' (s, 0) ∘L P) (B (s, 0)) (z : ℝ)) :=
        BoundedContinuousFunction.ext (hterm z _ _ _)
      rwa [h4] at h3
  refine ⟨τ₃, by simpa using h3, fun {s t n w w' b b' c} h hw₀ hw₁ hb₀ hb₁ hb'₀ hb'₁ => ?_⟩
  have hpart {l : Filter ℝ} {x : H' →L[ℝ] H'} (hx : Tendsto (fun t => b' (σ * t)) l (𝓝 x)) :
      Tendsto (fun t => partTerm J P b' (σ * t)) l (𝓝 (J ∘L x ∘L P)) := by
    simp only [partTerm_apply]
    exact ((continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).tendsto x).comp hx
  have hlim {l : Filter ℝ} {x : H' →L[ℝ] H'} {y y' : H →L[ℝ] H}
      (hx : Tendsto (fun t => b' (σ * t)) l (𝓝 x)) (hy : Tendsto (fun t => b (σ * t)) l (𝓝 y))
      (hy' : Tendsto (fun t => w (σ * t)) l (𝓝 y')) (z : ℝ) :
      Tendsto (fun t => (z • w + lineMap (partTerm J P b') b z) (σ * t)) l
        (𝓝 (z • y' + lineMap (J ∘L x ∘L P) y z)) := by
    simp only [lineMap_apply_module']
    exact (hy'.const_smul z).add (((hy.sub (hpart hx)).const_smul z).add (hpart hx))
  have h4 := h3' (b := fun z => (z : ℝ) • w + lineMap (partTerm J P b') b (z : ℝ))
    (c := fun _ => c ∘L P.compLpL 2 volume) (s := s) (t := t)
    (by
      simp only [lineMap_apply_module']
      fun_prop) continuous_const (fun z => hlim hb'₀ hb₀ hw₀ z) (fun z => hlim hb'₁ hb₁ hw₁ z)
    fun z => h.isInvertible_smul (hΓs 1) hG' hJP hA hε hAε hC hCA hG'A hP hP1 hJ1 z.2
  have h5 := h2' (b := fun _ => partTerm J P b') (c := fun _ => c ∘L P.compLpL 2 volume) (s := s)
    (t := t) continuous_const continuous_const (fun _ => hpart hb'₀) (fun _ => hpart hb'₁)
    fun z => h.isInvertible_partTerm hG' hJP hA hε hAε hC hCA hG'A hP hP1 hJ1 (hΓε z) (hΓs z)
  have h6 := h1' (s := s) (t := t) (subset_hull _ ⟨b', hb'₀, hb'₁, rfl⟩) h.isInvertible
  simp only [Icc.coe_zero, Icc.coe_one, lineMap_apply_zero, lineMap_apply_one, zero_smul, one_smul,
    zero_add] at h4 h5
  rw [h4, h5, h6]

end FurtherProofs.InstantonKnot
