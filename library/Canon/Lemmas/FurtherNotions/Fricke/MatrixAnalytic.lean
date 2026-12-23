/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links3.Covering.DeckGroup
import Canon.Lemmas.FurtherNotions.Fricke.AnalyticNear
import Canon.Lemmas.Teichmuller.Penner.DeckLoop

/-!
# Real-analytic functions and the matrices of deck transformations

The Teichmüller space of a surface is a space of deformations of a deck group, and its standard
real-analytic structure is the one in which the matrices are coordinates.  The library calls a
function real-analytic when it is locally an analytic function of lengths of closed curves.  This is
the same: traces are lengths, and a matrix is recovered from four traces.

* `FurtherNotions.Fricke.exists_section`: near each point the matrices are real-analytic functions of
  lengths of closed curves.
* `FurtherNotions.Fricke.IsMatrixAnalytic f`: near each point `f` is a real-analytic function of the
  matrices of finitely many deck transformations and of lengths of horocycles.
* `FurtherNotions.Fricke.isRealAnalytic_iff_isMatrixAnalytic`: these are the real-analytic functions.
* `FurtherNotions.Fricke.isRealAnalytic_iff_of_compactSpace`: in particular on closed surfaces.
-/

open UpperHalfPlane Topology Filter Set Teichmuller FurtherNotions.WeilPetersson
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.Fricke

variable {S Sbar : Type*} [TopologicalSpace S] {p : ℍ → S} {ι : S → Sbar} {x : DecoratedSpace ι}

/-- A number above `2` as the trace of a diagonal matrix. -/
theorem exp_arcosh_add_inv {t : ℝ} (ht : 2 < t) :
    Real.exp (Real.arcosh (t / 2)) + (Real.exp (Real.arcosh (t / 2)))⁻¹ = t := by
  rw [← Real.exp_neg, ← mul_div_cancel₀ (Real.exp _ + _) (two_ne_zero (α := ℝ)), ← Real.cosh_eq,
    Real.cosh_arcosh (by linarith), mul_div_cancel₀ _ two_ne_zero]

/-- Every point has a metric with a diagonal deck transformation and one without zeros off the
diagonal. -/
theorem exists_diagonal (hp : IsFiniteAreaUniformization p) :
    ∃ (p₁ : ℍ → S) (hp₁ : IsFiniteAreaUniformization p₁) (a : ℝ) (ha : 1 < a) (D B : deckGroup p₁),
      FiniteAreaSpace.mk p₁ hp₁ = FiniteAreaSpace.mk p hp ∧
        D.1 = slDilation a (by positivity) ∧ B.1 0 1 ≠ 0 ∧ B.1 1 0 ≠ 0 := by
  obtain ⟨γ, hγ, h2⟩ : ∃ γ ∈ deckGroup p, 2 < γ 0 0 + γ 1 1 := by
    obtain ⟨γ, hγ, h2⟩ := exists_two_lt_abs_trace hp
    rcases lt_abs.1 h2 with h2 | h2
    · exact ⟨γ, hγ, h2⟩
    · exact ⟨-γ, fun z => by rw [neg_smul_eq]; exact hγ z, by rwa [trace_neg]⟩
  have ha : 1 < Real.exp (Real.arcosh ((γ 0 0 + γ 1 1) / 2)) :=
    Real.one_lt_exp_iff.2 (Real.arcosh_pos (by linarith))
  obtain ⟨h, hh⟩ := exists_conj_eq ha (exp_arcosh_add_inv h2).symm
  have hp₁ := comp_smul hp h⁻¹
  have hD : h * γ * h⁻¹ ∈ deckGroup (p ∘ IsometryEquiv.constSMul h⁻¹) := fun z => by
    change p (h⁻¹ • (h * γ * h⁻¹) • z) = p (h⁻¹ • z)
    rw [mul_smul, mul_smul, inv_smul_smul]
    exact hγ _
  obtain ⟨B, hB, hb, hc⟩ : ∃ B ∈ deckGroup (p ∘ IsometryEquiv.constSMul h⁻¹),
      B 0 1 ≠ 0 ∧ B 1 0 ≠ 0 := by
    obtain ⟨N₁, hN₁, h1⟩ := exists_det_mulVec_ne_zero hp₁ (v := ![1, 0]) fun h => by
      simpa using congrFun h 0
    obtain ⟨N₂, hN₂, h2⟩ := exists_det_mulVec_ne_zero hp₁ (v := ![0, 1]) fun h => by
      simpa using congrFun h 1
    replace h1 : N₁ 1 0 ≠ 0 := by simpa [Matrix.det_fin_two, Matrix.mulVec, dotProduct] using h1
    replace h2 : N₂ 0 1 ≠ 0 := by simpa [Matrix.det_fin_two, Matrix.mulVec, dotProduct] using h2
    by_cases h3 : N₁ 0 1 = 0
    · by_cases h4 : N₂ 1 0 = 0
      · have d1 := sl2_det N₁
        have d2 := sl2_det N₂
        rw [h3, zero_mul, sub_zero] at d1
        rw [h4, mul_zero, sub_zero] at d2
        refine ⟨N₁ * N₂, (deckGroup _).mul_mem hN₁ hN₂, ?_, ?_⟩
        · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h3, zero_mul,
            add_zero]
          exact mul_ne_zero (left_ne_zero_of_mul (d1 ▸ one_ne_zero)) h2
        · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h4, mul_zero,
            add_zero]
          exact mul_ne_zero h1 (left_ne_zero_of_mul (d2 ▸ one_ne_zero))
      · exact ⟨N₂, hN₂, h2, h4⟩
    · exact ⟨N₁, hN₁, h3, h1⟩
  exact ⟨_, hp₁, _, ha, ⟨_, hD⟩, ⟨B, hB⟩, mk_comp_smul hp h⁻¹, hh, hb, hc⟩

/-- A uniformization is the quotient of the hyperbolic plane by its deck transformations. -/
theorem isQuotientCoveringMap [T2Space S] (hp : IsFiniteAreaUniformization p) :
    IsQuotientCoveringMap p (deckTransformations p) := by
  obtain ⟨⟨Δ, hΔ⟩, -⟩ := hp
  refine Published3.isQuotientCoveringMap_deck
    ⟨isCoveringMap_of_orbits Δ p hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2, fun z w h => ?_⟩ hΔ.2.1.surjective
  obtain ⟨M, hM, rfl⟩ := (hΔ.2.2.2 z w).1 h
  exact ⟨Homeomorph.smul M, funext fun z => hΔ.apply_smul hM z, rfl⟩

/-- **The trace of a deck transformation as a function on the Teichmüller space**: up to sign it is
the double hyperbolic cosine of half the length of a closed curve, so it is analytic. -/
theorem exists_trace [T2Space S] (hp : IsFiniteAreaUniformization p)
    (hx : FiniteAreaSpace.mk p hp = x.forget) (M : deckGroup p) :
    ∃ t : DecoratedSpace ι → ℝ, IsAnalyticNear t x ∧ t x = M.1 0 0 + M.1 1 1 ∧
      ∀ y ρ, IsDeformation p y.forget ρ → |(ρ M) 0 0 + (ρ M) 1 1| = |t y| := by
  obtain ⟨c, l, hl, hM⟩ : ∃ (c : C(Circle, S)) (l : C(ℝ, ℍ)),
      (∀ s : ℝ, p (l s) = c (Circle.exp (2 * Real.pi * s))) ∧ M • l 0 = l 1 :=
    (isQuotientCoveringMap hp).exists_closedCurve ⟨Homeomorph.smul M.1, funext M.2⟩
  obtain ⟨s, hs, hsM⟩ : ∃ s : ℝ, |s| = 1 ∧ s * |M.1 0 0 + M.1 1 1| = M.1 0 0 + M.1 1 1 := by
    rcases le_total 0 (M.1 0 0 + M.1 1 1) with h1 | h1
    · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg h1]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h1]; ring⟩
  refine ⟨fun y => s * (2 * Real.cosh (FiniteAreaSpace.lengthFunction c y.forget / 2)),
    (IsAnalyticNear.of_lengthFunction c).comp₁ (H := fun t => s * (2 * Real.cosh (t / 2)))
      (by fun_prop), ?_, fun y ρ hρ => ?_⟩
  · beta_reduce
    rw [← hx, (isDeformation_coe hp).two_cosh_lengthFunction hl hM, hsM]
  · beta_reduce
    rw [hρ.two_cosh_lengthFunction hl hM, abs_mul, hs, one_mul, abs_abs]

/-- **The matrices as functions of the lengths.**  Near each point of the decorated Teichmüller
space the deformation of the deck group can be chosen so that all its matrices are real-analytic
functions of lengths of closed curves. -/
theorem exists_section [T2Space S] (x : DecoratedSpace ι) :
    ∃ (p : ℍ → S) (hp : IsFiniteAreaUniformization p)
      (R : DecoratedSpace ι → deckGroup p → SL(2, ℝ)), FiniteAreaSpace.mk p hp = x.forget ∧
        (∀ᶠ y in 𝓝 x, IsDeformation p y.forget (R y)) ∧
          ∀ M, R x M = M ∧ ∀ i j, IsAnalyticNear (fun y => R y M i j) x := by
  obtain ⟨p₀, hp₀, hx⟩ : ∃ (p₀ : ℍ → S) (hp₀ : IsFiniteAreaUniformization p₀),
      FiniteAreaSpace.mk p₀ hp₀ = x.forget := by
    induction x.forget using Quot.ind with | mk p => exact ⟨p.1, p.2, rfl⟩
  obtain ⟨p, hp, a₀, ha₀, D, B, hmk, hD, hb, hc⟩ := exists_diagonal hp₀
  rw [← hmk] at hx
  choose τ hτ hτx hτρ using exists_trace hp hx
  -- the frame
  let a : DecoratedSpace ι → ℝ := fun y => Real.exp (Real.arcosh (τ D y / 2))
  let α : DecoratedSpace ι → ℝ := fun y => corner (a y) (τ B y) (τ (D * B) y)
  let δ : DecoratedSpace ι → ℝ := fun y => τ B y - α y
  have hDx : τ D x / 2 = Real.cosh (Real.log a₀) := by
    rw [hτx, hD, Real.cosh_log (by positivity)]
    rfl
  have hlog : 0 < Real.log a₀ := Real.log_pos ha₀
  have hax : a x = a₀ := by
    simp only [a]
    rw [hDx, Real.arcosh_cosh hlog.le, Real.exp_log (by positivity)]
  have h1x : 1 < τ D x / 2 := hDx ▸ Real.one_lt_cosh.2 hlog.ne'
  have ha : IsAnalyticNear a x := (hτ D).comp₁ (H := fun t => Real.exp (Real.arcosh (t / 2)))
    (AnalyticAt.rexp (AnalyticAt.comp_of_eq (g := Real.arcosh) (Real.analyticAt_arcosh h1x)
      (by fun_prop) rfl))
  have hα : IsAnalyticNear α x := ha.corner (hτ B) (hτ (D * B)) (hax ▸ ha₀)
  have hδ : IsAnalyticNear δ x := (hτ B).sub hα
  have hαx : α x = B.1 0 0 := by
    simp only [α]
    rw [hax, hτx, hτx]
    exact corner_eq ha₀ hD B.1
  have hδx : δ x = B.1 1 1 := by
    simp only [δ]
    rw [hαx, hτx, add_sub_cancel_left]
  have hαδ : α x * δ x ≠ 1 := fun h => by
    have := sl2_det B.1
    rw [hαx, hδx] at h
    rw [h, sub_eq_self] at this
    exact mul_ne_zero hb hc this
  have hprod : ∀ N N' : deckGroup p, ∀ᶠ y in 𝓝 x,
      |τ N y * τ N' y - τ (N * N') y - τ (N⁻¹ * N') y| < 1 := fun N N' => by
    refine ((((hτ N).mul (hτ N')).sub (hτ (N * N'))).sub
      (hτ (N⁻¹ * N'))).continuousAt.abs.eventually_lt_const ?_
    beta_reduce
    rw [hτx, hτx, hτx, hτx, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← trace_mul_add]
    simp
  have hR : ∀ y, ∃ R : deckGroup p → SL(2, ℝ), 2 < τ D y → α y * δ y ≠ 1 →
      |τ D y * τ B y - τ (D * B) y - τ (D⁻¹ * B) y| < 1 →
        IsDeformation p y.forget R ∧ (∀ M, (R M) 0 0 + (R M) 1 1 = τ M y) ∧
          R D = slDilation (a y) (Real.exp_pos _).ne' ∧ (R B) 0 1 = B.1 0 1 := fun y => by
    by_cases h : 2 < τ D y ∧ α y * δ y ≠ 1 ∧ |τ D y * τ B y - τ (D * B) y - τ (D⁻¹ * B) y| < 1
    · obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨ρ, hρ⟩ := exists_isDeformation hp y.forget
      obtain ⟨ρ, hρ, ht⟩ := hρ.exists_trace_eq fun M => hτρ M y ρ hρ
      have h4 := hρ.map_mul (N := D) (N' := B) (by rwa [ht, ht, ht, ht])
      obtain ⟨R, h5, h6, h7, h8⟩ := hρ.exists_frame (D := D) (B := B)
        (Real.one_lt_exp_iff.2 (Real.arcosh_pos (by linarith))) ((ht D).trans
          (exp_arcosh_add_inv h1).symm) hb (by rw [← h4, ht, ht]; exact h2)
      exact ⟨R, fun _ _ _ => ⟨h5, fun M => (h6 M).trans (ht M), h7, h8⟩⟩
    · exact ⟨fun _ => 1, fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
  choose R hR using hR
  have hev : ∀ᶠ y in 𝓝 x, IsDeformation p y.forget (R y) ∧
      (∀ M, (R y M) 0 0 + (R y M) 1 1 = τ M y) ∧ R y D = slDilation (a y) (Real.exp_pos _).ne' ∧
        (R y B) 0 1 = B.1 0 1 := by
    filter_upwards [(hτ D).continuousAt.eventually_const_lt (show 2 < τ D x by linarith),
      (hα.mul hδ).continuousAt.eventually_ne hαδ, hprod D B] with y h1 h2 h3 using hR y h1 h2 h3
  have hM : ∀ M : deckGroup p, ∀ᶠ y in 𝓝 x, (fun i j => R y M i j) = recover (a y) (α y) (δ y)
      (B.1 0 1) (τ M y) (τ (D * M) y) (τ (B * M) y) (τ (D * (B * M)) y) := fun M => by
    filter_upwards [hev, ha.continuousAt.eventually_const_lt (hax ▸ ha₀),
      (hα.mul hδ).continuousAt.eventually_ne hαδ, hprod D B, hprod D M, hprod B M,
      hprod D (B * M)] with y ⟨h1, h2, h3, h4⟩ h5 h6 h7 h8 h9 h10
    have hB0 : (R y B) 0 0 = α y := by
      rw [← corner_eq h5 h3, ← h1.map_mul (by rwa [h2, h2, h2, h2]), h2, h2]
    have hB1 : (R y B) 1 1 = δ y := by rw [eq_sub_iff_add_eq', ← hB0, h2]
    rw [← recover_eq h5 h3 (h4 ▸ hb) (by rwa [hB0, hB1]) (R y M),
      ← h1.map_mul (N := D) (N' := M) (by rwa [h2, h2, h2, h2]),
      ← h1.map_mul (N := B) (N' := M) (by rwa [h2, h2, h2, h2]),
      ← h1.map_mul (N := D) (N' := B * M) (by rwa [h2, h2, h2, h2]), hB0, hB1, h4, h2, h2, h2, h2]
  refine ⟨p, hp, R, hx, hev.mono fun y h => h.1, fun M => ⟨?_, fun i j => ?_⟩⟩
  · have h1 := (hM M).self_of_nhds
    rw [hax, hαx, hδx, hτx, hτx, hτx, hτx] at h1
    ext i j
    exact congrFun (congrFun (h1.trans (recover_eq ha₀ hD hb (by rwa [← hαx, ← hδx]) M.1)) i) j
  · exact (ha.recover hα hδ (hτ M) (hτ (D * M)) (hτ (B * M)) (hτ (D * (B * M))) (hax ▸ ha₀) hb hαδ
      i j).congr ((hM M).mono fun y h => congrFun (congrFun h i) j)

/-- The function `f` on the decorated Teichmüller space is **real-analytic in the matrices** of the
deck transformations and in the lengths of the horocycles.  Let `p` be a metric of the class `x`.
Then there are finitely many deck transformations `M i` and punctures `q j` such that, for all
deformations of the deck group near the group itself and all lengths near those of `x`, the value of
`f` is a real-analytic function of the matrices of the `M i` and of the lengths at the `q j`. -/
def IsMatrixAnalytic (f : DecoratedSpace ι → ℝ) : Prop :=
  ∀ (x : DecoratedSpace ι) (p : ℍ → S) (hp : IsFiniteAreaUniformization p),
    FiniteAreaSpace.mk p hp = x.forget →
      ∃ (k m : ℕ) (M : Fin k → deckGroup p) (q : Fin m → Puncture ι)
        (F : (Fin k → Fin 2 → Fin 2 → ℝ) × (Fin m → ℝ) → ℝ),
        AnalyticAt ℝ F (fun i j l => (M i).1 j l, fun j => (x.horocycleLength (q j) : ℝ)) ∧
          ∀ᶠ v in 𝓝 (((↑) : deckGroup p → SL(2, ℝ)), x.horocycleLength),
            ∀ y : DecoratedSpace ι, IsDeformation p y.forget v.1 → y.horocycleLength = v.2 →
              f y = F (fun i j l => v.1 (M i) j l, fun j => (v.2 (q j) : ℝ))

/-- Functions that are analytic in the matrices are analytic in the lengths. -/
theorem IsMatrixAnalytic.isRealAnalytic [T2Space S] {f : DecoratedSpace ι → ℝ}
    (hf : IsMatrixAnalytic f) : DecoratedSpace.IsRealAnalytic f := fun x => by
  change IsAnalyticNear f x
  obtain ⟨p, hp, R, hx, hR, hM⟩ := exists_section x
  obtain ⟨k, m, M, q, F, hF, hev⟩ := hf x p hp hx
  have hlim : Tendsto (fun y => (R y, y.horocycleLength)) (𝓝 x) (𝓝 ((↑), x.horocycleLength)) := by
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun N => ?_)
      (continuous_snd.comp isInducing_lengths.continuous).continuousAt
    refine (IsInducing.subtypeVal : IsInducing fun A : SL(2, ℝ) => A.1).tendsto_nhds_iff.2
      (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_)
    have := ((hM N).2 i j).continuousAt.tendsto
    rwa [(hM N).1] at this
  let g : (Fin k × Fin 2 × Fin 2) ⊕ Fin m → DecoratedSpace ι → ℝ :=
    Sum.elim (fun t y => R y (M t.1) t.2.1 t.2.2) fun j y => y.horocycleLength (q j)
  let L : ((Fin k × Fin 2 × Fin 2) ⊕ Fin m → ℝ) →L[ℝ]
      (Fin k → Fin 2 → Fin 2 → ℝ) × (Fin m → ℝ) :=
    (ContinuousLinearMap.pi fun i => .pi fun j => .pi fun l => .proj (.inl (i, j, l))).prod
      (.pi fun j => .proj (.inr j))
  have hg : ∀ t, IsAnalyticNear (g t) x := by
    rintro (t | j)
    · exact (hM _).2 _ _
    · exact IsAnalyticNear.of_horocycleLength _
  refine (IsAnalyticNear.comp hg (H := fun v => F (L v)) (AnalyticAt.comp_of_eq hF (L.analyticAt _)
    (Prod.ext (funext fun i => ?_) rfl))).congr ?_
  · exact congrArg (fun N : SL(2, ℝ) => fun j l => N j l) (hM (M i)).1
  · filter_upwards [hlim.eventually hev, hR] with y h1 h2 using h1 y h2 rfl

/-- The length of a closed curve, for each metric, from one matrix. -/
theorem exists_cosh_lengthFunction [T2Space S] (hp : IsFiniteAreaUniformization p)
    (c : C(Circle, S)) : ∃ M : deckGroup p, ∀ x ρ, IsDeformation p x ρ →
      Real.cosh (FiniteAreaSpace.lengthFunction c x) = ((ρ M) 0 0 + (ρ M) 1 1) ^ 2 / 2 - 1 := by
  obtain ⟨l, -, hl, -⟩ := (isQuotientCoveringMap hp).exists_deck_of_closedCurve c
  obtain ⟨⟨Δ, hΔ⟩, -⟩ := hp
  obtain ⟨M, hM, hMl⟩ := (hΔ.2.2.2 (l 0) (l 1)).1 (by simp [hl])
  refine ⟨⟨M, fun z => hΔ.apply_smul hM z⟩, fun x ρ hρ => ?_⟩
  have h2 := hρ.two_cosh_lengthFunction hl (M := ⟨M, fun z => hΔ.apply_smul hM z⟩) hMl
  have h3 := Real.cosh_sq (FiniteAreaSpace.lengthFunction c x / 2)
  have h4 := Real.cosh_two_mul (FiniteAreaSpace.lengthFunction c x / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h4
  rw [← sq_abs, ← h2]
  linarith

/-- The length of a closed curve is a real-analytic function of one matrix, if the curve is a
geodesic for each metric or for none. -/
theorem exists_lengthFunction_eq [T2Space S] (hp : IsFiniteAreaUniformization p) (c : C(Circle, S))
    (h : (∀ x, 0 < FiniteAreaSpace.lengthFunction c x) ∨
      ∀ x, FiniteAreaSpace.lengthFunction c x = 0) :
    ∃ (M : deckGroup p) (K : (Fin 2 → Fin 2 → ℝ) → ℝ), AnalyticAt ℝ K (fun i j => M.1 i j) ∧
      ∀ x ρ, IsDeformation p x ρ →
        K (fun i j => ρ M i j) = FiniteAreaSpace.lengthFunction c x := by
  rcases h with h | h
  · obtain ⟨M, h1⟩ := exists_cosh_lengthFunction hp c
    refine ⟨M, fun A => Real.arcosh ((A 0 0 + A 1 1) ^ 2 / 2 - 1), ?_, fun x ρ hρ => ?_⟩
    · let L : Fin 2 → (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ := fun j =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).comp
          (ContinuousLinearMap.proj j)
      refine AnalyticAt.comp_of_eq (g := Real.arcosh) (Real.analyticAt_arcosh ?_)
        ((((((L 0).analyticAt _).add ((L 1).analyticAt _)).pow 2).div_const).sub
          analyticAt_const) rfl
      exact (Real.one_lt_cosh.2 (h _).ne').trans_eq (h1 _ _ (isDeformation_coe hp))
    · beta_reduce
      rw [← h1 x ρ hρ, Real.arcosh_cosh (h x).le]
  · exact ⟨1, fun _ => 0, analyticAt_const, fun x _ _ => (h x).symm⟩

/-- **Functions that are analytic in the lengths are analytic in the matrices**, if each closed
curve is a geodesic for each metric or for none. -/
theorem isMatrixAnalytic [T2Space S] (h : ∀ c : C(Circle, S),
    (∀ x, 0 < FiniteAreaSpace.lengthFunction c x) ∨ ∀ x, FiniteAreaSpace.lengthFunction c x = 0)
    {f : DecoratedSpace ι → ℝ} (hf : DecoratedSpace.IsRealAnalytic f) : IsMatrixAnalytic f := by
  intro x p hp hx
  obtain ⟨k, m, c, q, G, hG, hev⟩ := hf x
  choose N K hKa hK using fun c => exists_lengthFunction_eq hp c (h c)
  have hx' : IsDeformation p x.forget (↑) := hx ▸ isDeformation_coe hp
  -- the lengths are continuous functions of the matrices
  let Φ : (deckGroup p → SL(2, ℝ)) × (Puncture ι → {h : ℝ // 0 < h}) →
      (C(Circle, S) → ℝ) × (Puncture ι → {h : ℝ // 0 < h}) := fun v =>
    (fun c => K c fun i j => v.1 (N c) i j, v.2)
  have hΦ : ContinuousAt Φ ((↑), x.horocycleLength) := by
    refine (continuousAt_pi.2 fun c => ?_).prodMk continuousAt_snd
    exact ContinuousAt.comp (g := K c) (hKa c).continuousAt
      ((IsInducing.subtypeVal : IsInducing fun A : SL(2, ℝ) => A.1).continuous.comp
        ((continuous_apply (N c)).comp continuous_fst)).continuousAt
  have hΦy : ∀ (y : DecoratedSpace ι) (ρ), IsDeformation p y.forget ρ → Φ (ρ, y.horocycleLength) =
      (fun c => FiniteAreaSpace.lengthFunction c y.forget, y.horocycleLength) := fun y ρ hρ =>
    Prod.ext (funext fun c => hK c _ ρ hρ) rfl
  rw [isInducing_lengths.nhds_eq_comap] at hev
  obtain ⟨W, hW, hWG⟩ := hev
  rw [← hΦy x _ hx'] at hW
  refine ⟨k, m, fun i => N (c i), q, fun v => G (fun i => K (c i) (v.1 i), v.2), ?_, ?_⟩
  · refine AnalyticAt.comp_of_eq hG ((AnalyticAt.pi fun i => ?_).prod analyticAt_snd)
      (Prod.ext (funext fun i => hK (c i) _ _ hx') rfl)
    let L : ((Fin k → Fin 2 → Fin 2 → ℝ) × (Fin m → ℝ)) →L[ℝ] Fin 2 → Fin 2 → ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
    exact AnalyticAt.comp_of_eq (hKa (c i)) (L.analyticAt _) rfl
  · filter_upwards [hΦ hW] with v hv y hρ hy
    have h1 : f y = _ := hWG (a := y) (by rw [mem_preimage, ← hΦy y _ hρ, hy]; exact hv)
    rw [h1, ← hy]
    exact congrArg (fun u => G (u, _)) (funext fun i => (hK (c i) _ _ hρ).symm)

/-- **The two real-analytic structures of the Teichmüller space agree**: real-analytic functions of
lengths are real-analytic functions of the matrices of deck transformations, and conversely. -/
theorem isRealAnalytic_iff_isMatrixAnalytic [T2Space S] (h : ∀ c : C(Circle, S),
    (∀ x, 0 < FiniteAreaSpace.lengthFunction c x) ∨ ∀ x, FiniteAreaSpace.lengthFunction c x = 0)
    {f : DecoratedSpace ι → ℝ} : DecoratedSpace.IsRealAnalytic f ↔ IsMatrixAnalytic f :=
  ⟨isMatrixAnalytic h, IsMatrixAnalytic.isRealAnalytic⟩

/-- On a closed surface a closed curve is a geodesic for each metric, or shrinks to a point. -/
theorem lengthFunction_pos_or_eq_zero [CompactSpace S] [T2Space S] (c : C(Circle, S)) :
    (∀ x, 0 < FiniteAreaSpace.lengthFunction c x) ∨
      ∀ x, FiniteAreaSpace.lengthFunction c x = 0 := by
  have h0 : ∀ x, 0 ≤ FiniteAreaSpace.lengthFunction c x := fun x => by
    refine Real.sInf_nonneg ?_
    rintro _ ⟨_, _, -, _, _, -, -, rfl⟩
    exact dist_nonneg
  by_contra! h
  obtain ⟨⟨x, hx⟩, y, hy⟩ := h
  induction x using Quot.ind with | mk p =>
  obtain ⟨p, hp⟩ := p
  obtain ⟨M, hM⟩ := exists_cosh_lengthFunction hp c
  obtain ⟨ρ, hρ⟩ := exists_isDeformation hp y
  have h1 := hM _ _ (isDeformation_coe hp)
  rw [show FiniteAreaSpace.lengthFunction c (FiniteAreaSpace.mk p hp) = 0 from hx.antisymm (h0 _),
    Real.cosh_zero] at h1
  have h2 : ∀ z : ℍ, M.1 • z = z := fun z => by
    rcases two_lt_abs_trace hp M.2 with h2 | h2 | h2
    · rw [h2, one_smul]
    · rw [h2, neg_smul_eq, one_smul]
    · nlinarith [sq_abs (M.1 0 0 + M.1 1 1)]
  have h3 : ∀ z : ℍ, ρ M • z = (1 : SL(2, ℝ)) • z := fun z => by
    obtain ⟨p', -, φ, -, -, hφ⟩ := hρ
    obtain ⟨w, rfl⟩ := φ.surjective z
    rw [← hφ, one_smul]
    exact congrArg φ (h2 w)
  have h4 := hM y ρ hρ
  refine (Real.one_lt_cosh.2 hy).ne' (h4.trans ?_)
  rcases eq_or_eq_neg_of_smul h3 with h5 | h5 <;> rw [h5] <;> norm_num

/-- **The real-analytic structure of the Teichmüller space of a closed surface**: the functions that
are real-analytic in the matrices of deck transformations. -/
theorem isRealAnalytic_iff_of_compactSpace [CompactSpace S] [T2Space S] {f : DecoratedSpace ι → ℝ} :
    DecoratedSpace.IsRealAnalytic f ↔ IsMatrixAnalytic f :=
  isRealAnalytic_iff_isMatrixAnalytic lengthFunction_pos_or_eq_zero

end FurtherNotions.Fricke
