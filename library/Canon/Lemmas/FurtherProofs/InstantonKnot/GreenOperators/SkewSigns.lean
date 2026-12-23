/-
Signs of skew-adjoint operators over a line, and isometries of the values.
-/

import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Linear
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SkewTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingNormal

/-!
# Signs of skew-adjoint operators over a line

An operator `D` over a line with `⟪D u, N u⟫ = 0` for an isometry `N` of the values has a
distinguished sign: it becomes invertible if `N` is added, and invertible operators with energy have
the sign one.  Isometries of the values which commute with `N` keep these signs.  They are complex
signs if `N` and the limits are complex linear.

## Main definition

* `FurtherProofs.InstantonKnot.IsSkewSign σ G N β₀ β₁ ω`: the distinguished signs.

## Main results

* `FurtherProofs.InstantonKnot.IsSkewBy.exists_isGreenLine`: they are coherent.
* `FurtherProofs.InstantonKnot.IsSkewSign.eq_one`: operators whose further unknowns and equations
  are adjoint to each other have the sign one.
* `FurtherProofs.InstantonKnot.IsSkewSign.eq_of_isTurn`: **isometries keep these signs.**
* `FurtherProofs.InstantonKnot.IsSkewSign.isMultiple_complexSigns`: **these signs are complex
  ones.**
-/

open scoped Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory
open FloerAnalysis (fibreMul)
open private IsSkewBy.exists_isSignedLine_one IsSkewBy.exists_path from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SkewTerms

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G : PathOperator H}
  {N g c J C β₀ β₁ β₀' β₁' : H →L[ℝ] H} {σ : ℝ}
  {ω ω' : BorderFunction (SquarePaths H) (SquarePaths H)}

theorem IsComplexFor.onUnknowns_comp_onUnknowns (h : IsComplexFor G J C) :
    onUnknowns G J C ∘L onUnknowns G J C = -.id ℝ (SquarePaths H) :=
  ContinuousLinearMap.ext h.onUnknowns_onUnknowns

theorem IsComplexFor.compLpL_comp_compLpL (h : IsComplexFor G J C) :
    J.compLpL 2 volume ∘L J.compLpL 2 volume = -.id ℝ (SquarePaths H) :=
  ContinuousLinearMap.ext h.apply_apply

/-- The signs `ω` of the operators with the limits `β₀` and `β₁` are continued while multiples of
the isometry `N` are added to the limits.  Then operators with energy have the sign one. -/
def IsSkewSign (σ : ℝ) (G : PathOperator H) (N β₀ β₁ : H →L[ℝ] H)
    (ω : BorderFunction (SquarePaths H) (SquarePaths H)) : Prop :=
  ∃ (D : ℝ → PathOperator H) (ς : ℝ → BorderFunction (SquarePaths H) (SquarePaths H)),
    OrientsMoving D (fun z => greenHull σ G (β₀ + z • N) (β₁ + z • N)) ς ∧
      IsMultiple 1 (greenHull σ G β₀ β₁) (ς 0) ω ∧
      ∀ b : ℝ →ᵇ H →L[ℝ] H, Tendsto (fun t => b (σ * t)) atBot (𝓝 (β₀ + N)) →
        Tendsto (fun t => b (σ * t)) atTop (𝓝 (β₁ + N)) → (∀ t x, ⟪b t x, N x⟫ = ‖x‖ ^ 2) →
          ς 1 (withoutBorder (greenOperator G b)) = 1

/-- **Turned operators** `1 + b R` are such operators. -/
theorem IsTurn.exists_comp_greenOperator (hg : IsTurn G (.const ℝ g) (.const ℝ c))
    (h₀ : g ∘L β₀ = c + β₀' ∘L g) (h₁ : g ∘L β₁ = c + β₁' ∘L g) {b : ℝ →ᵇ H →L[ℝ] H}
    (hb₀ : Tendsto (fun t => b (σ * t)) atBot (𝓝 β₀))
    (hb₁ : Tendsto (fun t => b (σ * t)) atTop (𝓝 β₁)) : ∃ b' : ℝ →ᵇ H →L[ℝ] H,
      Tendsto (fun t => b' (σ * t)) atBot (𝓝 β₀') ∧ Tendsto (fun t => b' (σ * t)) atTop (𝓝 β₁') ∧
        (∀ t, g ∘L b t = c + b' t ∘L g) ∧ g.compLpL 2 volume ∘L greenOperator G b =
          greenOperator G b' ∘L turnUnknowns G (.const ℝ g) (.const ℝ c) := by
  obtain ⟨γ', -, h2, h3, -⟩ := hg.exists_inverse
  have h4 {β β' : H →L[ℝ] H} (hβ : g ∘L β = c + β' ∘L g) : (g ∘L β - c) ∘L γ' 0 = β' := by
    rw [hβ, add_sub_cancel_left, ContinuousLinearMap.comp_assoc]
    exact (congrArg (β' ∘L ·) (h2 0)).trans (ContinuousLinearMap.comp_id β')
  have h5 : Continuous fun β : H →L[ℝ] H => (g ∘L β - c) ∘L γ' 0 := by fun_prop
  let b' : ℝ →ᵇ H →L[ℝ] H := (.const ℝ g * b - .const ℝ c) * .const ℝ (γ' 0)
  have h6 (t : ℝ) : g ∘L b t = c + b' t ∘L g := by
    change g ∘L b t = c + ((g ∘L b t - c) ∘L γ' 0) ∘L g
    rw [ContinuousLinearMap.comp_assoc, show γ' 0 ∘L g = .id ℝ H from h3 0,
      ContinuousLinearMap.comp_id, add_sub_cancel]
  refine ⟨b', h4 h₀ ▸ (h5.tendsto β₀).comp hb₀, h4 h₁ ▸ (h5.tendsto β₁).comp hb₁, h6,
    ContinuousLinearMap.ext fun f => ?_⟩
  exact (fibreMul_const g _).symm.trans
    (DFunLike.congr_fun (hg.comp_greenOperator (b := b') (b' := b) h6) f)

/-- Operators with energy exist between any two limits. -/
private theorem IsSkewBy.exists_term (h : IsSkewBy G N) (hσ : σ * σ = 1)
    (h₀ : ∀ x, ⟪β₀ x, N x⟫ = 0) (h₁ : ∀ x, ⟪β₁ x, N x⟫ = 0) : ∃ b : ℝ →ᵇ H →L[ℝ] H,
      Tendsto (fun t => b (σ * t)) atBot (𝓝 (β₀ + N)) ∧
      Tendsto (fun t => b (σ * t)) atTop (𝓝 (β₁ + N)) ∧ (∀ t x, ⟪b t x, N x⟫ = ‖x‖ ^ 2) ∧
        ∀ t, ∃ r : ℝ, b t = β₁ + N + r • (β₀ - β₁) := by
  have h2 (t : ℝ) : t = σ * (σ * t) := by rw [← mul_assoc, hσ, one_mul]
  have h3 (t : ℝ) : stopped σ 0 (β₁ + N) (.const ℝ (β₀ + N)) t =
      β₁ + N + max 0 (min 1 (0 + 1 - σ * t)) • (β₀ - β₁) :=
    congrArg (β₁ + N + max 0 (min 1 (0 + 1 - σ * t)) • ·) (add_sub_add_right_eq_sub β₀ β₁ N)
  refine ⟨stopped σ 0 (β₁ + N) (.const ℝ (β₀ + N)), tendsto_stopped_of_atBot (tendsto_id.congr h2)
    tendsto_const_nhds, tendsto_stopped_of_atTop (tendsto_id.congr h2), fun t x => ?_,
      fun t => ⟨_, h3 t⟩⟩
  rw [h3]
  change ⟪β₁ x + N x + (_ : ℝ) • (β₀ x - β₁ x), N x⟫ = _
  rw [inner_add_left, inner_add_left, real_inner_smul_left, inner_sub_left, h₀, h₁, sub_self,
    mul_zero, add_zero, zero_add, real_inner_self_eq_norm_sq, h.norm_map]

variable [CompleteSpace H] {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}

/-- **The signs of skew-adjoint operators** are coherent. -/
theorem IsSkewBy.exists_isGreenLine (h : IsSkewBy G N) (hG : IsGreen G) (hσ : σ * σ = 1)
    (hβ : ∀ s x, ⟪β s x, N x⟫ = 0) (hi : ∀ s, (greenOperator G (.const ℝ (β s))).IsInvertible) :
    ∃ ω, IsGreenLine hσ G β ω ∧ ∀ s t, IsSkewSign σ G N (β s) (β t) (ω s t) := by
  have hi' (s) (z : ℝ) : (greenOperator G (.const ℝ (β s + z • N))).IsInvertible := by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [zero_smul, add_zero]
      exact hi s
    · exact h.isInvertible hz fun _ => h.inner_add_smul (hβ s) z
  obtain ⟨τ₁, hτ₁, h1⟩ := IsSkewBy.exists_isSignedLine_one h hG hσ fun s =>
    h.inner_add_smul (hβ s) 1
  have hc (s) : Continuous fun z : ℝ => β s + z • N := by fun_prop
  choose D hD using fun s t => hG.exists_isMoving hσ (hc s) (hc t) (fun z => hi' s z)
    fun z => hi' t z
  obtain ⟨τ, hτ, h2⟩ := hτ₁.exists_orientsMoving (z₀ := (1 : ℝ))
    (𝒟 := fun z s t => greenOperators σ G (β s + z • N) (β t + z • N))
    (fun z r s t => .of_forall fun a => hG.isGlueing hσ a (hi' r z) (hi' s z) (hi' t z))
    ⟨2, .of_forall fun a => .of_forall fun r => isBoundedBy_timePieces hσ a r⟩ hD
  choose ω hω h3 using fun z : ℝ => hG.exists_isGreenLine (fun s => hi' s z) (h2 z)
  refine ⟨ω 0, by simpa using hω 0, fun s t => ?_⟩
  -- the hulls move in the same way as the classes
  have h4 : IsMoving (D s t) fun z => greenHull σ G (β s + z • N) (β t + z • N) := by
    obtain ⟨h5, h6, h7⟩ := hD s t
    constructor
    all_goals first
      | exact (hD s t).continuous
      | exact fun z => (hω z).isSignedLine.isOperatorClass s t
      | intros
        obtain ⟨K, hK, hT⟩ := ‹_ ∈ greenHull σ G _ _›
        refine ⟨_, (by first
          | (apply h7; exact hK)
          | (apply h6; exact hK)
          | (apply h5; exact hK)), ?_⟩
        convert hT using 1
        abel
  obtain ⟨ς, hς, h5⟩ := h4.exists_orientsMoving ((hω 0).isSignedLine.orients s t)
  have h6 (z : ℝ) {T : PathOperator H}
      (hT : T ∈ greenOperators σ G (β s + z • N) (β t + z • N)) :
      T ∈ greenHull σ G (β s + z • N) (β t + z • N) := subset_hull _ hT
  have h7 : OrientsMoving (D s t)
      (fun z => greenOperators σ G (β s + z • N) (β t + z • N)) ς :=
    { toIsMoving := hD s t
      orients := fun z => ⟨fun hS hS' => (hς.orients z).mul_eq_sign (h6 z hS) (h6 z hS')⟩
      eventually_eq := fun hS i => hς.eventually_eq (h6 _ hS) i }
  have h8 : IsMultiple 1 (greenOperators σ G (β s + (0 : ℝ) • N) (β t + (0 : ℝ) • N))
      (τ s t 0) (ς 0) := fun p q S hS i =>
    (h5 S (h6 0 hS) i).trans (congrArg (1 * ·) ((h3 0 s t S hS i).trans (one_mul _)))
  have h9 := (hτ s t).1.isMultiple h7 (z₀ := (0 : ℝ)) h8 1
  refine ⟨D s t, ς, hς, fun p q S hS i => ?_, fun b hb₀ hb₁ hb => ?_⟩
  · exact ((h5 S (by simpa only [zero_smul, add_zero] using hS) i).trans
      (one_mul _)).symm.trans (one_mul _).symm
  have h10 : greenOperator G b ∈ greenOperators σ G (β s + (1 : ℝ) • N) (β t + (1 : ℝ) • N) := by
    rw [one_smul]
    exact ⟨b, hb₀, hb₁, rfl⟩
  have h11 := isInvertible_withoutBorder (h.isInvertible (z := 1) one_ne_zero fun t x => by
    rw [hb, one_mul])
  have h12 := h1 (s := s) (t := t) (K := greenOperator G b)
    ⟨b, by rwa [one_smul], by rwa [one_smul], fun t x => by rw [hb, one_mul], rfl⟩
  exact (h9 (withoutBorder (greenOperator G b)) h10 h11).trans
    ((one_mul _).trans (((hτ s t).2 (withoutBorder (greenOperator G b)) h10 h11).trans
      ((one_mul _).trans h12)))

variable (h : IsSkewSign σ G N β₀ β₁ ω) (hN : IsSkewBy G N)

include h hN

/-- **Operators whose further unknowns and equations are adjoint** to each other have the sign
one. -/
theorem IsSkewSign.eq_one {b : ℝ →ᵇ H →L[ℝ] H} (hb₀ : Tendsto (fun t => b (σ * t)) atBot (𝓝 β₀))
    (hb₁ : Tendsto (fun t => b (σ * t)) atTop (𝓝 β₁)) (hb : ∀ t x, ⟪b t x, N x⟫ = 0) {p q : ℕ}
    (hpq : p = q) {ψ : Fin p → SquarePaths H}
    {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
    (hS : ∀ x, (S x).1 = greenOperator G b x.1 + ∑ i, x.2 i • ψ i)
    (hS' : ∀ x i, (S x).2 (Fin.cast hpq i) = -⟪ψ i, N.compLpL 2 volume (G x.1)⟫)
    (hi : S.IsInvertible) : ω S = 1 := by
  subst hpq
  obtain ⟨D, ς, hς, h1, h2⟩ := h
  obtain ⟨T, hT, rfl, hTc, hTi, h3⟩ := IsSkewBy.exists_path hN hb hS hS' hi
  have h4 (z : ℝ) : corner (T z) ∈ greenHull σ G (β₀ + z • N) (β₁ + z • N) :=
    subset_hull (greenOperators σ G (β₀ + z • N) (β₁ + z • N))
      ⟨b + BoundedContinuousFunction.const ℝ (z • N), hb₀.add_const _, hb₁.add_const _, hTc z⟩
  have h5 (t x) := hN.inner_add_smul (hb t) 1 x
  have h6 := (hς.orients 1).eq_withoutBorder rfl (h4 1) (hTi 1) (fun x hx => by
    rw [hTc] at hx
    exact (hN.isInvertible one_ne_zero h5).injective (hx.trans (map_zero _).symm)) h3
  have h7 := h4 0
  rw [zero_smul, add_zero, add_zero] at h7
  rw [h1 _ h7 (hTi 0), hς.eq_of_continuous hT h4 hTi 0 1, ← h6, hTc, one_mul]
  refine h2 _ ?_ ?_ fun t x => ?_
  · simpa using hb₀.add_const ((1 : ℝ) • N)
  · simpa using hb₁.add_const ((1 : ℝ) • N)
  · simpa using h5 t x

/-- **Isometries keep these signs** if they commute with `N`. -/
theorem IsSkewSign.eq_of_isTurn (hσ : σ * σ = 1) (hβ₀ : ∀ x, ⟪β₀ x, N x⟫ = 0)
    (hβ₁ : ∀ x, ⟪β₁ x, N x⟫ = 0) (h' : IsSkewSign σ G N β₀' β₁' ω')
    (hg : IsTurn G (.const ℝ g) (.const ℝ c)) (hgi : ∀ x, ‖g x‖ = ‖x‖) (hgN : N ∘L g = g ∘L N)
    (hc : ∀ x, ⟪c x, N (g x)⟫ = 0) (h₀ : g ∘L β₀ = c + β₀' ∘L g) (h₁ : g ∘L β₁ = c + β₁' ∘L g)
    {p q : ℕ} {S S' : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
    (hS : corner S ∈ greenHull σ G β₀ β₁) (hi : S.IsInvertible)
    (hSS' : (g.compLpL 2 volume).prodMap (.id ℝ _) ∘L S =
      S' ∘L (turnUnknowns G (.const ℝ g) (.const ℝ c)).prodMap (.id ℝ _)) : ω' S' = ω S := by
  obtain ⟨D, ς, hς, h2, h3⟩ := h
  obtain ⟨D', ς', hς', h2', h3'⟩ := h'
  obtain ⟨u, hu⟩ := hg.isInvertible_turnUnknowns
  obtain ⟨e, he⟩ := hg.isInvertible_compLpL
  have h4 {β β' : H →L[ℝ] H} (hβ : g ∘L β = c + β' ∘L g) (z : ℝ) :
      g ∘L (β + z • N) = c + (β' + z • N) ∘L g := by
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, ← hgN, hβ,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, add_assoc]
  have h5 (z : ℝ) (T) (hT : T ∈ greenHull σ G (β₀ + z • N) (β₁ + z • N)) :
      e.toContinuousLinearMap ∘L T ∘L u.symm.toContinuousLinearMap ∈
        greenHull σ G (β₀' + z • N) (β₁' + z • N) := by
    refine hg.comp_mem_greenHull (h4 h₀ z) (h4 h₁ z) hT ?_
    rw [← he, ← hu]
    exact ContinuousLinearMap.ext fun f => by simp
  have h6 := hς'.of_carried hς.toIsMoving h5
  -- both signs are one for an operator with energy
  obtain ⟨b, hb₀, hb₁, hb, -⟩ := hN.exists_term hσ hβ₀ hβ₁
  have h7 {β β' : H →L[ℝ] H} (hβ : g ∘L β = c + β' ∘L g) : g ∘L (β + N) = c + (β' + N) ∘L g := by
    simpa using h4 hβ 1
  obtain ⟨b', hb₀', hb₁', hbb', hK⟩ := hg.exists_comp_greenOperator (h7 h₀) (h7 h₁) hb₀ hb₁
  have h8 (t x) : ⟪b' t x, N x⟫ = ‖x‖ ^ 2 := by
    obtain ⟨x, rfl⟩ := hg.isInvertible.surjective x
    have h8 : b' t (g x) = g (b t x) - c x :=
      eq_sub_of_add_eq' (DFunLike.congr_fun (hbb' t) x).symm
    have h9 : N (g x) = g (N x) := DFunLike.congr_fun hgN x
    rw [h8, inner_sub_left, hc, sub_zero, h9, hgi,
      (LinearMap.norm_map_iff_inner_map_map g).1 hgi, hb]
  have h9 : carried u e (withoutBorder (greenOperator G b)) =
      withoutBorder (greenOperator G b') := by
    rw [← he, ← hu] at hK
    refine ContinuousLinearMap.ext fun x => Prod.ext ?_ rfl
    exact (DFunLike.congr_fun hK (u.symm x.1)).trans
      (congrArg (greenOperator G b') (u.apply_symm_apply x.1))
  have h10 : greenOperator G b ∈ greenHull σ G (β₀ + (1 : ℝ) • N) (β₁ + (1 : ℝ) • N) := by
    rw [one_smul]
    exact subset_hull (greenOperators σ G (β₀ + N) (β₁ + N)) ⟨b, hb₀, hb₁, rfl⟩
  obtain ⟨k, hk, h11⟩ := (hς.orients 1).exists_isMultiple (h6.orients 1) (hς.isOperatorClass 1)
  have h12 : ς' 1 (carried u e (withoutBorder (greenOperator G b))) =
      k * ς 1 (withoutBorder (greenOperator G b)) :=
    h11 _ h10 (isInvertible_withoutBorder (hN.isInvertible (z := 1) one_ne_zero fun t x => by
      rw [hb, one_mul]))
  rw [h9, h3' b' hb₀' hb₁' h8, h3 b hb₀ hb₁ hb, mul_one] at h12
  subst h12
  have h13 : carried u e S = S' := by
    rw [← he, ← hu] at hSS'
    exact ContinuousLinearMap.ext fun x => (DFunLike.congr_fun hSS' (u.symm x.1, x.2)).trans
      (congrArg (fun f => S' (f, x.2)) (u.apply_symm_apply x.1))
  have h14 : corner S ∈ greenHull σ G (β₀ + (0 : ℝ) • N) (β₁ + (0 : ℝ) • N) := by
    simpa only [zero_smul, add_zero] using hS
  have h15 : ς' 0 (carried u e S) = 1 * ς 0 S := hς.isMultiple h6 h11 0 S h14 hi
  have h16 := h5 0 _ h14
  simp only [zero_smul, add_zero] at h16
  rw [← h13, h2' _ (by rwa [corner_carried]) (isInvertible_carried hi), h15, h2 S hS hi, one_mul]

/-- **These signs are complex ones** if the isometry `N` and the limits are complex linear. -/
theorem IsSkewSign.isMultiple_complexSigns (hσ : σ * σ = 1) (hβ₀ : ∀ x, ⟪β₀ x, N x⟫ = 0)
    (hβ₁ : ∀ x, ⟪β₁ x, N x⟫ = 0) (hJ : IsComplexFor G J C) (hJN : N ∘L J = J ∘L N)
    (h₀ : conjugateTerm J C β₀ = β₀) (h₁ : conjugateTerm J C β₁ = β₁) :
    IsMultiple 1 (greenHull σ G β₀ β₁)
      (complexSigns (onUnknowns G J C) (J.compLpL 2 volume)) ω := by
  obtain ⟨D, ς, hς, h2, h3⟩ := h
  have hJ₁ := hJ.onUnknowns_comp_onUnknowns
  have hJ₂ := hJ.compLpL_comp_compLpL
  have h4 (x : H) : J (N (J x)) = -N x := (DFunLike.congr_fun hJN (J x)).symm.trans
    ((congrArg N (DFunLike.congr_fun hJ.comp_self x)).trans (map_neg N x))
  have h5 {β : H →L[ℝ] H} (hβ : conjugateTerm J C β = β) (x : H) :
      J (β (J x)) = -(β x + J (C x)) := by
    rw [← congrArg (· x + J (C x)) hβ]
    simp [conjugateTerm]
  have h6 (r : ℝ) : conjugateTerm J C (β₁ + N + r • (β₀ - β₁)) = β₁ + N + r • (β₀ - β₁) := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [conjugateTerm, add_apply, neg_apply, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, map_add, map_smul, map_sub, h4, h5 h₀, h5 h₁]
    module
  have h7 {β : H →L[ℝ] H} (hβ : conjugateTerm J C β = β) (z : ℝ) :
      conjugateTerm J C (β + z • N) = β + z • N := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [conjugateTerm, add_apply, neg_apply, smul_apply,
      ContinuousLinearMap.comp_apply, map_add, map_smul, h4, h5 hβ]
    module
  have h8 := hς.toIsMoving.orientsMoving_complexSigns hJ₁ hJ₂ fun z T hT => by
    have h8 := hJ.neg_comp_comp_mem_greenHull hT
    rw [h7 h₀ z, h7 h₁ z] at h8
    have h9 := PropertyP.comp_mem_approximable (J.compLpL 2 volume)
      ((hς.isOperatorClass z).sub_mem hT h8)
    have h10 : J.compLpL 2 volume ∘L (-(J.compLpL 2 volume ∘L T ∘L onUnknowns G J C) - T) =
        T ∘L onUnknowns G J C - J.compLpL 2 volume ∘L T := by
      refine ContinuousLinearMap.ext fun f => ?_
      change J.compLpL 2 volume (-J.compLpL 2 volume (T (onUnknowns G J C f)) - T f) =
        T (onUnknowns G J C f) - J.compLpL 2 volume (T f)
      rw [map_sub, map_neg, hJ.apply_apply, neg_neg]
    rwa [h10] at h9
  -- both signs are one for a complex linear operator with energy
  obtain ⟨b, hb₀, hb₁, hb, hbr⟩ := hN.exists_term hσ hβ₀ hβ₁
  have h9 := isInvertible_withoutBorder (hN.isInvertible (z := 1) one_ne_zero fun t x => by
    rw [hb, one_mul])
  have h10 : complexSigns (onUnknowns G J C) (J.compLpL 2 volume)
      (withoutBorder (greenOperator G b)) = 1 := by
    have h10 := hJ.comp_greenOperator_comp (b := b) (b' := b) fun t => by
      obtain ⟨r, hr⟩ := hbr t
      rw [hr, h6]
    have h11 (f : SquarePaths H) : greenOperator G b (onUnknowns G J C f) =
        J.compLpL 2 volume (greenOperator G b f) := by
      have h12 := congrArg (J.compLpL 2 volume) (DFunLike.congr_fun h10 f)
      have h13 := (hJ.apply_apply (greenOperator G b (onUnknowns G J C f))).symm.trans h12
      rw [neg_apply, map_neg, neg_inj] at h13
      exact h13
    exact complexSigns_eq_one hJ₁ hJ₂ .zero .zero (ContinuousLinearMap.ext fun f =>
      Prod.ext (h11 f.1) (Subsingleton.elim _ _)) h9
  have h11 : greenOperator G b ∈ greenHull σ G (β₀ + (1 : ℝ) • N) (β₁ + (1 : ℝ) • N) := by
    rw [one_smul]
    exact subset_hull (greenOperators σ G (β₀ + N) (β₁ + N)) ⟨b, hb₀, hb₁, rfl⟩
  obtain ⟨k, hk, h12⟩ := (h8.orients 1).exists_isMultiple (hς.orients 1) (hς.isOperatorClass 1)
  have h13 := h12 (withoutBorder (greenOperator G b)) h11 h9
  rw [h3 b hb₀ hb₁ hb, h10, mul_one] at h13
  subst h13
  intro p q S hS hi
  rw [h2 S hS hi, h8.isMultiple hς h12 0 S (by simpa only [zero_smul, add_zero] using hS) hi,
    one_mul]

end FurtherProofs.InstantonKnot
