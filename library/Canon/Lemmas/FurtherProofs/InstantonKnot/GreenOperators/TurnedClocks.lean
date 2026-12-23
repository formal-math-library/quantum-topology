/-
Constant turns of operators over a line with clocks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovedTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Passages
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SlowClocks

/-!
# Turns of operators with clocks

Turns of the values carry operators with clocks and further unknowns to such operators. To know
that coherent signs are kept, it is enough to look at one such operator. So if the signs of
operators for values in another space are given by these operators, turns keep the new signs, too.

## Main results

* `FurtherProofs.InstantonKnot.exists_isInvertible_coprod`: clocks exist.
* `FurtherProofs.InstantonKnot.IsGreenLine.exists_forall_clocks`: clocks for passages between
  finitely many limits.
* `FurtherProofs.InstantonKnot.IsTurn.turnedOperator_coprod`: turned operators with clocks.
* `FurtherProofs.InstantonKnot.IsGreenLine.turnsSigns`: **one operator is enough** to compare
  signs.
* `FurtherProofs.InstantonKnot.IsGreenLine.eventually_turnsSigns`: **turns keep signs** which are
  given by operators with clocks.
-/

open scoped BoundedContinuousFunction RealInnerProductSpace Topology
open Set Filter MeasureTheory
open FloerAnalysis (fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}
  {g c : H →L[ℝ] H} {m n : ℕ}

/-- **Turned operators with clocks.** -/
theorem IsTurn.turnedOperator_coprod (h : IsTurn R (.const ℝ g) (.const ℝ c))
    {b b' : ℝ →ᵇ H →L[ℝ] H} (hb : ∀ t, g ∘L b t = c + b' t ∘L g)
    {θ θ' : SquarePaths H →L[ℝ] Fin n → ℝ} (hθ : θ' ∘L g.compLpL 2 volume = θ)
    (N : (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)) :
    turnedOperator R g c ((clockOperator R b θ).coprod N) =
      (clockOperator R b' θ').coprod ((g.compLpL 2 volume).prodMap (.id ℝ _) ∘L N) := by
  refine ContinuousLinearMap.ext fun ⟨f, y⟩ => ?_
  obtain ⟨f, rfl⟩ := h.isInvertible_turnUnknowns.surjective f
  have h1 : g.compLpL 2 volume (greenOperator R b f) =
      greenOperator R b' (turnUnknowns R (.const ℝ g) (.const ℝ c) f) := by
    rw [← fibreMul_const]
    exact DFunLike.congr_fun (h.comp_greenOperator (b := b') (b' := b) hb) f
  have h2 : θ (R f) = θ' (R (turnUnknowns R (.const ℝ g) (.const ℝ c) f)) := by
    rw [h.apply_turnUnknowns, fibreMul_const, ← hθ]
    rfl
  change (g.compLpL 2 volume (greenOperator R b ((turnUnknowns R (.const ℝ g)
    (.const ℝ c)).inverse (turnUnknowns R (.const ℝ g) (.const ℝ c) f)) + (N y).1),
      θ (R ((turnUnknowns R (.const ℝ g) (.const ℝ c)).inverse
        (turnUnknowns R (.const ℝ g) (.const ℝ c) f))) + (N y).2) = _
  rw [h.isInvertible_turnUnknowns.inverse_apply_self, map_add, h1, h2]
  rfl

variable [CompleteSpace H]

/-- **Clocks exist** if the Green operator is injective. -/
theorem exists_isInvertible_coprod (hR : Function.Injective R) {b : ℝ →ᵇ H →L[ℝ] H}
    {S : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}
    (hS : corner S = greenOperator R b) (hi : S.IsInvertible) :
    ∃ (θ : SquarePaths H →L[ℝ] Fin n → ℝ) (N : (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)),
      ((clockOperator R b θ).coprod N).IsInvertible := by
  -- the equations which are given by vectors
  let Ψ (v : Fin n → SquarePaths H) : SquarePaths H →L[ℝ] Fin n → ℝ :=
    ∑ i, ContinuousLinearMap.toSpanSingleton ℝ (Pi.single i (1 : ℝ)) ∘L innerSL ℝ (v i)
  have hΨ : Continuous Ψ := continuous_finsetSum _ fun i _ =>
    continuous_const.clm_comp ((innerSL ℝ).continuous.comp (continuous_apply i))
  have h1 (v x) (i) : Ψ v x i = ⟪v i, x⟫ := by
    simp [Ψ, Pi.single_apply]
  let ℓ : SquarePaths H →L[ℝ] Fin n → ℝ := .snd ℝ _ _ ∘L S ∘L .inl ℝ _ _
  let Φ (v : Fin n → SquarePaths H) := S + .inr ℝ _ _ ∘L (Ψ v - ℓ) ∘L .fst ℝ _ (Fin m → ℝ)
  have hΦ : Continuous Φ := continuous_const.add
    (continuous_const.clm_comp ((hΨ.sub continuous_const).clm_comp continuous_const))
  let v₀ (i : Fin n) : SquarePaths H :=
    (InnerProductSpace.toDual ℝ _).symm (.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i ∘L ℓ)
  have h2 : Φ v₀ = S := by
    have h2 : Ψ v₀ = ℓ := by
      ext x i
      rw [h1]
      exact InnerProductSpace.toDual_symm_apply
    simp [Φ, h2]
  have h3 : DenseRange (ContinuousLinearMap.adjoint R) := by
    refine Submodule.dense_iff_topologicalClosure_eq_top.2
      (Submodule.topologicalClosure_eq_top_iff.2 ?_ :
        (ContinuousLinearMap.adjoint R).range.topologicalClosure = ⊤)
    rw [ContinuousLinearMap.orthogonal_range, ContinuousLinearMap.adjoint_adjoint]
    exact LinearMap.ker_eq_bot.2 hR
  obtain ⟨w, hw⟩ := (DenseRange.piMap fun _ : Fin n => h3).mem_nhds
    (hΦ.continuousAt.eventually (h2.symm ▸ hi).eventually_nhds)
  refine ⟨Ψ w, S ∘L .inr ℝ _ _, ?_⟩
  change (Φ (Pi.map (fun _ => ContinuousLinearMap.adjoint R) w)).IsInvertible at hw
  convert hw using 1
  refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
  have h4 : Ψ w (R x) = Ψ (Pi.map (fun _ => ContinuousLinearMap.adjoint R) w) x := by
    ext i
    rw [h1, h1]
    exact (ContinuousLinearMap.adjoint_inner_left R x (w i)).symm
  have h5 : S (x, y) = S (x, 0) + S (0, y) := by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h6 : greenOperator R b x = (S (x, 0)).1 := DFunLike.congr_fun hS.symm x
  change (greenOperator R b x, Ψ w (R x)) + S (0, y) =
    S (x, y) + (0, Ψ (Pi.map _ w) x - (S (x, 0)).2)
  rw [h4, h5, h6, add_right_comm]
  congr 1
  exact Prod.ext (add_zero _).symm (add_sub_cancel _ _).symm

variable {σ : ℝ} {hσ : σ * σ = 1} {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)} {s t s' t' : 𝓛}

/-- **One operator is enough** to know that a turn keeps coherent signs. -/
theorem IsGreenLine.turnsSigns (h : IsGreenLine hσ R β τ) (hg : IsTurn R (.const ℝ g) (.const ℝ c))
    (hs : g ∘L β s = c + β s' ∘L g) (ht : g ∘L β t = c + β t' ∘L g)
    {T : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}
    (hT : corner T ∈ greenHull σ R (β s) (β t)) (hi : T.IsInvertible)
    (h₀ : τ s' t' (turnedOperator R g c T) = τ s t T) :
    TurnsSigns R g c (greenHull σ R (β s) (β t)) (τ s t) (τ s' t') := by
  obtain ⟨b, hb⟩ := hg.isInvertible_compLpL
  obtain ⟨u, hu⟩ := hg.isInvertible_turnUnknowns
  have h1 {p q : ℕ} (T : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)) :
      carried u b T = turnedOperator R g c T := by
    rw [turnedOperator, ← hb, ← hu, ContinuousLinearMap.inverse_equiv, carried]
  intro p q S hS iS
  rw [← h1]
  refine (h.isSignedLine.orients s t).carried_eq (h.isSignedLine.orients s' t')
    (h.isSignedLine.isOperatorClass s t) (fun K hK => hg.comp_mem_greenHull hs ht hK ?_) hT hi
      (by rw [h1, h₀]) hS iS
  rw [← hb, ← hu]
  exact ContinuousLinearMap.ext fun x => congrArg (fun x => b (K x)) (u.symm_apply_apply x).symm

/-- Signs are locally constant. -/
private theorem Orients.eventually_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F} (hσ : Orients 𝒟 σ) (h𝒟 : IsOperatorClass 𝒟)
    {S : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)} (hS : corner S ∈ 𝒟) (hi : S.IsInvertible) :
    ∀ᶠ S' in 𝓝 S, S'.IsInvertible ∧ (corner S' ∈ 𝒟 → σ S' = σ S) := by
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 hi.eventually_nhds
  filter_upwards [Metric.ball_mem_nhds S hr] with S' hS'
  refine ⟨h1 S' hS', fun h2 => ?_⟩
  have h3 := sign_eq_of_segment (A := S) (A' := S) (B := S) (B' := S') (fun T hT => ?_)
    (fun T hT => h1 T ((convex_ball S r).segment_subset (Metric.mem_ball_self hr) hS' hT))
    (h𝒟.sub_mem hS hS) (h𝒟.sub_mem hS h2)
  · rw [hσ.eq_mul_sign hS h2 hi (h1 S' hS'), ← h3, sign_self, mul_one]
  · rw [segment_same, mem_singleton_iff] at hT
    rwa [hT]

omit [CompleteSpace H] in
private theorem inverse_compLpL_apply (hg : g.IsInvertible) (f : SquarePaths H) :
    g.inverse.compLpL 2 volume (g.compLpL 2 volume f) = f := by
  refine Lp.ext ?_
  filter_upwards [g.inverse.coeFn_compLpL (p := 2) (g.compLpL 2 volume f),
    g.coeFn_compLpL (p := 2) f] with t h1 h2
  rw [h1, h2, hg.inverse_apply_self]

omit [CompleteSpace H] in
private theorem corner_coprod (R : PathOperator H) (b : ℝ →ᵇ H →L[ℝ] H)
    (θ : SquarePaths H →L[ℝ] Fin n → ℝ) (N : (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)) :
    corner ((clockOperator R b θ).coprod N) = greenOperator R b :=
  ContinuousLinearMap.ext fun x =>
    (congrArg (greenOperator R b x + ·.1) (map_zero N)).trans (add_zero _)

/-- **Turns near a given one.** -/
private theorem IsGreenLine.eventually_near (h : IsGreenLine hσ R β τ)
    (hg : IsTurn R (.const ℝ g) (.const ℝ c))
    (hs : g ∘L β s = c + β s' ∘L g) (ht : g ∘L β t = c + β t' ∘L g)
    (hk : TurnsSigns R g c (greenHull σ R (β s) (β t)) (τ s t) (τ s' t'))
    {b b' : ℝ →ᵇ H →L[ℝ] H} (hb : ∀ t, g ∘L b t = c + b' t ∘L g)
    {θ : SquarePaths H →L[ℝ] Fin n → ℝ} {N : (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}
    (hbm : greenOperator R b ∈ greenHull σ R (β s) (β t))
    (hi : ((clockOperator R b θ).coprod N).IsInvertible) :
    ∀ᶠ A in atTop, ∀ᶠ g₁ in 𝓝 g, g₁.IsInvertible ∧
      let θ₁ := θ ∘L g₁.inverse.compLpL 2 volume
      let N₁ := (g₁.compLpL 2 volume).prodMap (.id ℝ (Fin n → ℝ)) ∘L N
      let S₁ := (clockOperator R b' θ₁).coprod N₁
      ‖θ₁‖ ≤ A ∧ ‖N₁‖ ≤ A ∧ S₁.IsInvertible ∧ (∀ x, ‖x‖ ≤ A * ‖S₁ x‖) ∧
        τ s' t' S₁ = τ s t ((clockOperator R b θ).coprod N) := by
  let Θ (g₁ : H →L[ℝ] H) := θ ∘L g₁.inverse.compLpL 2 (volume : Measure ℝ)
  let M (g₁ : H →L[ℝ] H) := (g₁.compLpL 2 (volume : Measure ℝ)).prodMap (.id ℝ (Fin n → ℝ)) ∘L N
  let f (g₁ : H →L[ℝ] H) := (clockOperator R b' (Θ g₁)).coprod (M g₁)
  have hgi := hg.isInvertible
  have hΘ : ContinuousAt Θ g := continuousAt_const.clm_comp (continuous_compLpL.continuousAt.comp
    (hgi.contDiffAt_map_inverse (n := 0)).continuousAt)
  have hM : Continuous M :=
    (continuous_compLpL.prod_mapL ℝ continuous_const).clm_comp continuous_const
  have hf : ContinuousAt f g := by
    have h1 : f = fun g₁ => .inl ℝ _ _ ∘L greenOperator R b' ∘L .fst ℝ _ _ +
        .inr ℝ _ _ ∘L Θ g₁ ∘L R ∘L .fst ℝ _ _ + M g₁ ∘L .snd ℝ _ _ := by
      refine funext fun g₁ => ContinuousLinearMap.ext fun x => ?_
      refine congrArg (· + M g₁ x.2) (Prod.ext ?_ ?_)
      exacts [(add_zero _).symm, (zero_add _).symm]
    rw [h1]
    exact (continuousAt_const.add (continuousAt_const.clm_comp
      (hΘ.clm_comp continuousAt_const))).add (hM.continuousAt.clm_comp continuousAt_const)
  have h1 : turnedOperator R g c ((clockOperator R b θ).coprod N) = f g :=
    hg.turnedOperator_coprod hb (θ' := Θ g)
      (ContinuousLinearMap.ext fun x => congrArg θ (inverse_compLpL_apply hgi x)) N
  have h2 (g₁ : H →L[ℝ] H) : corner (f g₁) = greenOperator R b' := corner_coprod _ _ _ _
  have h3 : corner ((clockOperator R b θ).coprod N) ∈ greenHull σ R (β s) (β t) := by
    rwa [corner_coprod]
  have h4 := hg.corner_turnedOperator_mem hs ht h3
  have h5 := hg.isInvertible_turnedOperator (c := c) hi
  have h6 := hk h3 hi
  rw [h1] at h4 h5 h6
  have h7 := hf.eventually ((h.isSignedLine.orients s' t').eventually_eq
    (h.isSignedLine.isOperatorClass s' t') h4 h5)
  have h8 : ContinuousAt (fun g₁ => ‖(f g₁).inverse‖) g :=
    continuous_norm.continuousAt.comp
      (ContinuousAt.comp (h5.contDiffAt_map_inverse (n := 0)).continuousAt hf)
  filter_upwards [eventually_ge_atTop (‖Θ g‖ + 1), eventually_ge_atTop (‖M g‖ + 1),
    eventually_ge_atTop (‖(f g).inverse‖ + 1)] with A hA₁ hA₂ hA₃
  filter_upwards [hgi.eventually_nhds, hΘ.norm.eventually_lt continuousAt_const (lt_add_one _),
    hM.norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _), h7,
    h8.eventually_lt continuousAt_const (lt_add_one _)] with g₁ k1 k2 k3 k4 k5
  refine ⟨k1, k2.le.trans hA₁, k3.le.trans hA₂, k4.1, fun x => ?_,
      (k4.2 (by rw [h2, ← h2 g]; exact h4)).trans h6⟩
  have k6 := (f g₁).inverse.le_of_opNorm_le k5.le (f g₁ x)
  rw [k4.1.inverse_apply_self] at k6
  exact k6.trans (mul_le_mul_of_nonneg_right hA₃ (norm_nonneg _))

/-- **Clocks for passages** between finitely many limits, with one bound. -/
theorem IsGreenLine.exists_forall_clocks [Finite 𝓛] (h : IsGreenLine hσ R β τ)
    (hR : Function.Injective R) {κ : ℝ} (hκ : 0 < κ) : ∃ A : ℝ, ∀ s t, ∃ (m n : ℕ)
      (θ : SquarePaths H →L[ℝ] Fin n → ℝ) (N : (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)),
      ‖θ‖ ≤ A ∧ ‖N‖ ≤ A ∧
        let S := (clockOperator R (passage (σ * κ) (β s) (β t)) θ).coprod N
        S.IsInvertible ∧ ∀ x, ‖x‖ ≤ A * ‖S x‖ := by
  have h1 (s t : 𝓛) : ∃ (m n : ℕ) (θ : SquarePaths H →L[ℝ] Fin n → ℝ)
      (N : (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)),
      ((clockOperator R (passage (σ * κ) (β s) (β t)) θ).coprod N).IsInvertible := by
    obtain ⟨m, n, S, hS, hi⟩ := (h.isSignedLine.isOperatorClass s t).exists_corner_eq
      (greenOperator_passage_mem hσ hκ R (β s) (β t))
    exact ⟨m, n, exists_isInvertible_coprod hR hS hi⟩
  choose m n θ N hN using h1
  choose e he using hN
  obtain ⟨A, hA⟩ := Finite.exists_le fun s : 𝓛 × 𝓛 => max (max ‖θ s.1 s.2‖ ‖N s.1 s.2‖)
    ‖(e s.1 s.2).symm.toContinuousLinearMap‖
  refine ⟨A, fun s t => ⟨m s t, n s t, θ s t, N s t, ?_⟩⟩
  obtain ⟨h2, h3⟩ := max_le_iff.1 (hA (s, t))
  refine ⟨(le_max_left _ _).trans h2, (le_max_right _ _).trans h2, ⟨e s t, he s t⟩, fun x => ?_⟩
  have h4 := (e s t).symm.toContinuousLinearMap.le_of_opNorm_le h3 (e s t x)
  rw [← he]
  simpa using h4

/-- **Turns keep signs** which are given by operators with clocks. The operators for the values in
`H'` are compared with those for the values in `H` by the maps `J` and `P`, their limits by the map
`f`, and the turns of `H'` are near finitely many given turns of `H`. -/
theorem IsGreenLine.eventually_turnsSigns [Finite 𝓛] {𝓙 : Type*} [Finite 𝓙]
    (h : IsGreenLine hσ R β τ) (hR : Function.Injective R) {g c : 𝓙 → H →L[ℝ] H}
    (hg : ∀ j, IsTurn R (.const ℝ (g j)) (.const ℝ (c j))) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ A in atTop, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {H' : Type*} [NormedAddCommGroup H']
      [InnerProductSpace ℝ H'] [CompleteSpace H'] {R' : PathOperator H'} {𝓜 : Type*} {f : 𝓜 → 𝓛}
      {β' : 𝓜 → H' →L[ℝ] H'} {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
      {κ' : ℝ} {J : SquarePaths H →L[ℝ] SquarePaths H'} {P : SquarePaths H' →L[ℝ] SquarePaths H},
      0 < κ' → IsGreenLine hσ R' β' τ' →
      (∀ {s t : 𝓜} {m n : ℕ} {θ : SquarePaths H →L[ℝ] Fin n → ℝ}
        {N : (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}, ‖θ‖ ≤ A → ‖N‖ ≤ A →
        let S := (clockOperator R (passage (σ * κ) (β (f s)) (β (f t))) θ).coprod N
        let S' := (clockOperator R' (passage (σ * κ') (β' s) (β' t)) (θ ∘L P)).coprod
          (J.prodMap (.id ℝ _) ∘L N)
        S.IsInvertible → (∀ x, ‖x‖ ≤ A * ‖S x‖) →
          S'.IsInvertible ∧ τ' s t S' = τ (f s) (f t) S) →
      ∀ {j : 𝓙} {s t s' t' : 𝓜} {g₁ : H →L[ℝ] H} {g' c' : H' →L[ℝ] H'},
        IsTurn R' (.const ℝ g') (.const ℝ c') →
        (∀ f, g'.compLpL 2 volume (J f) = J (g₁.compLpL 2 volume f)) →
        (∀ f, P (g'.compLpL 2 volume f) = g₁.compLpL 2 volume (P f)) → ‖g₁ - g j‖ ≤ ε →
        g j ∘L β (f s) = c j + β (f s') ∘L g j → g j ∘L β (f t) = c j + β (f t') ∘L g j →
        g' ∘L β' s = c' + β' s' ∘L g' → g' ∘L β' t = c' + β' t' ∘L g' →
        TurnsSigns R (g j) (c j) (greenHull σ R (β (f s)) (β (f t))) (τ (f s) (f t))
          (τ (f s') (f t')) →
        TurnsSigns R' g' c' (greenHull σ R' (β' s) (β' t)) (τ' s t) (τ' s' t') := by
  obtain ⟨A₀, h1⟩ := h.exists_forall_clocks hR hκ
  choose m n θ N hθ hN hi hA₀ using h1
  have h3 (j : 𝓙) (s t s' t' : 𝓛) : ∀ᶠ A in atTop, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      g j ∘L β s = c j + β s' ∘L g j → g j ∘L β t = c j + β t' ∘L g j →
        TurnsSigns R (g j) (c j) (greenHull σ R (β s) (β t)) (τ s t) (τ s' t') →
        ∀ g₁, ‖g₁ - g j‖ ≤ ε → g₁.IsInvertible ∧
          let θ₁ := θ s t ∘L g₁.inverse.compLpL 2 volume
          let N₁ := (g₁.compLpL 2 volume).prodMap (.id ℝ (Fin (n s t) → ℝ)) ∘L N s t
          let S₁ := (clockOperator R (passage (σ * κ) (β s') (β t')) θ₁).coprod N₁
          ‖θ₁‖ ≤ A ∧ ‖N₁‖ ≤ A ∧ S₁.IsInvertible ∧ (∀ x, ‖x‖ ≤ A * ‖S₁ x‖) ∧ τ s' t' S₁ =
            τ s t ((clockOperator R (passage (σ * κ) (β s) (β t)) (θ s t)).coprod (N s t)) := by
    by_cases hs : g j ∘L β s = c j + β s' ∘L g j
    swap
    · exact .of_forall fun A => .of_forall fun ε h => absurd h hs
    by_cases ht : g j ∘L β t = c j + β t' ∘L g j
    swap
    · exact .of_forall fun A => .of_forall fun ε _ h => absurd h ht
    by_cases hk : TurnsSigns R (g j) (c j) (greenHull σ R (β s) (β t)) (τ s t) (τ s' t')
    swap
    · exact .of_forall fun A => .of_forall fun ε _ _ h => absurd h hk
    filter_upwards [h.eventually_near (hg j) hs ht hk (comp_passage hs ht)
      (greenOperator_passage_mem hσ hκ R _ _) (hi s t)] with A hA
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 hA
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε _ _ _ g₁ hg₁
    exact h1 (by rw [dist_eq_norm]; exact hg₁.trans_lt hε.2)
  filter_upwards [eventually_ge_atTop A₀, eventually_all.2 fun j => eventually_all.2 fun s =>
    eventually_all.2 fun t => eventually_all.2 fun s' => eventually_all.2 (h3 j s t s')]
    with A hA hA'
  filter_upwards [eventually_all.2 fun j => eventually_all.2 fun s => eventually_all.2 fun t =>
    eventually_all.2 fun s' => eventually_all.2 (hA' j s t s')] with ε hε
  intro H' _ _ _ R' 𝓜 f β' τ' κ' J P hκ' hτ' hkeep j s t s' t' g₁ g' c' hgc hJ hP hg₁ h4 h5 h6 h7 h8
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hε j _ _ _ _ h4 h5 h8 g₁ hg₁
  obtain ⟨k9, k10⟩ := hkeep k2 k3 k4 k5
  obtain ⟨k7, k8⟩ := hkeep ((hθ _ _).trans hA) ((hN _ _).trans hA) (hi (f s) (f t)) fun x =>
    (hA₀ _ _ x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  refine hτ'.turnsSigns hgc h6 h7 ?_ k7 ?_
  · rw [corner_coprod]
    exact greenOperator_passage_mem hσ hκ' R' _ _
  · rw [hgc.turnedOperator_coprod (comp_passage h6 h7)
      (θ' := (θ _ _ ∘L g₁.inverse.compLpL 2 volume) ∘L P) ?_, k8, ← k6, ← k10]
    · congr 2
      exact ContinuousLinearMap.ext fun x => Prod.ext (hJ _) rfl
    · refine ContinuousLinearMap.ext fun x => congrArg (θ _ _) ?_
      exact (congrArg (g₁.inverse.compLpL 2 volume) (hP x)).trans (inverse_compLpL_apply k1 _)

end FurtherProofs.InstantonKnot
