/-
Coherent signs of coupled operators over a line whose terms move first.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledRatios
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LiftedBorders

/-!
# Coupled operators whose terms move

An operator over a line and the adjoint of another one are coupled.  Before the coupling is switched
on, the terms of the second operator move along a path, and so do its limits.  The sign at the
beginning is the ratio which belongs to the ends of these paths and to a partner.

## Main definitions

* `FurtherProofs.InstantonKnot.MovedEnd`: the static limits, and a path which leads to them.
* `FurtherProofs.InstantonKnot.clockPath`: an operator with further equations.
* `FurtherProofs.InstantonKnot.IsMovedLine`: operators over a line whose terms move.

## Main results

* `FurtherProofs.InstantonKnot.IsLinearEnd.arePartnerPaths_moved`: such limits are partners.
* `FurtherProofs.InstantonKnot.IsCoupledLine.eq_of_moved_equation`: **the sign if both operators
  have a further equation.**
* `FurtherProofs.InstantonKnot.IsCoupledLine.eq_of_moved`: the sign if both operators are
  invertible.
* `FurtherProofs.InstantonKnot.IsCoupledLine.eq_of_moved_columns`: the sign if the second operator
  has two further equations.
-/

open ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

universe u

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {H' : Type*}
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H']

variable (H₁ H₂) in
/-- Static limits of two coupled operators, and a path which leads to the term of the second one. -/
structure MovedEnd extends CoupledEnd H₁ H₂ where
  /-- The term at the beginning. -/
  start : H₂ →L[ℝ] H₂
  /-- The path of terms. -/
  terms : Path start β₂

namespace MovedEnd

variable (s : MovedEnd H₁ H₂)

omit [CompleteSpace H₁] in
private theorem continuous_termSum_adjoint (β : H₁ →L[ℝ] H₁) :
    Continuous fun β₂ : H₂ →L[ℝ] H₂ => termSum β (adjoint β₂) :=
  continuous_termSum continuous_const (adjoint (𝕜 := ℝ) (E := H₂) (F := H₂)).continuous

/-- The limits before the coupling is switched on. -/
def uncoupled : Path (termSum s.β₁ (adjoint s.start)) (termSum s.β₁ (adjoint s.β₂)) :=
  s.terms.map (continuous_termSum_adjoint s.β₁)

/-- The limits while the coupling is switched on. -/
def coupled (κ : ℝ) : Path (termSum s.β₁ (adjoint s.β₂))
    (termSum s.β₁ (adjoint s.β₂) + κ • coupling s.n s.n') where
  toFun := s.toCoupledEnd.path κ
  continuous_toFun := continuous_const.add
    ((continuous_subtype_val.mul continuous_const).smul continuous_const)
  source' := CoupledEnd.path_zero
  target' := CoupledEnd.path_one

/-- The limits of coupled operators: the term of the second one moves, and then the coupling is
switched on. -/
def path (κ : ℝ) : Path (termSum s.β₁ (adjoint s.start))
    (termSum s.β₁ (adjoint s.β₂) + κ • coupling s.n s.n') :=
  s.uncoupled.trans (s.coupled κ)

end MovedEnd

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private theorem continuous_greenTogether {p₁ q₁ p₂ q₂ : ℕ}
    (S₁ : SquarePaths H₁ × (Fin p₁ → ℝ) →L[ℝ] SquarePaths H₁ × (Fin q₁ → ℝ)) :
    Continuous fun S₂ : SquarePaths H₂ × (Fin p₂ → ℝ) →L[ℝ] SquarePaths H₂ × (Fin q₂ → ℝ) =>
      greenTogether S₁ S₂ := by
  unfold greenTogether carried together beside
  exact continuous_const.clm_comp ((continuous_const.clm_comp ((continuous_const.clm_comp
    ((continuous_const.prod_mapL ℝ continuous_id).clm_comp continuous_const)).clm_comp
      continuous_const)).clm_comp continuous_const)

private theorem continuous_withColumns {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {K : X → E →L[ℝ] F}
    {c : X → Fin m → F} (hK : Continuous K) (hc : Continuous c) :
    Continuous fun x => withColumns (K x) (c x) := by
  have h1 (x : X) : withColumns (K x) (c x) = .inl ℝ F (Fin 0 → ℝ) ∘L
      (K x ∘L .fst ℝ E (Fin m → ℝ) + ∑ i, smulRightL ℝ (E × (Fin m → ℝ)) F
        (.proj i ∘L .snd ℝ E (Fin m → ℝ)) (c x i)) := by
    refine ContinuousLinearMap.ext fun x => Prod.ext ?_ (Subsingleton.elim _ _)
    simp [Prod.fst_sum]
  simp only [h1]
  fun_prop

private theorem continuous_adjoint_greenOperator (R : PathOperator H₂) :
    Continuous fun b : ℝ →ᵇ H₂ →L[ℝ] H₂ => greenOperator (adjoint R) (adjointTerm b) := by
  have h1 (b : ℝ →ᵇ H₂ →L[ℝ] H₂) : greenOperator (adjoint R) (adjointTerm b) =
      .id ℝ _ + adjoint (FloerAnalysis.fibreMul volume 2 b) ∘L adjoint R := by
    rw [adjoint_fibreMul]
    rfl
  simp only [h1]
  exact continuous_const.add (((adjoint (𝕜 := ℝ)).continuous.comp
    (FloerAnalysis.fibreMul volume 2).continuous).clm_comp continuous_const)

variable {R₁ : PathOperator H₁} {R₂ : PathOperator H₂} {R' : PathOperator H'} {σ κ : ℝ}
  {J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')}
  {s t : MovedEnd H₁ H₂}

/-- **Ends whose limits move first** are partners of the static operator. -/
theorem IsLinearEnd.arePartnerPaths_moved {q : unitInterval → H' →L[ℝ] H'}
    (h : IsLinearEnd R₁ R₂ R' J C κ s.toCoupledEnd (q 1)) (hκ : 0 < κ)
    (h₁ : (greenOperator R₁ (.const ℝ s.β₁)).IsInvertible)
    (h₂ : ∀ z, (greenOperator R₂ (.const ℝ (s.terms z))).IsInvertible) (hq : Continuous q)
    (hqi : ∀ z, (greenOperator R' (.const ℝ (q z))).IsInvertible) :
    ArePartnerPaths (greenSum R₁ (adjoint R₂)) R' J C (s.path κ) q := by
  have h3 := h.arePartnerPaths hκ h₁ (by simpa using h₂ 1) hq hqi
  refine ⟨(s.path κ).continuous, hq, fun z => ?_, hqi, ?_⟩
  · obtain ⟨w, hw⟩ | ⟨w, hw⟩ := (Path.trans_range s.uncoupled (s.coupled κ)).subset ⟨z, rfl⟩
    · have h4 := isInvertible_greenOperator_adjoint (h₂ w)
      rw [adjointTerm_const] at h4
      exact hw ▸ isInvertible_greenOperator_termSum h₁ h4
    · exact hw ▸ h3.isInvertible_fst w
  · have h4 := h3.isLinearBeside
    rw [CoupledEnd.path_one] at h4
    rwa [Path.target]

section Clocks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ} (R : PathOperator H)
  (w : Fin n → SquarePaths H) (b : ℝ →ᵇ H →L[ℝ] H)

/-- The operator `1 + b R` with the further equations `⟪w i, R f⟫ = 0`. -/
def clockPath : SquarePaths H × (Fin 0 → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ) :=
  borderedBy (greenOperator R b) ![] (fun i => innerSL ℝ (w i) ∘L R) 0

theorem clockPath_apply (x : SquarePaths H × (Fin 0 → ℝ)) :
    clockPath R w b x = (greenOperator R b x.1, fun i => ⟪w i, R x.1⟫) := by
  simp [clockPath, borderedBy_apply]

/-- Further equations are further unknowns of the adjoint operator. -/
theorem areAdjoint_clockPath [CompleteSpace H] : AreAdjoint R b (clockPath R w b)
    (withColumns (greenOperator (adjoint R) (adjointTerm b)) w) :=
  ⟨fun i => i.elim0, w, fun x => (clockPath_apply R w b x).trans (by simp),
    fun x => Prod.ext (by simp) (Subsingleton.elim _ _)⟩

end Clocks

/-- The terms `b z` of the second operator have the limits `s.terms z` and `t.terms z`, and with the
further equations `w z` the operator is invertible all the time. -/
structure IsMovedLine (σ : ℝ) (R₂ : PathOperator H₂) (s t : MovedEnd H₁ H₂)
    (b : unitInterval → ℝ →ᵇ H₂ →L[ℝ] H₂) {n : ℕ} (w : unitInterval → Fin n → SquarePaths H₂) :
    Prop where
  continuous : Continuous b
  continuous_row : Continuous w
  tendsto_atBot (z : unitInterval) : Tendsto (fun x => b z (σ * x)) atBot (𝓝 (s.terms z))
  tendsto_atTop (z : unitInterval) : Tendsto (fun x => b z (σ * x)) atTop (𝓝 (t.terms z))
  isInvertible (z : unitInterval) : (clockPath R₂ (w z) (b z)).IsInvertible

/-- **Signs do not change along the first part** of the path of limits. -/
theorem IsRatioBeside.exists_eq_of_continuous {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {R : PathOperator H}
    {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} {β₀ β₀' β₀'' β₁ β₁' β₁'' : H →L[ℝ] H}
    {γ₀ : Path β₀ β₀'} {δ₀ : Path β₀' β₀''} {γ₁ : Path β₁ β₁'} {δ₁ : Path β₁' β₁''}
    {β' : H' →L[ℝ] H'} {τ : BorderFunction (SquarePaths H) (SquarePaths H)} {c : ℤ}
    (h : IsRatioBeside σ R R' J C (γ₀.trans δ₀) (γ₁.trans δ₁) β' τ c) {p q : ℕ}
    {T : unitInterval → SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
    (hT : Continuous T) (hc : ∀ z, corner (T z) ∈ greenHull σ R (γ₀ z) (γ₁ z))
    (hi : ∀ z, (T z).IsInvertible) :
    ∃ τ₁, IsRatioBeside σ R R' J C δ₀ δ₁ β' τ₁ c ∧ τ₁ (T 1) = τ (T 0) := by
  obtain ⟨D, ς, hς, h2, h3⟩ := h.exists_trans
  have h4 := hc 0
  rw [Path.source, Path.source] at h4
  exact ⟨ς 1, h3, (hς.eq_of_continuous hT hc hi 1 0).trans
    ((h2 _ h4 (hi 0)).trans (one_mul _))⟩

private theorem greenOperator_adjoint_mem {b : ℝ →ᵇ H₂ →L[ℝ] H₂} {β₂ β₂' : H₂ →L[ℝ] H₂}
    (h₀ : Tendsto (fun x => b (σ * x)) atBot (𝓝 β₂))
    (h₁ : Tendsto (fun x => b (σ * x)) atTop (𝓝 β₂')) :
    greenOperator (adjoint R₂) (adjointTerm b) ∈
      greenHull σ (adjoint R₂) (adjoint β₂) (adjoint β₂') := by
  have h1 := (adjoint (𝕜 := ℝ) (E := H₂) (F := H₂)).continuous
  exact subset_hull _ ⟨adjointTerm b, (h1.tendsto _).comp h₀, (h1.tendsto _).comp h₁, rfl⟩

variable {β' : H' →L[ℝ] H'} {c : ℤ}
  {τ : BorderFunction (SquarePaths (WithLp 2 (H₁ × H₂))) (SquarePaths (WithLp 2 (H₁ × H₂)))}
  {b : unitInterval → ℝ →ᵇ H₂ →L[ℝ] H₂} {k n : ℕ} {w : unitInterval → Fin n → SquarePaths H₂}
  {S₁ : SquarePaths H₁ × (Fin 0 → ℝ) →L[ℝ] SquarePaths H₁ × (Fin k → ℝ)}

/-- The signs do not change while the terms of the second operator move. -/
theorem IsMovedLine.exists_isRatioBeside (h : IsMovedLine σ R₂ s t b w)
    (hc : IsRatioBeside σ (greenSum R₁ (adjoint R₂)) R' J C (s.path κ) (t.path κ) β' τ c)
    (m₁ : corner S₁ ∈ greenHull σ R₁ s.β₁ t.β₁) (i₁ : S₁.IsInvertible) : ∃ τ₁,
      IsRatioBeside σ (greenSum R₁ (adjoint R₂)) R' J C (s.toCoupledEnd.path κ)
        (t.toCoupledEnd.path κ) β' τ₁ c ∧
      τ₁ (greenTogether S₁ (withColumns (greenOperator (adjoint R₂) (adjointTerm (b 1))) (w 1))) =
        τ (greenTogether S₁ (withColumns (greenOperator (adjoint R₂) (adjointTerm (b 0))) (w 0))) :=
  IsRatioBeside.exists_eq_of_continuous hc
    ((continuous_greenTogether S₁).comp (continuous_withColumns
      ((continuous_adjoint_greenOperator R₂).comp h.continuous) h.continuous_row))
    (fun z => corner_greenTogether_mem m₁
      ((corner_withColumns (greenOperator (adjoint R₂) (adjointTerm (b z))) (w z)).symm ▸
        greenOperator_adjoint_mem (h.tendsto_atBot z) (h.tendsto_atTop z)))
    fun z => isInvertible_carried (isInvertible_together i₁
      ((areAdjoint_clockPath R₂ (w z) (b z)).isInvertible (h.isInvertible z)))

/-- Invertible operators without further unknowns and equations. -/
private theorem isInvertible_of_elim {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin 0 → ℝ)}
    (h : S.IsInvertible) : (corner S).IsInvertible := by
  have h1 : corner S = (ContinuousLinearEquiv.prodUnique ℝ F (Fin 0 → ℝ)).toContinuousLinearMap ∘L
      S ∘L (ContinuousLinearEquiv.prodUnique ℝ E (Fin 0 → ℝ)).symm.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x => congrArg (fun a => (S (x, a)).1) (Subsingleton.elim _ _)
  exact h1 ▸ .comp ⟨_, rfl⟩ (h.comp ⟨_, rfl⟩)

/-- Further equations which have the same sign belong to adjoint operators with the same sign. -/
private theorem sign_eq_one_of_rows {β₀ β₁ : H₂ →L[ℝ] H₂} {b : ℝ →ᵇ H₂ →L[ℝ] H₂} (hR : IsGreen R₂)
    (hσ : σ * σ = 1) (i₀ : (greenOperator R₂ (.const ℝ β₀)).IsInvertible)
    (i₁ : (greenOperator R₂ (.const ℝ β₁)).IsInvertible)
    (h₀ : Tendsto (fun x => b (σ * x)) atBot (𝓝 β₀))
    (h₁ : Tendsto (fun x => b (σ * x)) atTop (𝓝 β₁))
    {S S' : SquarePaths H₂ × (Fin 0 → ℝ) →L[ℝ] SquarePaths H₂ × (Fin n → ℝ)}
    {T T' : SquarePaths H₂ × (Fin n → ℝ) →L[ℝ] SquarePaths H₂ × (Fin 0 → ℝ)}
    (hS : AreAdjoint R₂ b S T) (hS' : AreAdjoint R₂ b S' T') (i : S.IsInvertible)
    (i' : S'.IsInvertible)
    (h : ∀ {𝒟 : Set (PathOperator H₂)} {τ : BorderFunction (SquarePaths H₂) (SquarePaths H₂)},
      Orients 𝒟 τ → greenOperator R₂ b ∈ 𝒟 → τ S' = τ S) : sign T T' = 1 := by
  have hi (s : Bool) : (greenOperator R₂ (.const ℝ (cond s β₁ β₀))).IsInvertible := by
    cases s <;> assumption
  obtain ⟨τ, hτ⟩ := hR.exists_isGreenLine_of_isInvertible hσ hi
  have h2 : IsSignedLine atTop (fun a : Ioi (0 : ℝ) => timePieces hσ a)
      (fun s t => greenOperators σ R₂ (cond s β₁ β₀) (cond t β₁ β₀)) τ := by
    refine ⟨fun r s t => .of_forall fun a => hR.isGlueing hσ a (hi r) (hi s) (hi t),
      fun s t => ⟨fun m m' => (hτ.isSignedLine.orients s t).mul_eq_sign (subset_hull _ m)
        (subset_hull _ m')⟩, fun r s t => (hτ.isSignedLine.multiplies r s t).mono fun a h3 => ?_⟩
    intro p₁ q₁ p₂ q₂ S₁ S₂ m₁ m₂ i₁ i₂
    obtain ⟨ε, hε, h4⟩ := h3 S₁ S₂ (subset_hull _ m₁) (subset_hull _ m₂) i₁ i₂
    exact ⟨ε, hε, h4.mono fun i h5 T hT => h5 T (subset_hull _ hT)⟩
  obtain ⟨d, hd⟩ := h2.exists_hasParity
  obtain ⟨υ, hυ, -, h3⟩ := h2.exists_isGreenLine_adjoint hR hi hd
  obtain ⟨m₂, i₂, h4⟩ := h3 (s := false) (t := true) h₀ h₁ hS i
  obtain ⟨m₂', i₂', h5⟩ := h3 (s := false) (t := true) h₀ h₁ hS' i'
  have h6 : τ false true S' = τ false true S :=
    h (hτ.isSignedLine.orients false true) (subset_hull _ ⟨b, h₀, h₁, rfl⟩)
  have h7 := (hυ.isSignedLine.orients false true).eq_mul_sign m₂ m₂' i₂ i₂'
  have h8 := (hυ.isSignedLine.orients false true).mul_self m₂ i₂
  have h9 := neg_one_pow_mul_self ((d false).val * n)
  generalize (-1 : ℤ) ^ ((d false).val * n) = e at *
  rw [h5, h4, h7] at h6
  linear_combination e * υ false true T * h6 - (e * e * (sign T T' - 1)) * h8 - (sign T T' - 1) * h9

/-- Relative signs of operators beside the same operator. -/
private theorem sign_carried_together {E₁ F₁ E₂ F₂ G K : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [CompleteSpace F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K] (a : (E₁ × E₂) ≃L[ℝ] G)
    (b : (F₁ × F₂) ≃L[ℝ] K) {p₁ q₁ p q p' q' : ℕ} {S : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
    {T : E₂ × (Fin p → ℝ) →L[ℝ] F₂ × (Fin q → ℝ)} {T' : E₂ × (Fin p' → ℝ) →L[ℝ] F₂ × (Fin q' → ℝ)}
    (hc : corner T' = corner T) (i₁ : S.IsInvertible) (i : T.IsInvertible) (i' : T'.IsInvertible) :
    sign (carried a b (together S T)) (carried a b (together S T')) = sign T T' := by
  have h1 := sign_together i₁ i₁ i i' ((sub_self (corner S)).symm ▸ zero_mem _)
    ((sub_eq_zero.2 hc).symm ▸ zero_mem _)
  rw [← two_mul, mul_assoc 2, pow_mul, neg_one_sq, one_pow, one_mul, sign_self, one_mul] at h1
  have h2 : corner (E := E₁ × E₂) (F := F₁ × F₂) (together S T') -
      corner (E := E₁ × E₂) (F := F₁ × F₂) (together S T) = 0 := by
    rw [corner_together, corner_together, hc, sub_self]
  exact (sign_comp_prodMap (E := E₁ × E₂) (F := F₁ × F₂) (isInvertible_together i₁ i)
    (isInvertible_together i₁ i') (h2.symm ▸ zero_mem _) ⟨a.symm, rfl⟩ ⟨b, rfl⟩).trans h1

/-- The signs of operators which become complex linear orient them. -/
private theorem IsRatioBeside.orients {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {R : PathOperator H} {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
    {p₀ p₁ : unitInterval → H →L[ℝ] H} {τ : BorderFunction (SquarePaths H) (SquarePaths H)}
    (h : IsRatioBeside σ R R' J C p₀ p₁ β' τ c) : Orients (greenHull σ R (p₀ 0) (p₁ 0)) τ := by
  obtain ⟨D, ς, hς, h1, -⟩ := h
  refine ⟨fun hS hS' i i' => ?_⟩
  rw [← (hς.orients 0).mul_eq_sign hS hS' i i', h1 _ hS i, h1 _ hS' i', one_mul, one_mul]

/-- The signs of operators beside the same operator. -/
private theorem IsRatioBeside.greenTogether_eq {s t : CoupledEnd H₁ H₂}
    (h : IsRatioBeside σ (greenSum R₁ (adjoint R₂)) R' J C (s.path κ) (t.path κ) β' τ c)
    {T T' : SquarePaths H₂ × (Fin n → ℝ) →L[ℝ] SquarePaths H₂ × (Fin 0 → ℝ)}
    (m₁ : corner S₁ ∈ greenHull σ R₁ s.β₁ t.β₁)
    (m : corner T ∈ greenHull σ (adjoint R₂) (adjoint s.β₂) (adjoint t.β₂))
    (hT : corner T' = corner T) (i₁ : S₁.IsInvertible) (i : T.IsInvertible) (i' : T'.IsInvertible)
    (hs : sign T T' = 1) : τ (greenTogether S₁ T') = τ (greenTogether S₁ T) := by
  have h1 := h.orients
  rw [CoupledEnd.path_zero, CoupledEnd.path_zero] at h1
  have h2 := sign_carried_together (lpProd H₁ H₂ volume).symm (lpProd H₁ H₂ volume).symm hT i₁ i i'
  have h3 := h1.eq_mul_sign (corner_greenTogether_mem m₁ m) (corner_greenTogether_mem m₁ (hT ▸ m))
    (isInvertible_carried (isInvertible_together i₁ i))
    (isInvertible_carried (isInvertible_together i₁ i'))
  exact h3.trans ((congrArg _ (h2.trans hs)).trans (mul_one _))

namespace IsCoupledLine

variable {b₁ : ℝ →ᵇ H₁ →L[ℝ] H₁} {N N' : SquarePaths H₁ →L[ℝ] SquarePaths H₂}

/-- **The sign of an operator with moving terms** if both operators have a further equation. -/
theorem eq_of_moved_equation {a : Fin 0 → SquarePaths H₂}
    {w : unitInterval → Fin 1 → SquarePaths H₂}
    {S₁ : SquarePaths H₁ × (Fin 0 → ℝ) →L[ℝ] SquarePaths H₁ × (Fin 1 → ℝ)}
    (h : IsCoupledLine σ R₁ R₂ R' J C κ s.toCoupledEnd t.toCoupledEnd β' b₁ (b 1) N N' a)
    (hκ : 0 < κ) (hb : IsMovedLine σ R₂ s t b w)
    (hc : IsRatioBeside σ (greenSum R₁ (adjoint R₂)) R' J C (s.path κ) (t.path κ) β' τ c)
    (hS₁ : corner S₁ = greenOperator R₁ b₁) (i₁ : S₁.IsInvertible)
    (hw : ∀ e g, ∀ r : ℝ, S₁ (e, 0) = (0, 1) →
      greenOperator (adjoint R₂) (adjointTerm (b 1)) g + r • w 1 0 = κ • N (R₁ e) → r < 0) :
    τ (greenTogether S₁ (withColumns (greenOperator (adjoint R₂) (adjointTerm (b 0))) (w 0))) =
      c := by
  obtain ⟨τ₁, h1, h2⟩ := hb.exists_isRatioBeside hc
    (hS₁ ▸ subset_hull _ ⟨b₁, h.tendsto_fst_atBot, h.tendsto_fst_atTop, rfl⟩) i₁
  obtain ⟨v, hv⟩ : ∃ v, w 1 = fun _ => v :=
    ⟨w 1 0, funext fun i => congrArg (w 1) (Subsingleton.elim i 0)⟩
  have i₂ := hb.isInvertible 1
  rw [hv] at h2 hw i₂
  exact h2.symm.trans (h.eq_of_equation hκ h1 hS₁ i₁
    (clockPath_apply R₂ _ _) i₂ hw)

/-- **The sign of an operator with moving terms** if both operators are invertible. -/
theorem eq_of_moved {a : Fin 0 → SquarePaths H₂} {w : unitInterval → Fin 0 → SquarePaths H₂}
    (h : IsCoupledLine σ R₁ R₂ R' J C κ s.toCoupledEnd t.toCoupledEnd β' b₁ (b 1) N N' a)
    (hκ : 0 < κ) (hb : IsMovedLine σ R₂ s t b w)
    (hc : IsRatioBeside σ (greenSum R₁ (adjoint R₂)) R' J C (s.path κ) (t.path κ) β' τ c)
    (i₁ : (greenOperator R₁ b₁).IsInvertible) :
    τ (greenTogether (withoutBorder (greenOperator R₁ b₁))
      (withColumns (greenOperator (adjoint R₂) (adjointTerm (b 0))) (w 0))) = c := by
  obtain ⟨τ₁, h1, h2⟩ := hb.exists_isRatioBeside hc (S₁ := withoutBorder (greenOperator R₁ b₁))
    (subset_hull _ ⟨b₁, h.tendsto_fst_atBot, h.tendsto_fst_atTop, rfl⟩)
    (isInvertible_withoutBorder i₁)
  have h3 : withColumns (greenOperator (adjoint R₂) (adjointTerm (b 1))) (w 1) =
      withoutBorder (greenOperator (adjoint R₂) (adjointTerm (b 1))) :=
    eq_of_corner_eq (corner_withColumns _ _)
  rw [h3] at h2
  have i₂ := isInvertible_of_elim (hb.isInvertible 1)
  rw [clockPath, corner_borderedBy] at i₂
  exact h2.symm.trans (h.eq_of_isInvertible hκ h1 i₁ i₂)

/-- **The sign of an operator with moving terms** if the second operator has two further equations.
In the end they may be replaced by the equations `a`. -/
theorem eq_of_moved_columns {a : Fin 2 → SquarePaths H₂} {w : unitInterval → Fin 2 → SquarePaths H₂}
    (h : IsCoupledLine σ R₁ R₂ R' J C κ s.toCoupledEnd t.toCoupledEnd β' b₁ (b 1) N N' a)
    (hκ : 0 < κ) (hb : IsMovedLine σ R₂ s t b w)
    (hc : IsRatioBeside σ (greenSum R₁ (adjoint R₂)) R' J C (s.path κ) (t.path κ) β' τ c)
    (i₁ : (greenOperator R₁ b₁).IsInvertible) (hσ : σ * σ = 1) (hR : IsGreen R₂)
    (hs : (greenOperator R₂ (.const ℝ s.β₂)).IsInvertible)
    (ht : (greenOperator R₂ (.const ℝ t.β₂)).IsInvertible)
    (i₂ : (clockPath R₂ a (b 1)).IsInvertible)
    (ha : ∀ {𝒟 : Set (PathOperator H₂)} {τ : BorderFunction (SquarePaths H₂) (SquarePaths H₂)},
      Orients 𝒟 τ → greenOperator R₂ (b 1) ∈ 𝒟 →
        τ (clockPath R₂ a (b 1)) = τ (clockPath R₂ (w 1) (b 1))) :
    τ (greenTogether (withoutBorder (greenOperator R₁ b₁))
      (withColumns (greenOperator (adjoint R₂) (adjointTerm (b 0))) (w 0))) = c := by
  have h3 := areAdjoint_clockPath R₂ (w 1) (b 1)
  have h4 := areAdjoint_clockPath R₂ a (b 1)
  have h0 {τ₁} (h1 : IsRatioBeside σ (greenSum R₁ (adjoint R₂)) R' J C (s.toCoupledEnd.path κ)
      (t.toCoupledEnd.path κ) β' τ₁ c) := h.eq_of_columns hκ h1 i₁
        (clockPath_apply R₂ _ _) i₂
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, withoutBorder (greenOperator R₁ b₁) = S₁ := ⟨_, rfl⟩
  have m₁ : corner S₁ ∈ greenHull σ R₁ s.β₁ t.β₁ :=
    hS₁ ▸ subset_hull _ ⟨b₁, h.tendsto_fst_atBot, h.tendsto_fst_atTop, rfl⟩
  have i₁' : S₁.IsInvertible := hS₁ ▸ isInvertible_withoutBorder i₁
  rw [hS₁] at h0 ⊢
  obtain ⟨τ₁, h1, h2⟩ := hb.exists_isRatioBeside hc m₁ i₁'
  have h5 := greenOperator_adjoint_mem (R₂ := R₂) h.tendsto_snd_atBot h.tendsto_snd_atTop
  rw [← h4.corner_snd] at h5
  exact h2.symm.trans ((h1.greenTogether_eq m₁ h5 (h3.corner_snd.trans h4.corner_snd.symm) i₁'
    (h4.isInvertible i₂) (h3.isInvertible (hb.isInvertible 1)) (sign_eq_one_of_rows hR hσ hs ht
      h.tendsto_snd_atBot h.tendsto_snd_atTop h4 h3 i₂ (hb.isInvertible 1)
        fun hτ hm => (ha hτ hm).symm)).trans (h0 h1))

end IsCoupledLine

end FurtherProofs.InstantonKnot
