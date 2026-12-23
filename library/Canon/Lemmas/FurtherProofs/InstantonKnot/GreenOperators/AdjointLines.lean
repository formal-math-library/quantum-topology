/-
Signs of adjoint operators over a line, and isometries of the values.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commutators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ComplexSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartnerPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SkewSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedStatics
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.UnitaryTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TwistedSigns

/-!
# Signs of adjoint operators

Coherent signs of operators over a line determine such signs of their adjoints: an operator beside
an operator like its adjoint has a distinguished sign, since their direct sum is skew-adjoint.
Isometries of the values which keep the signs of the operators keep those of the adjoints.  If the
former signs are complex ones, so are the latter.

## Main definition

* `FurtherProofs.InstantonKnot.AreAdjointSigns`: coherent signs of adjoint operators.

## Main results

* `FurtherProofs.InstantonKnot.IsTurn.adjoint_const`,
  `FurtherProofs.InstantonKnot.IsComplexFor.adjoint`: isometries and complex structures of the
  values for the adjoint operators.
* `FurtherProofs.InstantonKnot.IsSignedLine.exists_areAdjointSigns`: **these signs exist.**
* `FurtherProofs.InstantonKnot.AreAdjointSigns.eq_mul`: the sign of an adjoint operator.
* `FurtherProofs.InstantonKnot.AreAdjointSigns.eq_of_isTurn`: **isometries keep these signs.**
* `FurtherProofs.InstantonKnot.AreAdjointSigns.isMultiple_complexSigns`: complex signs.
-/

open ContinuousLinearMap (adjoint)
open Filter MeasureTheory Set WithLp
open scoped BoundedContinuousFunction RealInnerProductSpace Topology
open private exists_eq_termSum from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Sum
open private carried_together_fst flip_carried_together_snd tendsto_termSum_adjoint from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointSigns

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R : PathOperator H} {g c J C : H →L[ℝ] H}

section Values

variable {β β' : H →L[ℝ] H}

/-- Isometries of the values which do not depend on the time are **turns for the adjoint
operator**. -/
theorem IsTurn.adjoint_const (h : IsTurn R (.const ℝ g) (.const ℝ c)) (hg : ∀ v, ‖g v‖ = ‖v‖) :
    IsTurn (adjoint R) (.const ℝ g) (.const ℝ (g ∘L adjoint c ∘L g)) :=
  h.adjoint_of_norm_eq fun _ => hg

/-- The adjoints of limits which an isometry carries over. -/
theorem IsTurn.comp_adjoint_eq (h : IsTurn R (.const ℝ g) (.const ℝ c)) (hg : ∀ v, ‖g v‖ = ‖v‖)
    (hβ : g ∘L β = c + β' ∘L g) :
    g ∘L adjoint β = g ∘L adjoint c ∘L g + adjoint β' ∘L g := by
  have h1 : adjoint g ∘L g = .id ℝ H := g.norm_map_iff_adjoint_comp_self.1 hg
  have h2 : g ∘L adjoint g = .id ℝ H := DFunLike.congr_fun (h.mul_adjointTerm fun _ => hg) 0
  have h3 := congrArg (fun A => g ∘L adjoint A ∘L g) hβ
  simp only [map_add, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_assoc, h1,
    ContinuousLinearMap.comp_id] at h3
  rw [h3, ← ContinuousLinearMap.comp_assoc g (adjoint g), h2, ContinuousLinearMap.id_comp]

/-- The adjoint of an orthogonal complex structure. -/
private theorem adjoint_eq_neg (hJ : J ∘L J = -.id ℝ H) (hn : ∀ v, ‖J v‖ = ‖v‖) :
    adjoint J = -J := by
  have h1 := congrArg (· ∘L J) (J.norm_map_iff_adjoint_comp_self.1 hn)
  simp only [ContinuousLinearMap.comp_assoc, hJ, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.comp_id] at h1
  exact neg_eq_iff_eq_neg.1 h1

/-- Orthogonal **complex structures** of the values, for the adjoint operator. -/
protected theorem IsComplexFor.adjoint (h : IsComplexFor R J C) (hJ : ∀ v, ‖J v‖ = ‖v‖) :
    IsComplexFor (adjoint R) J (adjoint C) where
  comp_self := h.comp_self
  comp_comm := by
    have h1 := congrArg adjoint h.comp_comm
    rw [map_neg, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      adjoint_eq_neg h.comp_self hJ, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg,
      neg_neg] at h1
    exact h1.symm
  comm := by
    have h1 := (HasCommutator.adjoint h.comm).neg
    rwa [adjoint_eq_neg h.comp_self hJ, neg_neg, neg_neg] at h1

/-- The adjoints of complex linear limits are complex linear. -/
theorem IsComplexFor.conjugateTerm_adjoint (h : IsComplexFor R J C) (hJ : ∀ v, ‖J v‖ = ‖v‖)
    (hβ : conjugateTerm J C β = β) : conjugateTerm J (adjoint C) (adjoint β) = adjoint β := by
  have h1 := congrArg adjoint hβ
  rw [conjugateTerm, map_neg, map_add, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_eq_neg h.comp_self hJ] at h1
  simpa only [conjugateTerm, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg,
    (h.adjoint hJ).comp_comm, ContinuousLinearMap.comp_assoc] using h1

end Values

variable {σ : ℝ} {𝓛 : Type*}

/-- The signs `υ` of the adjoint operators are coherent, and they belong to the signs `τ`: an
operator beside an operator like its adjoint has the distinguished sign of skew-adjoint operators,
up to the order of the further unknowns and equations.  The limits `β s` have the degrees `d s`. -/
structure AreAdjointSigns (hσ : σ * σ = 1) (R : PathOperator H) (β : 𝓛 → H →L[ℝ] H)
    (d : 𝓛 → ZMod 2) (τ υ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)) : Prop where
  isSignedLine : IsSignedLine atTop (fun a : Ioi (0 : ℝ) => timePieces hσ a)
    (fun s t => greenOperators σ R (β s) (β t)) τ
  isGreenLine : IsGreenLine hσ (adjoint R) (fun s => adjoint (β s)) υ
  hasParity (s t : 𝓛) :
    HasParity (greenHull σ (adjoint R) (adjoint (β s)) (adjoint (β t))) (d s + d t)
  exists_isSkewSign (s t : 𝓛) : ∃ ω, IsSkewSign σ (greenSum R (adjoint R)) (exchangeValues H)
      (termSum (β s) (adjoint (β s))) (termSum (β t) (adjoint (β t))) ω ∧
    ∀ {p₁ q₁ p₂ q₂ : ℕ} {S₁ : SquarePaths H × (Fin p₁ → ℝ) →L[ℝ] SquarePaths H × (Fin q₁ → ℝ)}
      {S₂ : SquarePaths H × (Fin p₂ → ℝ) →L[ℝ] SquarePaths H × (Fin q₂ → ℝ)},
      corner S₁ ∈ greenOperators σ R (β s) (β t) →
      corner S₂ ∈ greenHull σ (adjoint R) (adjoint (β s)) (adjoint (β t)) → S₁.IsInvertible →
      S₂.IsInvertible → ω (greenTogether S₁ S₂) =
        (-1) ^ (p₁ * (p₂ + q₂) + (d s).val * (p₁ + q₁)) * (τ s t S₁ * υ s t S₂)

variable {hσ : σ * σ = 1} {β : 𝓛 → H →L[ℝ] H} {d : 𝓛 → ZMod 2}
  {τ υ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- **The signs of adjoint operators** exist. -/
theorem IsSignedLine.exists_areAdjointSigns (h : IsSignedLine atTop
      (fun a : Ioi (0 : ℝ) => timePieces hσ a) (fun s t => greenOperators σ R (β s) (β t)) τ)
    (hR : IsGreen R) (hi : ∀ s, (greenOperator R (.const ℝ (β s))).IsInvertible)
    (hd : ∀ s t, HasParity (greenOperators σ R (β s) (β t)) (d s + d t)) :
    ∃ υ, AreAdjointSigns hσ R β d τ υ := by
  obtain ⟨τ₁, hτ₁, h1⟩ := hR.exists_isGreenLine hi h
  obtain ⟨υ, hυ, hp, -⟩ := h.exists_isGreenLine_adjoint hR hi hd
  obtain ⟨τ₂, hτ₂, h2, -⟩ := hτ₁.exists_sum hυ hp
  obtain ⟨ω, hω, h3⟩ := (isSkewBy_greenSum_adjoint R).exists_isGreenLine hτ₂.isGreen hσ
    (fun s => inner_termSum_adjoint (β s)) hτ₂.isInvertible
  obtain ⟨ρ, hρ, h4⟩ := hτ₂.isSignedLine.exists_isMultiple hω.isSignedLine
  refine ⟨twistedSigns ρ υ, h, ⟨hυ.isGreen, hυ.isInvertible, hυ.isSignedLine.twist hρ⟩, hp,
    fun s t => ⟨ω s t, h3 s t, fun {p₁ q₁ p₂ q₂ S₁ S₂} m₁ m₂ i₁ i₂ => ?_⟩⟩
  have m₁' : corner S₁ ∈ greenHull σ R (β s) (β t) := subset_hull _ m₁
  have h5 : d s * ((p₁ + q₁ : ℕ) : ZMod 2) = (((d s).val * (p₁ + q₁) : ℕ) : ZMod 2) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [h4 s t _ (corner_greenTogether_mem m₁' m₂)
    (isInvertible_carried (isInvertible_together i₁ i₂)), h2 m₁' m₂ i₁ i₂, h1 s t S₁ m₁ i₁, h5,
    neg_one_pow_val, pow_add]
  change _ = _ * (_ * (ρ s * ρ t * υ s t S₂))
  ring

/-- An operator beside its adjoint is skew-adjoint, and its further unknowns and equations are
adjoint to each other. -/
private theorem exists_skew {m : ℕ} {b : ℝ →ᵇ H →L[ℝ] H} {β₀ β₁ : H →L[ℝ] H}
    {S₁ : SquarePaths H × (Fin 0 → ℝ) →L[ℝ] SquarePaths H × (Fin m → ℝ)}
    {S₂ : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin 0 → ℝ)}
    (h : AreAdjoint R b S₁ S₂) (hb₀ : Tendsto (fun t => b (σ * t)) atBot (𝓝 β₀))
    (hb₁ : Tendsto (fun t => b (σ * t)) atTop (𝓝 β₁)) :
    ∃ (b' : ℝ →ᵇ WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H))
      (ψ : Fin (0 + m) → SquarePaths (WithLp 2 (H × H))),
      Tendsto (fun t => b' (σ * t)) atBot (𝓝 (termSum β₀ (adjoint β₀))) ∧
      Tendsto (fun t => b' (σ * t)) atTop (𝓝 (termSum β₁ (adjoint β₁))) ∧
      (∀ t x, ⟪b' t x, exchangeValues H x⟫ = 0) ∧
      (∀ x, (greenTogether S₁ S₂ x).1 =
        greenOperator (greenSum R (adjoint R)) b' x.1 + ∑ i, x.2 i • ψ i) ∧
      ∀ x i, (greenTogether S₁ S₂ x).2 (i.cast (zero_add m)) =
        -⟪ψ i, (exchangeValues H).compLpL 2 volume (greenSum R (adjoint R) x.1)⟫ := by
  obtain ⟨e, c, h1, h2⟩ := h
  obtain ⟨b', hb'⟩ := exists_eq_termSum b (adjointTerm b)
  have h3 := flip_carried_together_snd (fun x => congrArg Prod.snd (h1 x))
    fun x => congrArg Prod.snd (h2 x)
  refine ⟨b', _, tendsto_termSum_adjoint hb' hb₀, tendsto_termSum_adjoint hb' hb₁,
    fun t x => hb' t ▸ inner_termSum_adjoint (b t) x,
    carried_together_fst hb' (fun x => congrArg Prod.fst (h1 x)) fun x => congrArg Prod.fst (h2 x),
    fun x i => Eq.trans (congrArg _ (Fin.ext ?_)) (h3 x i)⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin m, Fin.natAdd 0 j = i := ⟨i.cast (zero_add m), Fin.ext (zero_add _)⟩
  rw [finAddFlip_apply_natAdd]
  exact zero_add _

/-- **The sign of an adjoint operator.** -/
theorem AreAdjointSigns.eq_mul (h : AreAdjointSigns hσ R β d τ υ) {s t : 𝓛} {n : ℕ}
    {b : ℝ →ᵇ H →L[ℝ] H} {S : SquarePaths H × (Fin 0 → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}
    {S' : SquarePaths H × (Fin n → ℝ) →L[ℝ] SquarePaths H × (Fin 0 → ℝ)}
    (hb₀ : Tendsto (fun t => b (σ * t)) atBot (𝓝 (β s)))
    (hb₁ : Tendsto (fun t => b (σ * t)) atTop (𝓝 (β t))) (hS : AreAdjoint R b S S')
    (hi : S.IsInvertible) : corner S' ∈ greenHull σ (adjoint R) (adjoint (β s)) (adjoint (β t)) ∧
      S'.IsInvertible ∧ τ s t S = (-1) ^ ((d s).val * n) * υ s t S' := by
  obtain ⟨ω, hω, h1⟩ := h.exists_isSkewSign s t
  have hA := (adjoint (𝕜 := ℝ) (E := H) (F := H)).continuous
  have m : corner S ∈ greenOperators σ R (β s) (β t) := ⟨b, hb₀, hb₁, hS.corner_fst⟩
  have m' : corner S' ∈ greenHull σ (adjoint R) (adjoint (β s)) (adjoint (β t)) :=
    subset_hull (greenOperators σ (adjoint R) (adjoint (β s)) (adjoint (β t)))
      ⟨adjointTerm b, (hA.tendsto _).comp hb₀, (hA.tendsto _).comp hb₁, hS.corner_snd⟩
  have i' := hS.isInvertible hi
  obtain ⟨b', ψ, hb₀', hb₁', h2, h3, h4⟩ := exists_skew hS hb₀ hb₁
  have h5 : ω (greenTogether S S') = 1 := hω.eq_one (isSkewBy_greenSum_adjoint R) hb₀' hb₁' h2
    (zero_add n) h3 h4 (isInvertible_carried (isInvertible_together hi i'))
  rw [h1 m m' hi i', zero_mul, zero_add, zero_add] at h5
  have h6 := (h.isGreenLine.isSignedLine.orients s t).mul_self m' i'
  have h7 := neg_one_pow_mul_self ((d s).val * n)
  refine ⟨m', i', ?_⟩
  linear_combination (-1) ^ ((d s).val * n) * υ s t S' * h5 -
    τ s t S * υ s t S' * υ s t S' * h7 - τ s t S * h6

omit [CompleteSpace H] in
/-- Turned operators `1 + b R` are such operators. -/
private theorem corner_turnedOperator_mem_greenOperators {β₀ β₁ β₀' β₁' : H →L[ℝ] H}
    (hg : IsTurn R (.const ℝ g) (.const ℝ c)) (h₀ : g ∘L β₀ = c + β₀' ∘L g)
    (h₁ : g ∘L β₁ = c + β₁' ∘L g) {p q : ℕ}
    {T : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
    (hT : corner T ∈ greenOperators σ R β₀ β₁) :
    corner (turnedOperator R g c T) ∈ greenOperators σ R β₀' β₁' := by
  obtain ⟨b, hb₀, hb₁, hb⟩ := hT
  obtain ⟨b', hb₀', hb₁', -, h1⟩ := hg.exists_comp_greenOperator h₀ h₁ hb₀ hb₁
  refine ⟨b', hb₀', hb₁', ContinuousLinearMap.ext fun f => ?_⟩
  obtain ⟨f, rfl⟩ := hg.isInvertible_turnUnknowns.surjective f
  have h2 := congrArg Prod.fst (DFunLike.congr_fun (hg.comp_eq_turnedOperator_comp T) (f, 0))
  exact h2.symm.trans ((congrArg (g.compLpL 2 volume) (DFunLike.congr_fun hb f)).trans
    (DFunLike.congr_fun h1 f))

/-- **Isometries keep the signs of adjoint operators** if they keep those of the operators. -/
theorem AreAdjointSigns.eq_of_isTurn (h : AreAdjointSigns hσ R β d τ υ) {x x' y y' : 𝓛}
    (hd : d x' = d x) (hg : IsTurn R (.const ℝ g) (.const ℝ c)) (hgi : ∀ v, ‖g v‖ = ‖v‖)
    (hx : g ∘L β x = c + β x' ∘L g) (hy : g ∘L β y = c + β y' ∘L g)
    (hτ : ∀ {p q : ℕ} {T T' : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)},
      corner T ∈ greenOperators σ R (β x) (β y) → T.IsInvertible →
      (g.compLpL 2 volume).prodMap (.id ℝ _) ∘L T =
        T' ∘L (turnUnknowns R (.const ℝ g) (.const ℝ c)).prodMap (.id ℝ _) →
          τ x' y' T' = τ x y T)
    {p q : ℕ} {S S' : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
    (hS : corner S ∈ greenHull σ (adjoint R) (adjoint (β x)) (adjoint (β y))) (hi : S.IsInvertible)
    (hSS' : (g.compLpL 2 volume).prodMap (.id ℝ _) ∘L S =
      S' ∘L (turnUnknowns (adjoint R) (.const ℝ g)
        (.const ℝ (g ∘L adjoint c ∘L g))).prodMap (.id ℝ _)) : υ x' y' S' = υ x y S := by
  have hg' := hg.adjoint_const hgi
  have hx' := hg.comp_adjoint_eq hgi hx
  have hy' := hg.comp_adjoint_eq hgi hy
  obtain ⟨ω, hω, h1⟩ := h.exists_isSkewSign x y
  obtain ⟨ω', hω', h2⟩ := h.exists_isSkewSign x' y'
  obtain ⟨m, n, T, hT, hTi⟩ := (h.isSignedLine.isOperatorClass x y).exists_isInvertible
  obtain rfl := hg'.turnedOperator_eq hSS'
  have hS' := hg'.corner_turnedOperator_mem hx' hy' hS
  have hT' := corner_turnedOperator_mem_greenOperators hg hx hy hT
  have h3 (v : H) (w : H) : ⟪g v, g w⟫ = ⟪v, w⟫ :=
    LinearIsometry.inner_map_map ⟨g.toLinearMap, hgi⟩ v w
  have h4 : exchangeValues H ∘L termSum g g = termSum g g ∘L exchangeValues H :=
    ContinuousLinearMap.ext fun v => ofLp_injective 2 (Prod.ext rfl (map_neg g v.fst).symm)
  have h5 : ω' (turnedOperator (greenSum R (adjoint R)) (termSum g g)
      (termSum c (g ∘L adjoint c ∘L g)) (greenTogether T S)) = ω (greenTogether T S) := by
    refine hω.eq_of_isTurn (isSkewBy_greenSum_adjoint R) hσ (inner_termSum_adjoint (β x))
      (inner_termSum_adjoint (β y)) hω' (hg.sum_of_const hg') (fun v => ?_) h4 (fun v => ?_)
      (termSum_comp_termSum hx hx') (termSum_comp_termSum hy hy')
      (corner_greenTogether_mem (subset_hull _ hT) hS)
      (isInvertible_carried (isInvertible_together hTi hi))
      ((hg.sum_of_const hg').comp_eq_turnedOperator_comp _)
    · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2]
      exact congrArg₂ (fun a b => a ^ 2 + b ^ 2) (hgi v.fst) (hgi v.snd)
    · refine (prod_inner_apply _ _).trans ?_
      change ⟪c v.fst, g v.snd⟫ + ⟪g (adjoint c (g v.snd)), -g v.fst⟫ = 0
      rw [inner_neg_right, h3, ContinuousLinearMap.adjoint_inner_left, real_inner_comm,
        add_neg_cancel]
  rw [turnedOperator_greenTogether hg hg', h1 hT hS hTi hi, h2 hT' hS'
    (hg.isInvertible_turnedOperator hTi) (hg'.isInvertible_turnedOperator hi), hd,
    hτ hT hTi (hg.comp_eq_turnedOperator_comp T)] at h5
  have h6 := (h.isSignedLine.orients x y).mul_self hT hTi
  have h7 := neg_one_pow_mul_self (m * (p + q) + (d x).val * (m + n))
  generalize (-1 : ℤ) ^ (m * (p + q) + (d x).val * (m + n)) = e at *
  linear_combination e * τ x y T * h5 - (υ x' y' (turnedOperator (adjoint R) g
    (g ∘L adjoint c ∘L g) S) - υ x y S) * (τ x y T * τ x y T * h7 + h6)

/-- **The signs of adjoint operators are complex ones** if this is so for the operators. -/
theorem AreAdjointSigns.isMultiple_complexSigns (h : AreAdjointSigns hσ R β d τ υ) {s t : 𝓛}
    (hJ : IsComplexFor R J C) (hn : ∀ v, ‖J v‖ = ‖v‖) (h₀ : conjugateTerm J C (β s) = β s)
    (h₁ : conjugateTerm J C (β t) = β t) (hτ : IsMultiple 1 (greenOperators σ R (β s) (β t))
      (complexSigns (onUnknowns R J C) (J.compLpL 2 volume)) (τ s t)) :
    IsMultiple 1 (greenHull σ (adjoint R) (adjoint (β s)) (adjoint (β t)))
      (complexSigns (onUnknowns (adjoint R) J (adjoint C)) (J.compLpL 2 volume)) (υ s t) := by
  intro p q S hS hi
  obtain ⟨ω, hω, h1⟩ := h.exists_isSkewSign s t
  obtain ⟨m, n, T, hT, hTi⟩ := (h.isSignedLine.isOperatorClass s t).exists_isInvertible
  have hJ' := hJ.adjoint hn
  have h₀' := hJ.conjugateTerm_adjoint hn h₀
  have h₁' := hJ.conjugateTerm_adjoint hn h₁
  have c₁ := hJ.isAlmostComplex (h.isSignedLine.isOperatorClass s t).hull h₀ h₁
    (subset_hull _ hT)
  have c₂ := hJ'.isAlmostComplex (h.isGreenLine.isSignedLine.isOperatorClass s t) h₀' h₁' hS
  have h2 : exchangeValues H ∘L termSum J J = termSum J J ∘L exchangeValues H :=
    ContinuousLinearMap.ext fun v => ofLp_injective 2 (Prod.ext rfl (map_neg J v.fst).symm)
  have h3 := hω.isMultiple_complexSigns (isSkewBy_greenSum_adjoint R) hσ
    (inner_termSum_adjoint (β s)) (inner_termSum_adjoint (β t)) (hJ.sum hJ') h2
    (by rw [conjugateTerm_termSum, h₀, h₀']) (by rw [conjugateTerm_termSum, h₁, h₁'])
    (greenTogether T S) (corner_greenTogether_mem (subset_hull _ hT) hS)
    (isInvertible_carried (isInvertible_together hTi hi))
  have h4 := (h.isSignedLine.orients s t).mul_self hT hTi
  have h5 := hτ T hT hTi
  have h6 := ((even_add_of_isAlmostComplex hJ'.onUnknowns_comp_onUnknowns hJ'.compLpL_comp_compLpL
    hi c₂).mul_left m).add ((even_add_of_isAlmostComplex hJ.onUnknowns_comp_onUnknowns
      hJ.compLpL_comp_compLpL hTi c₁).mul_left (d s).val)
  rw [complexSigns_greenTogether hJ hJ' hTi hi c₁ c₂, h1 hT hS hTi hi, h6.neg_one_pow] at h3
  rw [one_mul] at h5 ⊢
  rw [← h5] at h3
  linear_combination τ s t T * h3 - (υ s t S - complexSigns (onUnknowns (adjoint R) J (adjoint C))
    (J.compLpL 2 volume) S) * h4

end FurtherProofs.InstantonKnot
