/-
Signs which static operators on direct sums have along a path of limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovingEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairSigns

/-!
# Signs of static operators on direct sums

If coherent signs do not jump along paths of limits of two operators, then so do the signs of their
direct sum.  So a path in front of another one does not change the signs of pairs of limits.

## Main results

* `FurtherProofs.InstantonKnot.AreSumsOfSigns.isStaticSign`: **signs of direct sums** which static
  operators have.
* `FurtherProofs.InstantonKnot.AreAdjointSums.isStaticSign`: signs of operators beside adjoint
  ones.
* `FurtherProofs.InstantonKnot.ArePairSigns.apply_eq_apply`: the signs of partners which move.
* `FurtherProofs.InstantonKnot.ArePairSigns.eq_of_isStaticSign`: a path in front of another one.
-/

open MeasureTheory Set
open private isMoving_carried_hull IsMoving.exists_mem from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartnerPaths

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {R₁ : PathOperator H₁}
  {R₂ : PathOperator H₂} {σ : ℝ} {γ₁ : unitInterval → H₁ →L[ℝ] H₁} {γ₂ : unitInterval → H₂ →L[ℝ] H₂}
  {σ₁ : BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
  {σ₂ : BorderFunction (SquarePaths H₂) (SquarePaths H₂)}
  {τ : BorderFunction (SquarePaths (WithLp 2 (H₁ × H₂))) (SquarePaths (WithLp 2 (H₁ × H₂)))}

/-- The index along a path of static operators is even. -/
private theorem hasParity_zero {D : unitInterval → PathOperator H₁}
    {ς : unitInterval → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
    (h : OrientsMoving D (fun z => greenHull σ R₁ (γ₁ 0) (γ₁ z)) ς)
    (hi : (greenOperator R₁ (.const ℝ (γ₁ 0))).IsInvertible) (z : unitInterval) :
    HasParity (greenHull σ R₁ (γ₁ 0) (γ₁ z)) 0 :=
  h.toIsMoving.hasParity (z₀ := 0) ((h.isOperatorClass 0).hasParity_zero
    (subset_hull _ (const_mem_greenOperators σ R₁ (γ₁ 0))) hi) z

/-- **Signs of static operators on direct sums.** -/
theorem IsStaticSign.sum (h₁ : IsStaticSign σ R₁ γ₁ σ₁) (h₂ : IsStaticSign σ R₂ γ₂ σ₂)
    (hσ : σ * σ = 1) (hR₁ : IsGreen R₁) (hR₂ : IsGreen R₂) (hγ₁ : Continuous γ₁)
    (hγ₂ : Continuous γ₂) (hi₁ : ∀ z, (greenOperator R₁ (.const ℝ (γ₁ z))).IsInvertible)
    (hi₂ : ∀ z, (greenOperator R₂ (.const ℝ (γ₂ z))).IsInvertible)
    (hτ : Orients (greenHull σ (greenSum R₁ R₂) (termSum (γ₁ 0) (γ₂ 0)) (termSum (γ₁ 1) (γ₂ 1))) τ)
    (h : ∀ {k l m n} {S : SquarePaths H₁ × (Fin k → ℝ) →L[ℝ] SquarePaths H₁ × (Fin l → ℝ)}
      {T : SquarePaths H₂ × (Fin m → ℝ) →L[ℝ] SquarePaths H₂ × (Fin n → ℝ)}, Even (k + l) →
        Even (m + n) → corner S ∈ greenHull σ R₁ (γ₁ 0) (γ₁ 1) →
          corner T ∈ greenHull σ R₂ (γ₂ 0) (γ₂ 1) → S.IsInvertible → T.IsInvertible →
            τ (greenTogether S T) = σ₁ S * σ₂ T) :
    IsStaticSign σ (greenSum R₁ R₂) (fun z => termSum (γ₁ z) (γ₂ z)) τ := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨D₁, ς₁, h₁, h1, h1'⟩ := h₁
  obtain ⟨D₂, ς₂, h₂, h2, h2'⟩ := h₂
  obtain ⟨D, hD⟩ := exists_isMoving_greenHull hσ (R := fun _ : unitInterval => greenSum R₁ R₂)
    continuous_const (fun _ => hR₁.sum hR₂) (β₀ := fun _ => termSum (γ₁ 0) (γ₂ 0)) continuous_const
    (continuous_termSum hγ₁ hγ₂) (fun _ => isInvertible_greenOperator_termSum (hi₁ 0) (hi₂ 0))
    fun z => isInvertible_greenOperator_termSum (hi₁ z) (hi₂ z)
  obtain ⟨ς, hς, h3⟩ := hD.exists_orientsMoving (z₀ := 1) hτ
  have e₁ := hasParity_zero h₁ (hi₁ 0)
  have e₂ := hasParity_zero h₂ (hi₂ 0)
  -- the signs are products
  have h4 : IsSum (greenHull σ R₁ (γ₁ 0) (γ₁ 0)) (ς₁ 0) (greenHull σ R₂ (γ₂ 0) (γ₂ 0)) (ς₂ 0)
      (pairHull σ R₁ R₂ (termSum (γ₁ 0) (γ₂ 0)) (termSum (γ₁ 0) (γ₂ 0)))
      ((ς 0).carried (lpProd H₁ H₂ volume) (lpProd H₁ H₂ volume)) := by
    obtain ⟨A, hA, hA'⟩ := IsMoving.exists_mem h₁.toIsMoving 0
    obtain ⟨B, hB, hB'⟩ := IsMoving.exists_mem h₂.toIsMoving 0
    have h5 := hς.carried (a := lpProd H₁ H₂ volume) (b := lpProd H₁ H₂ volume)
    refine (h₁.of_isMoving hA).isSum (h₂.of_isMoving hB) (h5.of_isMoving ?_)
      (fun z => prodMap_mem_pairHull) e₂ (z₀ := 1) ?_ 0
    · exact isMoving_carried_hull hς.toIsMoving (.prod_mapL ℝ hA.continuous hB.continuous) fun z =>
        prodMap_mem_pairHull (hA' z) (hB' z)
    · refine ⟨h5.orients 1, prodMap_mem_pairHull, fun {k l m n S T} hS hT hSi hTi => ?_⟩
      have e1 := h3 (greenTogether S T) (corner_greenTogether_mem hS hT)
        (isInvertible_carried (isInvertible_together hSi hTi))
      rw [one_mul, h (ZMod.natCast_eq_zero_iff_even.1 (e₁ 1 hS hSi))
        (ZMod.natCast_eq_zero_iff_even.1 (e₂ 1 hT hTi)) hS hT hSi hTi] at e1
      have e2 := h1' S hS hSi
      have e3 := h2' T hT hTi
      rw [one_mul] at e2 e3
      rw [e2, e3]
      exact e1
  refine ⟨D, ς, hς, ?_, fun _ _ S hS hi => h3 S hS hi⟩
  have h5 := h4.together_eq (S₁ := withoutBorder (greenOperator R₁ (.const ℝ (γ₁ 0))))
    (S₂ := withoutBorder (greenOperator R₂ (.const ℝ (γ₂ 0))))
    (subset_hull _ (const_mem_greenOperators σ R₁ (γ₁ 0)))
    (subset_hull _ (const_mem_greenOperators σ R₂ (γ₂ 0))) (isInvertible_withoutBorder (hi₁ 0))
    (isInvertible_withoutBorder (hi₂ 0))
  rw [h1, h2, one_mul] at h5
  rw [← greenTogether_withoutBorder]
  exact h5

/-- **Signs of direct sums which static operators have.** -/
theorem AreSumsOfSigns.isStaticSign {𝓛 : Type*} {hσ : σ * σ = 1} {β₁ : 𝓛 → H₁ →L[ℝ] H₁}
    {β₂ : 𝓛 → H₂ →L[ℝ] H₂} {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
    {σ₂ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₂) (SquarePaths H₂)}
    {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (WithLp 2 (H₁ × H₂)))
      (SquarePaths (WithLp 2 (H₁ × H₂)))} (h : AreSumsOfSigns R₁ R₂ σ β₁ β₂ σ₁ σ₂ τ)
    (hτ : IsGreenLine hσ (greenSum R₁ R₂) (fun s => termSum (β₁ s) (β₂ s)) τ) (hR₁ : IsGreen R₁)
    (hR₂ : IsGreen R₂) {s t : 𝓛} {γ₁ : Path (β₁ s) (β₁ t)} {γ₂ : Path (β₂ s) (β₂ t)}
    (hi₁ : ∀ z, (greenOperator R₁ (.const ℝ (γ₁ z))).IsInvertible)
    (hi₂ : ∀ z, (greenOperator R₂ (.const ℝ (γ₂ z))).IsInvertible)
    (h₁ : IsStaticSign σ R₁ γ₁ (σ₁ s t)) (h₂ : IsStaticSign σ R₂ γ₂ (σ₂ s t)) :
    IsStaticSign σ (greenSum R₁ R₂) (fun z => termSum (γ₁ z) (γ₂ z)) (τ s t) := by
  obtain ⟨e, d, he, hd, h⟩ := h
  refine h₁.sum h₂ hσ hR₁ hR₂ γ₁.continuous γ₂.continuous hi₁ hi₂ ?_
    fun {k l m n S T} hkl hmn hS hT hSi hTi => ?_
  · simpa using hτ.isSignedLine.orients s t
  · rw [γ₁.source, γ₁.target] at hS
    rw [γ₂.source, γ₂.target] at hT
    have h3 : e s t = 0 := (he s t hS hSi).symm.trans (ZMod.natCast_eq_zero_iff_even.2 hkl)
    rw [h hS hT hSi hTi, h3, mul_zero, ZMod.val_zero, pow_zero, one_mul,
      Even.neg_one_pow (hmn.mul_left k), one_mul]

/-! ### Operators beside adjoint ones -/

section Adjoint

open ContinuousLinearMap (adjoint)

variable {𝓛 : Type*} {hσ : σ * σ = 1} {β₁ : 𝓛 → H₁ →L[ℝ] H₁} {β₂ : 𝓛 → H₂ →L[ℝ] H₂}
  {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
  {σ₂ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₂) (SquarePaths H₂)}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (WithLp 2 (H₁ × H₂)))
    (SquarePaths (WithLp 2 (H₁ × H₂)))}

/-- **Signs of operators beside adjoint ones** which do not jump along a path of limits. -/
theorem AreAdjointSums.isStaticSign (h : AreAdjointSums hσ R₁ R₂ β₁ β₂ σ₁ σ₂ τ) {x x' : 𝓛}
    (hx : β₁ x' = β₁ x) (hσx : σ₁ x x' = σ₁ x x) {q : unitInterval → H₂ →L[ℝ] H₂}
    (hq : Continuous q) (hq0 : q 0 = β₂ x) (hq1 : q 1 = β₂ x')
    (hi : ∀ z, (greenOperator R₂ (.const ℝ (q z))).IsInvertible)
    (hυ : ∀ {d υ}, AreAdjointSigns hσ R₂ β₂ d σ₂ υ →
      IsStaticSign σ (adjoint R₂) (fun z => adjoint (q z)) (υ x x')) :
    IsStaticSign σ (greenSum R₁ (adjoint R₂)) (fun z => termSum (β₁ x) (adjoint (q z)))
      (τ x x') := by
  obtain ⟨d, υ, h1, h2⟩ := h.exists_areAdjointSigns
  let γ₁ : Path (β₁ x) (β₁ x') := ⟨⟨fun _ => β₁ x, continuous_const⟩, rfl, hx.symm⟩
  let γ : Path (β₂ x) (β₂ x') := ⟨⟨q, hq⟩, hq0, hq1⟩
  refine h2.isStaticSign (γ₁ := γ₁) (γ₂ := γ.map (adjoint (𝕜 := ℝ)).continuous) h.isGreenLine
    h.isGreenLine_left.isGreen h.isGreenLine_right.isGreen.adjoint
    (fun _ => h.isGreenLine_left.isInvertible x) (fun z => ?_) ?_ (hυ h1)
  · have h3 := isInvertible_greenOperator_adjoint (hi z)
    rwa [adjointTerm_const] at h3
  · rw [hσx]
    exact h.isGreenLine_left.isStaticSign_const x

end Adjoint

/-! ### Pairs -/

section Pairs

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {hσ : σ * σ = 1}
  {R : PathOperator H} {R' : PathOperator H'} {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
  {𝓛 𝓜 : Type*} {β : 𝓛 → H →L[ℝ] H} {β' : 𝓜 → H' →L[ℝ] H'}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
  {τ : 𝓛 × 𝓜 → 𝓛 × 𝓜 → BorderFunction (SquarePaths (WithLp 2 (H × H')))
    (SquarePaths (WithLp 2 (H × H')))} {E : LimitPath β → LimitPath β' → ℤ}

omit [CompleteSpace H] [CompleteSpace H'] in
/-- A path in front of one which becomes complex linear beside a partner. -/
theorem ArePartnerPaths.trans {b b' b'' : H →L[ℝ] H} {γ : Path b b'} {δ : Path b' b''}
    {q : unitInterval → H' →L[ℝ] H'} (h : ArePartnerPaths R R' J C δ q)
    (hγ : ∀ z, (greenOperator R (.const ℝ (γ z))).IsInvertible) :
    ArePartnerPaths R R' J C (γ.trans δ) q where
  continuous_fst := (γ.trans δ).continuous
  continuous_snd := h.continuous_snd
  isInvertible_fst z := by
    rw [Path.trans_apply]
    split_ifs
    exacts [hγ _, h.isInvertible_fst _]
  isInvertible_snd := h.isInvertible_snd
  isLinearBeside := by
    rw [(γ.trans δ).target, ← δ.target]
    exact h.isLinearBeside

/-- Signs which static operators have beside a static operator. -/
private theorem ArePairSigns.isStaticSign (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E) {x x' : 𝓛}
    {γ : Path (β x) (β x')} (hγ : IsStaticSign σ R γ (τ₀ x x'))
    (hi : ∀ z, (greenOperator R (.const ℝ (γ z))).IsInvertible) (q : LimitPath β') :
    IsStaticSign σ (greenSum R R') (fun z => termSum (γ z) (q.1.2 0)) (τ (x, q.1.1) (x', q.1.1)) :=
  q.2 ▸ h.areSumsOfSigns.isStaticSign h.isGreenLine h.isGreenLine_left.isGreen
    h.isGreenLine_right.isGreen (s := (x, q.1.1)) (t := (x', q.1.1)) (γ₁ := γ)
    (γ₂ := .refl (β' q.1.1)) hi (fun _ => h.isGreenLine_right.isInvertible _) hγ
    (h.isGreenLine_right.isStaticSign_const q.1.1)

omit [CompleteSpace H] [CompleteSpace H'] in
/-- Signs of pairs whose product is one. -/
private theorem ArePairSigns.eq_of_mul_eq_one (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E)
    {p p' : LimitPath β} {q : LimitPath β'} (hE : E p q * E p' q = 1) : E p q = E p' q := by
  rw [← mul_one (E p q), ← h.mul_self p' q, ← mul_assoc, hE, one_mul]

/-- **The signs of partners which move** do not change, if this holds for the operators at which
they begin. -/
theorem ArePairSigns.apply_eq_apply (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E)
    {x x' : 𝓛} {y y' : 𝓜} {p : unitInterval → unitInterval → H →L[ℝ] H}
    {q : unitInterval → unitInterval → H' →L[ℝ] H'} (hp : Continuous p.uncurry)
    (hq : Continuous q.uncurry) (hx : p 0 0 = β x) (hx' : p 1 0 = β x') (hy : q 0 0 = β' y)
    (hy' : q 1 0 = β' y') (hpq : ∀ z, ArePartnerPaths R R' J C (p z) (q z))
    (hτ : IsStaticSign σ R (fun z => p z 0) (τ₀ x x'))
    (hτ' : IsStaticSign σ R' (fun z => q z 0) (τ' y y')) :
    E ⟨(x, p 0), hx⟩ ⟨(y, q 0), hy⟩ = E ⟨(x', p 1), hx'⟩ ⟨(y', q 1), hy'⟩ := by
  have h1 : IsStaticSign σ (greenSum R R') (fun z => besidePath J C (p z) (q z) 0)
      (τ (x, y) (x', y')) := by
    simp only [besidePath_zero]
    exact h.areSumsOfSigns.isStaticSign h.isGreenLine h.isGreenLine_left.isGreen
      h.isGreenLine_right.isGreen (s := (x, y)) (t := (x', y'))
      (γ₁ := ⟨⟨fun z => p z 0, hp.comp (.prodMk_left 0)⟩, hx, hx'⟩)
      (γ₂ := ⟨⟨fun z => q z 0, hq.comp (.prodMk_left 0)⟩, hy, hy'⟩)
      (fun z => (hpq z).isInvertible_fst 0) (fun z => (hpq z).isInvertible_snd 0) hτ hτ'
  have h2 := h1.eq_one_of_isPathRatio (q := fun z => besidePath J C (p z) (q z)) hσ
    h.isGreenLine.isGreen h.isComplexFor ?_ (fun z w => (hpq z).isInvertible h.isComplexFor w)
      (fun z => by
        rw [besidePath_one]
        exact h.isComplexFor.conjugateTerm_linearTerm _)
      (h.isPathRatio (p := ⟨(x, p 0), hx⟩) (p' := ⟨(x', p 1), hx'⟩) (q := ⟨(y, q 0), hy⟩)
        (q' := ⟨(y', q 1), hy'⟩) (hpq 0) (hpq 1))
  · rw [← mul_one (E _ _), ← h.mul_self ⟨(x', p 1), hx'⟩ ⟨(y', q 1), hy'⟩, ← mul_assoc, h2, one_mul]
  · have h3 (a : unitInterval → ℝ) (ha : Continuous a) :
        Continuous fun x : unitInterval × unitInterval => projIcc 0 1 zero_le_one (a x.2) :=
      continuous_projIcc.comp (ha.comp continuous_snd)
    have h4 := h3 (fun z => 2 * z) (by fun_prop)
    have h5 := continuous_termSum (hp.comp (continuous_fst.prodMk h4))
      (hq.comp (continuous_fst.prodMk h4))
    exact h5.lineMap ((continuous_conjugateTerm J C).comp h5)
      ((continuous_subtype_val.comp (h3 (fun z => 2 * z - 1) (by fun_prop))).div_const 2)

/-- **Paths of limits which are joined.**  If the signs do not jump while the beginnings move, then
the signs of pairs are equal. -/
theorem ArePairSigns.eq_of_arePartnerPaths (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E) {x x' : 𝓛}
    {p : unitInterval → unitInterval → H →L[ℝ] H} (hp : Continuous p.uncurry) (h₀ : p 0 0 = β x)
    (h₁ : p 1 0 = β x') {q : LimitPath β'} (hpq : ∀ z, ArePartnerPaths R R' J C (p z) q.1.2)
    (hτ : IsStaticSign σ R (fun z => p z 0) (τ₀ x x')) :
    E ⟨(x, p 0), h₀⟩ q = E ⟨(x', p 1), h₁⟩ q :=
  h.apply_eq_apply hp (q := fun _ => q.1.2) ((hpq 0).continuous_snd.comp continuous_snd) h₀ h₁ q.2
    q.2 hpq hτ (q.2 ▸ h.isGreenLine_right.isStaticSign_const q.1.1)

/-- **A path in front of another one.**  If the signs do not jump along the first path, then the
signs of pairs are those of the second one. -/
theorem ArePairSigns.eq_of_isStaticSign (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E) {x x' : 𝓛}
    {b : H →L[ℝ] H} {γ : Path (β x) (β x')} {δ : Path (β x') b} {q : LimitPath β'}
    (hγ : IsStaticSign σ R γ (τ₀ x x'))
    (hi : ∀ z, (greenOperator R (.const ℝ (γ z))).IsInvertible)
    (hδ : ArePartnerPaths R R' J C δ q.1.2) :
    E ⟨(x, γ.trans δ), (γ.trans δ).source⟩ q = E ⟨(x', δ), δ.source⟩ q :=
  h.eq_of_mul_eq_one (IsPathRatio.eq_one_of_isStaticSign hσ h.isGreenLine.isGreen h.isComplexFor hi
    hδ (h.isStaticSign hγ hi q) (h.isPathRatio (p := ⟨(x, γ.trans δ), (γ.trans δ).source⟩)
      (p' := ⟨(x', δ), δ.source⟩) (hδ.trans hi) hδ))

end Pairs

end FurtherProofs.InstantonKnot
