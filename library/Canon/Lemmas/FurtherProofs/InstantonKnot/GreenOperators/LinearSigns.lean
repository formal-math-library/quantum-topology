/-
Signs of operators over a line which agree with complex signs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ExchangedCopies
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PathRatios
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SummandChanges

/-!
# Signs which agree with the complex signs

Operators `1 + b R` lead from a limit `r` to limits which can be moved to complex linear ones.
Their signs can be chosen such that they agree with the complex signs, and they are unique up to one
common sign.

## Main definitions

* `FurtherProofs.InstantonKnot.IsLinearPath R J C p`: the limits `p` lead to a complex linear one.
* `FurtherProofs.InstantonKnot.AreLinearSigns hσ R J C r f`: signs which agree with the complex
  signs.

## Main results

* `FurtherProofs.InstantonKnot.IsGreen.exists_areLinearSigns`: these signs exist.
* `FurtherProofs.InstantonKnot.AreLinearSigns.mul_eq`: **complex signs and coherent ones.**
* `FurtherProofs.InstantonKnot.AreLinearSigns.congr`: isomorphisms carry them back.
-/

open Filter MeasureTheory Set Topology
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The path `p` of limits leads to a complex linear one, and all static operators with these limits
are invertible. -/
structure IsLinearPath (R : PathOperator H) (J C : H →L[ℝ] H) (p : unitInterval → H →L[ℝ] H) :
    Prop where
  continuous : Continuous p
  isInvertible (z : unitInterval) : (greenOperator R (.const ℝ (p z))).IsInvertible
  conjugateTerm_one : conjugateTerm J C (p 1) = p 1

/-- The signs `f p` of the operators with the limits `r` and `p 0`, for paths `p` to complex linear
limits, agree with the complex signs. -/
structure AreLinearSigns {σ : ℝ} (hσ : σ * σ = 1) (R : PathOperator H) (J C r : H →L[ℝ] H)
    (f : (unitInterval → H →L[ℝ] H) → BorderFunction (SquarePaths H) (SquarePaths H)) : Prop where
  orients {p : unitInterval → H →L[ℝ] H} (hp : IsLinearPath R J C p) :
    Orients (greenHull σ R r (p 0)) (f p)
  multiplies {p p' : unitInterval → H →L[ℝ] H}
    {η : BorderFunction (SquarePaths H) (SquarePaths H)} {c : ℤ} (hp : IsLinearPath R J C p)
    (hp' : IsLinearPath R J C p') (h : IsPathRatio σ R J C p p' η c) :
    ∀ᶠ a : Ioi (0 : ℝ) in atTop, Multiplies atTop (timePieces hσ a) c (greenHull σ R r (p' 0))
      (f p') (greenHull σ R r (p 0)) (f p) (greenHull σ R (p 0) (p' 0)) η

section Single

variable [CompleteSpace H] {σ : ℝ} {hσ : σ * σ = 1} {R : PathOperator H} {J C r : H →L[ℝ] H}

/-- The ratio of coherent signs and complex ones is a sign, and it determines the signs. -/
private theorem IsPathRatio.isMultiple {p₀ p₁ : unitInterval → H →L[ℝ] H}
    {τ τ' : BorderFunction (SquarePaths H) (SquarePaths H)} {c c' : ℤ}
    (h : IsPathRatio σ R J C p₀ p₁ τ c) (h' : IsPathRatio σ R J C p₀ p₁ τ' c') :
    c * c = 1 ∧ IsMultiple (c * c') (greenHull σ R (p₀ 0) (p₁ 0)) τ τ' := by
  obtain ⟨D, ς, h1, h2, h3⟩ := h
  obtain ⟨D', ς', h1', h2', h3'⟩ := h'
  have hc : c * c = 1 := by
    obtain ⟨p, q, S, hS, i⟩ := (h1.isOperatorClass 1).exists_isInvertible
    have h4 := (h1.orients 1).mul_self hS i
    rw [h3 S hS i] at h4
    exact Int.isUnit_mul_self (isUnit_of_mul_isUnit_left (IsUnit.of_mul_eq_one _ h4))
  have h4 := h1.isMultiple (h1'.of_isMoving h1.toIsMoving) (z₀ := 1) (c := c * c')
    (fun p q S hS i => by
      rw [h3 S hS i, h3' S hS i]
      linear_combination (-c' * complexSigns (onUnknowns R J C) (J.compLpL 2 volume) S) * hc) 0
  refine ⟨hc, fun p q S hS i => ?_⟩
  have h5 := h4 S hS i
  rwa [h2 S hS i, h2' S hS i, one_mul, one_mul] at h5

/-- **Signs which agree with the complex signs** exist. -/
theorem IsGreen.exists_areLinearSigns (hG : IsGreen R) (hσ : σ * σ = 1)
    (hJC : IsComplexFor R J C) (hr : (greenOperator R (.const ℝ r)).IsInvertible) :
    ∃ f, AreLinearSigns hσ R J C r f := by
  classical
  obtain ⟨τ, hτ⟩ := hG.exists_isGreenLine_of_isInvertible
    (β := fun o : Option {p // IsLinearPath R J C p} => o.elim r fun p => p.1 0) hσ
    (Option.forall.2 ⟨hr, fun p => p.2.isInvertible 0⟩)
  obtain ⟨ρ, hρ, h2⟩ := IsGreenLine.exists_isPathRatio (p := Subtype.val) (hτ.comp some) hJC
    (fun p => p.2.continuous) (fun p => p.2.isInvertible) fun p => p.2.conjugateTerm_one
  let f (p : unitInterval → H →L[ℝ] H) : BorderFunction (SquarePaths H) (SquarePaths H) :=
    if h : IsLinearPath R J C p then ⟨fun S => ρ ⟨p, h⟩ * τ none (some ⟨p, h⟩) S⟩ else ⟨fun _ => 0⟩
  have hf {p : unitInterval → H →L[ℝ] H} (h : IsLinearPath R J C p) :
      IsMultiple (ρ ⟨p, h⟩) (greenHull σ R r (p 0)) (τ none (some ⟨p, h⟩)) (f p) :=
    fun p q S _ _ => by simp only [f, dif_pos h]
  refine ⟨f, fun {p} h => (hτ.isSignedLine.orients none (some ⟨p, h⟩)).of_isMultiple (hf h) (hρ _),
    fun {p p' η c} h h' hc => ?_⟩
  have h3 := ((h2 ⟨p, h⟩ ⟨p', h'⟩).isMultiple hc).2
  have h4 := hρ ⟨p, h⟩
  have h5 := hρ ⟨p', h'⟩
  filter_upwards [hτ.isSignedLine.isGlueing none (some ⟨p, h⟩) (some ⟨p', h'⟩),
    hτ.isSignedLine.multiplies none (some ⟨p, h⟩) (some ⟨p', h'⟩)] with a h6 h7
  have h8 := h6.multiplies_of_isMultiple h7 (hf h') (hf h) h3 h4 ?_
  · have h9 : ρ ⟨p', h'⟩ * (ρ ⟨p, h⟩ * (ρ ⟨p, h⟩ * ρ ⟨p', h'⟩ * c)) * 1 = c := by
      linear_combination (c * ρ ⟨p', h'⟩ * ρ ⟨p', h'⟩) * h4 + c * h5
    rwa [h9] at h8
  · linear_combination (ρ ⟨p', h'⟩ * ρ ⟨p', h'⟩ * c * c) * h4 + (c * c) * h5 + (hc.isMultiple hc).1

variable {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- **Complex signs and coherent ones**: the ratio for two limits, seen from the limit `r`. -/
theorem AreLinearSigns.mul_eq
    {f : (unitInterval → H →L[ℝ] H) → BorderFunction (SquarePaths H) (SquarePaths H)}
    (hf : AreLinearSigns hσ R J C r f) (h : IsGreenLine hσ R β τ) {k i j : 𝓛} (hk : β k = r)
    {p p' : unitInterval → H →L[ℝ] H} (hp : IsLinearPath R J C p) (hp' : IsLinearPath R J C p')
    (hi : β i = p 0) (hj : β j = p' 0) {m n m' n' : ℕ}
    {T : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}
    {T' : SquarePaths H × (Fin m' → ℝ) →L[ℝ] SquarePaths H × (Fin n' → ℝ)}
    (hT : corner T ∈ greenHull σ R r (p 0)) (hTi : T.IsInvertible)
    (hT' : corner T' ∈ greenHull σ R r (p' 0)) (hTi' : T'.IsInvertible) {c : ℤ}
    (hc : IsPathRatio σ R J C p p' (τ i j) c) :
    τ k i T * f p T * (τ k j T' * f p' T') = c := by
  have k1 := h.isSignedLine.orients k i
  have k2 := h.isSignedLine.orients k j
  have k3 := h.isSignedLine.orients i j
  have k4 := h.isSignedLine.isGlueing k i j
  have k5 := h.isSignedLine.multiplies k i j
  simp only [hk, hi, hj] at k1 k2 k3 k4 k5
  obtain ⟨a, k4, k5, k6⟩ := (k4.and (k5.and (hf.multiplies hp hp' hc))).exists
  obtain ⟨a₀, ha₀, e₀⟩ := k1.exists_isMultiple (hf.orients hp) k4.first
  obtain ⟨a₁, -, e₁⟩ := k2.exists_isMultiple (hf.orients hp') k4.whole
  have k7 := k4.multiplies_unique (hf.orients hp) k3
    (k4.multiplies_of_isMultiple k5 e₁ e₀ (.refl _ _) ha₀ (one_mul 1)) k6
  rw [e₀ _ hT hTi, e₁ _ hT' hTi']
  linear_combination k7 + a₀ * a₁ * (τ k j T' * τ k j T' * k1.mul_self hT hTi +
    k2.mul_self hT' hTi')

end Single

section Carried

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {σ : ℝ} {R : PathOperator H} {J C r : H →L[ℝ] H} (A : H ≃L[ℝ] H')

private theorem arrowCongr_conjugateTerm (J C β : H →L[ℝ] H) :
    A.arrowCongr A (conjugateTerm J C β) =
      conjugateTerm (A.arrowCongr A J) (A.arrowCongr A C) (A.arrowCongr A β) :=
  ContinuousLinearMap.ext fun x => by simp [conjugateTerm]

/-- **Static operators** in isomorphic spaces. -/
theorem isInvertible_greenOperator_congr {β : H →L[ℝ] H}
    (h : (greenOperator R (.const ℝ β)).IsInvertible) :
    (greenOperator (operatorEquiv A R) (.const ℝ (A.arrowCongr A β))).IsInvertible := by
  obtain ⟨e, he⟩ := h
  rw [← operatorEquiv_greenOperator A (b := .const ℝ β) fun _ => rfl, ← he]
  exact ⟨((pathEquiv A).symm.trans e).trans (pathEquiv A), rfl⟩

/-- **Complex structures** of isomorphic spaces. -/
theorem IsComplexFor.congr (h : IsComplexFor R J C) :
    IsComplexFor (operatorEquiv A R) (A.arrowCongr A J) (A.arrowCongr A C) where
  comp_self := by
    have h1 (x : H) : J (J x) = -x := DFunLike.congr_fun h.comp_self x
    exact ContinuousLinearMap.ext fun x => by simp [h1]
  comp_comm := by
    have h1 (x : H) : C (J x) = -J (C x) := DFunLike.congr_fun h.comp_comm x
    exact ContinuousLinearMap.ext fun x => by simp [h1]
  comm f := by
    obtain ⟨f, rfl⟩ := (pathEquiv A).surjective f
    have h1 (L : H →L[ℝ] H) (f : SquarePaths H) : (A.arrowCongr A L).compLpL 2 volume
        (pathEquiv A f) = pathEquiv A (L.compLpL 2 volume f) := by
      refine (compLpL_compLpL _ _ f).trans (.trans (congrArg (fun L : H →L[ℝ] H' =>
        L.compLpL 2 volume f) ?_) (compLpL_compLpL _ _ f).symm)
      exact ContinuousLinearMap.ext fun x => congrArg (fun x => A (L x)) (A.symm_apply_apply x)
    rw [h1, operatorEquiv_apply_pathEquiv, operatorEquiv_apply_pathEquiv, h1, h1,
      operatorEquiv_apply_pathEquiv, ← map_sub, h.comm]

/-- **Paths of limits** in isomorphic spaces. -/
theorem IsLinearPath.congr {p : unitInterval → H →L[ℝ] H} (h : IsLinearPath R J C p) :
    IsLinearPath (operatorEquiv A R) (A.arrowCongr A J) (A.arrowCongr A C)
      fun z => A.arrowCongr A (p z) :=
  ⟨(A.arrowCongr A).continuous.comp h.continuous,
    fun z => isInvertible_greenOperator_congr A (h.isInvertible z),
    (arrowCongr_conjugateTerm A _ _ _).symm.trans (congrArg _ h.conjugateTerm_one)⟩

/-- **Isomorphisms of the values** carry signs back. -/
theorem AreLinearSigns.congr [CompleteSpace H] [CompleteSpace H'] {hσ : σ * σ = 1}
    {f : (unitInterval → H' →L[ℝ] H') → BorderFunction (SquarePaths H') (SquarePaths H')}
    (hf : AreLinearSigns hσ (operatorEquiv A R) (A.arrowCongr A J) (A.arrowCongr A C)
      (A.arrowCongr A r) f) (hG : IsGreen R) (hJC : IsComplexFor R J C)
    (hr : (greenOperator R (.const ℝ r)).IsInvertible) :
    AreLinearSigns hσ R J C r fun p =>
      (f fun z => A.arrowCongr A (p z)).carried (pathEquiv A).symm (pathEquiv A).symm := by
  have h1 (β₀ β₁ : H →L[ℝ] H) : carriedClass (pathEquiv A).symm (pathEquiv A).symm
      (greenHull σ (operatorEquiv A R) (A.arrowCongr A β₀) (A.arrowCongr A β₁)) =
        greenHull σ R β₀ β₁ := by
    rw [← carriedClass_greenHull]
    ext T
    exact (congrArg (· ∈ greenHull σ R β₀ β₁) ((operatorEquiv A).symm_apply_apply T)).to_iff
  constructor
  · intro p hp
    have h2 := (hf.orients (hp.congr A)).carried (a := (pathEquiv A).symm) (b := (pathEquiv A).symm)
      ((hG.congr A).isOperatorClass hσ (isInvertible_greenOperator_congr A hr)
        ((hp.congr A).isInvertible 0)).hull
    rwa [h1] at h2
  · intro p p' η c hp hp' h
    filter_upwards [hf.multiplies (hp.congr A) (hp'.congr A)
      (h.congr A hJC hp.conjugateTerm_one hp'.conjugateTerm_one)] with a ha
    have h2 := ha.carried (Q := timePieces hσ a) (a := (pathEquiv A).symm) (b := (pathEquiv A).symm)
      (a₁ := (pathEquiv A).symm) (b₁ := (pathEquiv A).symm) (a₂ := (pathEquiv A).symm)
      (b₂ := (pathEquiv A).symm) (.of_forall fun r => (isCarried_pathEquiv A hσ a r).symm)
    have h3 : (η.carried (pathEquiv A) (pathEquiv A)).carried (pathEquiv A).symm
        (pathEquiv A).symm = η := by
      change (⟨fun S => η (carried (pathEquiv A).symm (pathEquiv A).symm
        (carried (pathEquiv A) (pathEquiv A) S))⟩ : BorderFunction _ _) = η
      simp only [carried_symm_carried]
    rwa [h1, h1, h1, h3] at h2

end Carried

end FurtherProofs.InstantonKnot
