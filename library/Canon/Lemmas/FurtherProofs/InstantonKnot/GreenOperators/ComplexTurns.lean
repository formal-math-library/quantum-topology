/-
Turns of one summand and the signs of pairs of limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedPartners

/-!
# Signs of pairs if one summand turns

Two operators stand beside each other, and beside a partner.  A map of the values of the second
operator carries a path of limits to another one.  It commutes with the complex structure where it
is not the identity, so both paths have the same signs beside the partner.

## Main definitions

* `FurtherProofs.InstantonKnot.IsComplexTurn`: isometries which commute with a complex structure.
* `FurtherProofs.InstantonKnot.ActsAs`: two complex structures agree where a map is not the
  identity.

## Main result

* `FurtherProofs.InstantonKnot.ArePairSigns.eq_of_isComplexTurn`: **these signs are equal.**
-/

open ContinuousLinearMap MeasureTheory WithLp

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Turns

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {𝓛 : Type*}

/-- The isometry `g` of the values of operators over a line, with the term `c`, carries the limits
`x` and `y` to `x'` and `y'`, and it keeps the signs `τ`.  It commutes with the complex structure
`I`.  The signs from `y` to `y'` are complex ones. -/
structure IsComplexTurn (R : PathOperator H) (σ : ℝ) (β : 𝓛 → H →L[ℝ] H)
    (τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)) (g c I C : H →L[ℝ] H)
    (x x' y y' : 𝓛) : Prop where
  isTurn : IsTurn R (.const ℝ g) (.const ℝ c)
  norm_apply (v : H) : ‖g v‖ = ‖v‖
  comp_left : g ∘L β x = c + β x' ∘L g
  comp_right : g ∘L β y = c + β y' ∘L g
  keepsGreenSigns : KeepsGreenSigns σ R g c (β x) (β y) (τ x y) (τ x' y')
  isComplexFor : IsComplexFor R I C
  norm_complex (v : H) : ‖I v‖ = ‖v‖
  comp_complex : I ∘L g = g ∘L I
  conjugateTerm_eq : conjugateTerm I C (β y) = β y
  conjugateTerm_eq' : conjugateTerm I C (β y') = β y'
  isMultiple_complexSigns : IsMultiple 1 (greenHull σ R (β y) (β y'))
    (complexSigns (onUnknowns R I C) (I.compLpL 2 volume)) (τ y y')

end Turns

variable {H₁ H₂ H' : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H'] {R₁ : PathOperator H₁} {R₂ : PathOperator H₂}
  {R' : PathOperator H'} {σ : ℝ} {hσ : σ * σ = 1} {𝓛 𝓜 : Type*} {β₁ : 𝓛 → H₁ →L[ℝ] H₁}
  {β₂ : 𝓛 → H₂ →L[ℝ] H₂} {β' : 𝓜 → H' →L[ℝ] H'}
  {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
  {υ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₂) (SquarePaths H₂)}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (WithLp 2 (H₁ × H₂)))
    (SquarePaths (WithLp 2 (H₁ × H₂)))}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
  {τ : 𝓛 × 𝓜 → 𝓛 × 𝓜 → BorderFunction (SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × H')))
    (SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × H')))}
  {J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')}
  {E : LimitPath (fun s => termSum (β₁ s) (β₂ s)) → LimitPath β' → ℤ} {x x' y y' : 𝓛}
  {g v I C₂ : H₂ →L[ℝ] H₂}

omit [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H'] in
/-- The complex structure `J` is the complex structure `I` on those values of the second operator
which the map `g` moves. -/
structure ActsAs (J : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H'))
    (I g : H₂ →L[ℝ] H₂) : Prop where
  comp_inclusion : J ∘L (lpInl (WithLp 2 (H₁ × H₂)) H' ∘L lpInr H₁ H₂) ∘L (g - .id ℝ H₂) =
    (lpInl (WithLp 2 (H₁ × H₂)) H' ∘L lpInr H₁ H₂) ∘L I ∘L (g - .id ℝ H₂)
  comp_projection : (g - .id ℝ H₂) ∘L (sndL 2 ℝ H₁ H₂ ∘L fstL 2 ℝ _ H') ∘L J =
    (g - .id ℝ H₂) ∘L I ∘L sndL 2 ℝ H₁ H₂ ∘L fstL 2 ℝ _ H'

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Signs of direct sums for other labels. -/
private theorem AreSumsOfSigns.comp {𝓛' : Type*} (h : AreSumsOfSigns R₁ R₂ σ β₁ β₂ σ₁ υ τ₀)
    (f : 𝓛' → 𝓛) : AreSumsOfSigns R₁ R₂ σ (fun s => β₁ (f s)) (fun s => β₂ (f s))
      (fun s t => σ₁ (f s) (f t)) (fun s t => υ (f s) (f t)) fun s t => τ₀ (f s) (f t) :=
  h.elim fun e ⟨d, he, hd, h⟩ => ⟨fun s t => e (f s) (f t), fun s => d (f s), fun _ _ => he _ _,
    fun _ _ => hd _ _, h⟩

omit [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H'] in
/-- The complex structure `J` commutes with the turn. -/
private theorem ActsAs.comp_termSum_termSum (h : ActsAs J I g) (hIg : I ∘L g = g ∘L I) :
    J ∘L termSum (termSum (.id ℝ H₁) g) (.id ℝ H') =
      termSum (termSum (.id ℝ H₁) g) (.id ℝ H') ∘L J := by
  have h1 : termSum (termSum (.id ℝ H₁) g) (.id ℝ H') = .id ℝ _ +
      (lpInl (WithLp 2 (H₁ × H₂)) H' ∘L lpInr H₁ H₂) ∘L (g - .id ℝ H₂) ∘L
        sndL 2 ℝ H₁ H₂ ∘L fstL 2 ℝ _ H' :=
    ContinuousLinearMap.ext fun x => ofLp_injective 2 (Prod.ext (ofLp_injective 2 (Prod.ext
      (add_zero _).symm (add_sub_cancel _ _).symm)) (add_zero _).symm)
  have h2 : I ∘L (g - .id ℝ H₂) = (g - .id ℝ H₂) ∘L I := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, hIg]
    rfl
  ext1 x
  have h3 := DFunLike.congr_fun h.comp_inclusion (sndL 2 ℝ H₁ H₂ (fstL 2 ℝ _ H' x))
  have h4 := DFunLike.congr_fun h.comp_projection x
  have h5 := DFunLike.congr_fun h2 (sndL 2 ℝ H₁ H₂ (fstL 2 ℝ _ H' x))
  simp only [ContinuousLinearMap.comp_apply] at h3 h4 h5
  rw [h1]
  simp only [ContinuousLinearMap.comp_apply, add_apply, id_apply, map_add]
  rw [h3, h4, h5]

/-- **The signs of pairs do not change if one summand turns**, provided that the signs of this
summand are complex for some limits `y` and `y'`. -/
theorem ArePairSigns.eq_of_isComplexTurn (h : ArePairSigns hσ (greenSum R₁ R₂) R' J C
      (fun s => termSum (β₁ s) (β₂ s)) β' τ₀ τ' τ E)
    (h₁ : IsGreenLine hσ R₁ β₁ σ₁) (h₂ : IsGreenLine hσ R₂ β₂ υ)
    (h₀ : AreSumsOfSigns R₁ R₂ σ β₁ β₂ σ₁ υ τ₀)
    (hR : Function.Injective (greenSum (greenSum R₁ R₂) R'))
    (hRd : DenseRange (greenSum (greenSum R₁ R₂) R'))
    (hg : IsComplexTurn R₂ σ β₂ υ g v I C₂ x x' y y') (hJ : ActsAs J I g)
    (hx : β₁ x' = β₁ x) (hy : β₁ y' = β₁ y) (hσxy : σ₁ x' y' = σ₁ x y) (hσy : σ₁ y y' = σ₁ y y)
    {p p' : unitInterval → WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)}
    (hp : p 0 = termSum (β₁ x) (β₂ x)) (hp' : p' 0 = termSum (β₁ x') (β₂ x'))
    (hpp' : ∀ z, termSum (.id ℝ H₁) g ∘L p z = termSum 0 v + p' z ∘L termSum (.id ℝ H₁) g)
    {q : LimitPath β'} (hq : ArePartnerPaths (greenSum R₁ R₂) R' J C p q.1.2) :
    E ⟨(x', p'), hp'⟩ q = E ⟨(x, p), hp⟩ q := by
  let 𝓟 := LimitPath fun s => termSum (β₁ s) (β₂ s)
  have h1 : (fun q : LimitPath β' => q.1.2 0) = fun q => β' q.1.1 := funext fun q => q.2
  have h2 : (fun s : 𝓟 × LimitPath β' => s.2.1.2 0) = fun s => β' s.2.1.1 := funext fun s => s.2.2
  have h3 : (fun s : 𝓟 × LimitPath β' => termSum (termSum (β₁ s.1.1.1) (β₂ s.1.1.1))
      (s.2.1.2 0)) = fun s => termSum (termSum (β₁ s.1.1.1) (β₂ s.1.1.1)) (β' s.2.1.1) :=
    funext fun s => by rw [s.2.2]
  -- constant paths of the limits `y` and `y'`
  let Y (y : 𝓛) : 𝓟 := ⟨(y, fun _ => termSum (β₁ y) (β₂ y)), rfl⟩
  have h4 := h.areSumsOfSigns.comp fun s : 𝓟 × LimitPath β' => (s.1.1.1, s.2.1.1)
  exact (h₂.comp fun p : 𝓟 => p.1.1).eq_of_turned_pairs (h₁.comp fun p : 𝓟 => p.1.1)
    (p := fun p : 𝓟 => p.1.2) (q := fun q : LimitPath β' => q.1.2) (x := ⟨(x, p), hp⟩)
    (x' := ⟨(x', p'), hp'⟩) (y := Y y) (y' := Y y') (h.isGreenLine_left.comp fun p : 𝓟 => p.1.1)
    (h1.symm ▸ h.isGreenLine_right.comp fun q : LimitPath β' => q.1.1)
    (h3.symm ▸ h.isGreenLine.comp fun s : 𝓟 × LimitPath β' => (s.1.1.1, s.2.1.1))
    (h₀.comp fun p : 𝓟 => p.1.1) (h2.symm ▸ h4) hR hRd h.isComplexFor hg.isTurn hg.isComplexFor
    hg.comp_complex hJ.comp_inclusion hJ.comp_projection (fun p => p.2) hx hg.comp_left hpp' hy
    hg.comp_right hg.conjugateTerm_eq hg.conjugateTerm_eq' hg.isMultiple_complexSigns hσxy hσy
    hg.keepsGreenSigns hq
    (hq.turned ((isTurn_id R₁).sum hg.isTurn) hR h.isComplexFor
      (hJ.comp_termSum_termSum hg.comp_complex) hpp') h.mul_self fun hs ht => h.isPathRatio hs ht

end FurtherProofs.InstantonKnot
