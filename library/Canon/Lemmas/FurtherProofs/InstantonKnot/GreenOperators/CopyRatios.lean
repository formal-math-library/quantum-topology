/-
Signs of pairs of coupled ends, seen from the limit zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopyLegs
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TotalLines
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Signs of pairs of coupled ends

Operators on a strip stand beside operators like adjoint ones, and two such copies become complex
linear beside each other.  Their signs are products of numbers of pairs of limits.  Seen from the
limit zero, such a number compares the signs of both copies with complex ones.

## Main result

* `FurtherProofs.InstantonKnot.AreLinearSigns.exists_isCopiesRatio`: **the signs of pairs**
  compare the signs of both copies with complex ones.
-/

open ContinuousLinearMap

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H S H' S' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
  [CompleteSpace S'] {σ : ℝ} {hσ : σ * σ = 1} {𝓛 𝓜 𝓛' 𝓜' : Type*} {R : PathOperator H}
  {g : PathOperator S} {R' : PathOperator H'} {g' : PathOperator S'} {b : 𝓛 → H →L[ℝ] H}
  {β : 𝓜 → S →L[ℝ] S} {b' : 𝓛' → H' →L[ℝ] H'} {β' : 𝓜' → S' →L[ℝ] S'}
  {υ : Option 𝓛 → Option 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {ρ : 𝓜 → 𝓜 → BorderFunction (SquarePaths S) (SquarePaths S)}
  {υ' : Option 𝓛' → Option 𝓛' → BorderFunction (SquarePaths H') (SquarePaths H')}
  {ρ' : 𝓜' → 𝓜' → BorderFunction (SquarePaths S') (SquarePaths S')} {t : 𝓜} {t' : 𝓜'}

/-- **Signs of operators beside operators like adjoint ones**, with one more limit. -/
private theorem exists_areAdjointSums_option
    (hυ : IsGreenLine hσ R (fun l : Option 𝓛 => l.elim 0 b) υ) (hρ : IsGreenLine hσ g β ρ)
    (ht : β t = 0) :
    ∃ τ, IsGreenLine hσ (greenSum R (adjoint g))
        (fun l : Option (𝓛 × 𝓜) => l.elim 0 fun l => termSum (b l.1) (adjoint (β l.2))) τ ∧
      AreAdjointSums hσ R g (fun l : 𝓛 × 𝓜 => b l.1) (fun l => β l.2)
        (fun l m => υ (some l.1) (some m.1)) (fun l m => ρ l.2 m.2)
          (fun l m => τ (some l) (some m)) ∧
      ∀ l : 𝓛 × 𝓜, IsAdjointSum σ R g 0 (b l.1) 0 (β l.2) (υ none (some l.1)) (ρ t l.2)
        (τ none (some l)) := by
  by_contra hG
  obtain ⟨τ, hτ, h1⟩ := (hυ.comp (Option.map Prod.fst)).exists_areAdjointSums
    (hρ.comp fun l : Option (𝓛 × 𝓜) => l.elim t Prod.snd) none
  have h2 : (fun l : Option (𝓛 × 𝓜) => termSum ((l.map Prod.fst).elim 0 b)
      (adjoint (β (l.elim t Prod.snd)))) =
        fun l => l.elim 0 fun l => termSum (b l.1) (adjoint (β l.2)) := by
    refine funext (Option.forall.2 ⟨?_, fun _ => rfl⟩)
    change termSum 0 (adjoint (β t)) = 0
    rw [ht, map_zero]
    rfl
  refine hG ⟨τ, h2 ▸ hτ.isGreenLine, ⟨(hυ.comp some).comp Prod.fst, hρ.comp Prod.snd,
    hτ.isGreenLine.comp some, fun {s t} hst => hτ.isAdjointSum (s := some s) (t := some t) hst⟩,
      fun l => ?_⟩
  have h3 := h1 (some l)
  change IsAdjointSum σ R g 0 (b l.1) (β t) (β l.2) _ _ _ at h3
  rwa [ht] at h3

/-- **The signs of pairs of coupled ends**, seen from the limit zero, compare the signs of both
copies with complex ones, up to a common sign `e`. -/
theorem AreLinearSigns.exists_isCopiesRatio {J C f}
    (hf : AreLinearSigns hσ (copiesGreen R (adjoint g) R' (adjoint g')) J C 0 f)
    (hJ : IsComplexFor (copiesGreen R (adjoint g) R' (adjoint g')) J C)
    (hυ : IsGreenLine hσ R (fun l : Option 𝓛 => l.elim 0 b) υ) (hρ : IsGreenLine hσ g β ρ)
    (hυ' : IsGreenLine hσ R' (fun l : Option 𝓛' => l.elim 0 b') υ') (hρ' : IsGreenLine hσ g' β' ρ')
    (ht : β t = 0) (ht' : β' t' = 0) {e : ℤ} (he : e * e = 1) :
    ∃ τ₀ τ₀' τ E,
      AreAdjointSums hσ R g (fun l : 𝓛 × 𝓜 => b l.1) (fun l => β l.2)
        (fun l m => υ (some l.1) (some m.1)) (fun l m => ρ l.2 m.2) τ₀ ∧
      AreAdjointSums hσ R' g' (fun l : 𝓛' × 𝓜' => b' l.1) (fun l => β' l.2)
        (fun l m => υ' (some l.1) (some m.1)) (fun l m => ρ' l.2 m.2) τ₀' ∧
      ArePairSigns hσ (greenSum R (adjoint g)) (greenSum R' (adjoint g')) J C
        (fun l : 𝓛 × 𝓜 => termSum (b l.1) (adjoint (β l.2)))
        (fun l : 𝓛' × 𝓜' => termSum (b' l.1) (adjoint (β' l.2))) τ₀ τ₀' τ E ∧
      ∀ p p', ArePartnerPaths (greenSum R (adjoint g)) (greenSum R' (adjoint g')) J C
        p.1.2 p'.1.2 → ∀ ς ς', IsMultiple 1 (greenHull σ g 0 (β p.1.1.2)) (ρ t p.1.1.2) ς →
          IsMultiple 1 (greenHull σ g' 0 (β' p'.1.1.2)) (ρ' t' p'.1.1.2) ς' →
            IsCopiesRatio σ R g R' g' (b p.1.1.1) (β p.1.1.2) (b' p'.1.1.1) (β' p'.1.1.2)
              (υ none p.1.1.1) ς (υ' none p'.1.1.1) ς' (f (besidePath J C p.1.2 p'.1.2))
                (e * E p p') := by
  obtain ⟨ω, hω, h1, h2⟩ := exists_areAdjointSums_option hυ hρ ht
  obtain ⟨ω', hω', h1', h2'⟩ := exists_areAdjointSums_option hυ' hρ' ht'
  obtain ⟨τ, F, hF, h3⟩ := hf.exists_arePairSigns hJ hω hω'
  refine ⟨_, _, τ, fun p p' => e * F p p', h1, h1', { hF with
    mul_self := fun p p' => by rw [mul_mul_mul_comm, he, one_mul, hF.mul_self]
    isPathRatio := fun {p q p' q'} hp hq => by
      rw [mul_mul_mul_comm, he, one_mul]
      exact hF.isPathRatio hp hq }, fun p p' hp ς ς' hς hς' => ?_⟩
  refine ⟨ω none (some p.1.1), ω' none (some p'.1.1), fun _ _ _ _ _ _ _ _ S₂ _ h m₁ i₁ m₂ i₂ => ?_,
    fun _ _ _ _ _ _ _ _ S₂ _ h m₁ i₁ m₂ i₂ => ?_, fun _ _ _ _ _ _ m m' i i' => ?_⟩
  · rw [hς S₂ m₂ i₂, one_mul]
    exact h2 p.1.1 h m₁ i₁ m₂ i₂
  · rw [hς' S₂ m₂ i₂, one_mul]
    exact h2' p'.1.1 h m₁ i₁ m₂ i₂
  · rw [← mul_assoc e, he, one_mul]
    exact h3 hp m m' i i'

end FurtherProofs.InstantonKnot
