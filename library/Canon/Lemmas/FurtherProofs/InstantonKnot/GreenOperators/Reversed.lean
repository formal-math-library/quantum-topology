/-
Coherent signs of operators over a line which is read backwards.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Translations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherOrder

/-!
# A line which is read backwards

If a line is read backwards, the two limits of an operator `1 + b R` change their places, and so do
the two pieces of a path which is cut. Up to translations of the time the place of the cut is the
same. So coherent signs stay coherent, up to signs which depend on the parities of the limits.

## Main result

* `FurtherProofs.InstantonKnot.IsGreenLine.exists_reversed`: **coherent signs** of operators over
  a line which is read backwards.
-/

open Set Filter
open scoped BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {R : SquarePaths H →L[ℝ] SquarePaths H} {σ σ' : ℝ} {β₀ β₁ : H →L[ℝ] H}

/-- If a line is read backwards, the limits change their places. -/
theorem greenHull_neg (hσσ' : σ' = -σ) : greenHull σ' R β₀ β₁ = greenHull σ R β₁ β₀ := by
  have h1 (b : ℝ →ᵇ H →L[ℝ] H) (t : ℝ) : b (σ' * -t) = b (σ * t) := by rw [hσσ', neg_mul_neg]
  have h2 (b : ℝ →ᵇ H →L[ℝ] H) (t : ℝ) : b (σ * -t) = b (σ' * t) := by
    rw [hσσ', neg_mul, mul_neg]
  refine congrArg hull (ext fun K => exists_congr fun b => ⟨fun ⟨h₀, h₁, hK⟩ => ⟨?_, ?_, hK⟩,
    fun ⟨h₀, h₁, hK⟩ => ⟨?_, ?_, hK⟩⟩)
  · exact (h₁.comp tendsto_neg_atBot_atTop).congr (h1 b)
  · exact (h₀.comp tendsto_neg_atTop_atBot).congr (h1 b)
  · exact (h₁.comp tendsto_neg_atBot_atTop).congr (h2 b)
  · exact (h₀.comp tendsto_neg_atTop_atBot).congr (h2 b)

variable [CompleteSpace H] {hσ : σ * σ = 1} {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- The signs of the limits cancel the sign of the order of the pieces. -/
private theorem neg_one_pow_mul_eq_one (r s t : ZMod 2) : (-1 : ℤ) ^ (t * (r + t)).val *
    ((-1) ^ (s * (r + s)).val * (-1) ^ (t * (s + t)).val) *
      ((-1) ^ ((t + s) * (s + r)).val * 1) = 1 := by
  revert r s t
  decide

/-- **Coherent signs of operators over a line which is read backwards.** -/
theorem IsGreenLine.exists_reversed (h : IsGreenLine hσ R β τ) {d : 𝓛 → ZMod 2}
    (hd : ∀ s t, HasParity (greenHull σ R (β s) (β t)) (d s + d t)) {hσ' : σ' * σ' = 1}
    (hσσ' : σ' = -σ) : ∃ τ', IsGreenLine hσ' R β τ' ∧ ∀ {s t p q}
      {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)},
      corner S ∈ greenHull σ R (β t) (β s) → S.IsInvertible →
        τ' s t S = (-1) ^ (d t * (d s + d t)).val * τ t s S := by
  refine ⟨fun s t => ⟨fun S => (-1) ^ (d t * (d s + d t)).val * τ t s S⟩,
    ⟨h.isGreen, h.isInvertible, ?_⟩, fun _ _ => rfl⟩
  have hm (s t : 𝓛) : IsMultiple ((-1) ^ (d t * (d s + d t)).val) (greenHull σ R (β t) (β s))
      (τ t s) ⟨fun S => (-1) ^ (d t * (d s + d t)).val * τ t s S⟩ := fun _ _ _ _ _ => rfl
  have hg (r s t : 𝓛) (a : Ioi (0 : ℝ)) : IsGlueing atTop (timePieces hσ' a)
      (greenHull σ R (β t) (β r)) (greenHull σ R (β s) (β r)) (greenHull σ R (β t) (β s)) := by
    have h1 := (h.isGreen.isGlueing hσ' a (h.isInvertible r) (h.isInvertible s)
      (h.isInvertible t)).hull
    change IsGlueing atTop _ (greenHull σ' R _ _) (greenHull σ' R _ _) (greenHull σ' R _ _) at h1
    rwa [greenHull_neg hσσ', greenHull_neg hσσ', greenHull_neg hσσ'] at h1
  simp only [greenHull_neg hσσ']
  refine ⟨fun r s t => .of_forall (hg r s t), fun s t => (h.isSignedLine.orients t s).of_isMultiple
    (hm s t) (neg_one_pow_mul_self _), fun r s t => ?_⟩
  filter_upwards [h.isSignedLine.isGlueing t s r, h.isSignedLine.multiplies t s r] with a h1 h2
  have h3 := (h1.multiplies_swap (h.isSignedLine.orients t r) (hd t s) (hd s r) h2).of_areMoved
    h1.swap.isExhausting (areMoved_swap_timePieces hσ hσ' hσσ' a) (h.areKept t r) (h.areKept s r)
      (h.areKept t s)
  have h4 := (hg r s t a).multiplies_of_isMultiple h3 (hm r t) (hm r s) (hm s t)
    (neg_one_pow_mul_self _) (neg_one_pow_mul_self _)
  rwa [neg_one_pow_mul_eq_one] at h4

end FurtherProofs.InstantonKnot
