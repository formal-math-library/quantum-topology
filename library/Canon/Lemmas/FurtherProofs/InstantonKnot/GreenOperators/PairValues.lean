/-
The signs of pairs of limits, seen from one pair of limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairPotentials
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairSigns

/-!
# The values of the signs of pairs

The signs of pairs of limits are determined up to one common sign. Seen from one pair of limits, they
are the ratios of coherent signs to signs which agree with the complex ones.

## Main result

* `FurtherProofs.InstantonKnot.ArePairSigns.exists_isMultiple`: **the signs of pairs as ratios.**
-/

open MeasureTheory Set

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {𝓛 𝓜 : Type*} {σ : ℝ}
  {hσ : σ * σ = 1} {R : PathOperator H} {R' : PathOperator H'}
  {J C r : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} {β : 𝓛 → H →L[ℝ] H} {β' : 𝓜 → H' →L[ℝ] H'}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
  {τ : 𝓛 × 𝓜 → 𝓛 × 𝓜 → BorderFunction (SquarePaths (WithLp 2 (H × H')))
    (SquarePaths (WithLp 2 (H × H')))} {E : LimitPath β → LimitPath β' → ℤ}

/-- **The signs of pairs as ratios.** Seen from the pair of limits `r`, the coherent signs of a pair
are its sign times signs `f` which agree with the complex ones, up to one common sign. -/
theorem ArePairSigns.exists_isMultiple (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E)
    {f : (unitInterval → WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')) →
      BorderFunction (SquarePaths (WithLp 2 (H × H'))) (SquarePaths (WithLp 2 (H × H')))}
    (hf : AreLinearSigns hσ (greenSum R R') J C r f) {i : 𝓛} {j : 𝓜}
    (hr : termSum (β i) (β' j) = r) : ∃ c : ℤ, c * c = 1 ∧
      ∀ {p : LimitPath β} {q : LimitPath β'}, ArePartnerPaths R R' J C p.1.2 q.1.2 →
        IsMultiple (c * E p q) (greenHull σ (greenSum R R') r (termSum (β p.1.1) (β' q.1.1)))
          (τ (i, j) (p.1.1, q.1.1)) (f (besidePath J C p.1.2 q.1.2)) := by
  obtain ⟨d, d', hd, hd', hs⟩ := h.areSumsOfSigns
  have h1 : (fun p : LimitPath β => p.1.2 0) = fun p => β p.1.1 := funext fun p => p.2
  have h2 : (fun q : LimitPath β' => q.1.2 0) = fun q => β' q.1.1 := funext fun q => q.2
  have h3 : (fun s : LimitPath β × LimitPath β' => termSum (s.1.1.2 0) (s.2.1.2 0)) =
      fun s => termSum (β s.1.1.1) (β' s.2.1.1) := funext fun s => by rw [s.1.2, s.2.2]
  obtain ⟨F, hF, h4, h5, -⟩ := hf.exists_potential (p := fun p : LimitPath β => p.1.2)
    (q := fun q : LimitPath β' => q.1.2) (τ₀ := fun p p' => τ₀ p.1.1 p'.1.1)
    (τ' := fun q q' => τ' q.1.1 q'.1.1) (τ := fun s t => τ (s.1.1.1, s.2.1.1) (t.1.1.1, t.2.1.1))
    (h1.symm ▸ h.isGreenLine_left.comp fun p : LimitPath β => p.1.1)
    (h2.symm ▸ h.isGreenLine_right.comp fun q : LimitPath β' => q.1.1)
    (h3.symm ▸ h.isGreenLine.comp fun s : LimitPath β × LimitPath β' => (s.1.1.1, s.2.1.1))
    (fun {s t k l m n S T} e₁ e₂ m₁ m₂ i₁ i₂ => by
      rw [s.1.2, t.1.2] at m₁
      rw [s.2.2, t.2.2] at m₂
      have h5 := hs (s := (s.1.1.1, s.2.1.1)) (t := (t.1.1.1, t.2.1.1)) m₁ m₂ i₁ i₂
      have h6 := (hd (s.1.1.1, s.2.1.1) (t.1.1.1, t.2.1.1) m₁ i₁).symm
      rw [ZMod.natCast_eq_zero_iff_even.2 e₁] at h6
      dsimp only at h5
      rw [h6, mul_zero, ZMod.val_zero, pow_zero, one_mul, (e₂.mul_left _).neg_one_pow,
        one_mul] at h5
      exact h5) h.isComplexFor (o := (⟨(i, fun _ => β i), rfl⟩, ⟨(j, fun _ => β' j), rfl⟩)) hr
  by_cases h6 : ∃ (p : LimitPath β) (q : LimitPath β'), ArePartnerPaths R R' J C p.1.2 q.1.2
  · obtain ⟨p₀, q₀, h0⟩ := h6
    have h7 := h.mul_self p₀ q₀
    have h8 := hF p₀ q₀
    refine ⟨F p₀ q₀ * E p₀ q₀, by linear_combination E p₀ q₀ * E p₀ q₀ * h8 + h7, fun {p q} hp => ?_⟩
    have h9 : E p₀ q₀ * E p q = F p₀ q₀ * F p q := (h.isPathRatio h0 hp).eq (h5 h0 hp)
    have h10 := h4 hp
    rw [p.2, q.2] at h10
    convert h10 using 1
    linear_combination F p₀ q₀ * h9 + F p q * h8
  · exact ⟨1, one_mul 1, fun {p q} hp => absurd ⟨p, q, hp⟩ h6⟩

end FurtherProofs.InstantonKnot
