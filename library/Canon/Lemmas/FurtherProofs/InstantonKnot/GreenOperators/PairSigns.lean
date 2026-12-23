/-
Coherent signs of operators over a line in two copies, and the signs of pairs of limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SumTurns

/-!
# Signs of pairs of limits

Two operators over a line stand beside each other, and their limits move along paths until they are
complex linear.  The ratio of coherent signs and complex ones is a product of numbers, which belong
to pairs of paths.

## Main definitions

* `FurtherProofs.InstantonKnot.LimitPath β`: the paths of limits which begin at one of the limits
  `β`.
* `FurtherProofs.InstantonKnot.ArePairSigns`: the signs of pairs of paths.

## Main results

* `FurtherProofs.InstantonKnot.IsGreenLine.exists_arePairSigns`: **there are such signs.**
* `FurtherProofs.InstantonKnot.ArePairSigns.isRatioBeside`: the signs of operators which become
  complex linear beside a static one.
-/

open MeasureTheory Set

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {𝓛 𝓜 : Type*} {σ : ℝ}

/-- The paths of limits which begin at one of the limits `β`. -/
abbrev LimitPath (β : 𝓛 → H →L[ℝ] H) : Type _ :=
  {p : 𝓛 × (unitInterval → H →L[ℝ] H) // p.2 0 = β p.1}

/-- The numbers `E` are the signs of pairs of paths of limits.  The coherent signs `τ` of direct
sums belong to the signs `τ₀` and `τ'` of the summands.  Along two good pairs of paths they become
complex signs, up to the product of the numbers of both pairs. -/
structure ArePairSigns (hσ : σ * σ = 1) (R : PathOperator H) (R' : PathOperator H')
    (J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')) (β : 𝓛 → H →L[ℝ] H) (β' : 𝓜 → H' →L[ℝ] H')
    (τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H))
    (τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H'))
    (τ : 𝓛 × 𝓜 → 𝓛 × 𝓜 → BorderFunction (SquarePaths (WithLp 2 (H × H')))
      (SquarePaths (WithLp 2 (H × H')))) (E : LimitPath β → LimitPath β' → ℤ) : Prop where
  isGreenLine_left : IsGreenLine hσ R β τ₀
  isGreenLine_right : IsGreenLine hσ R' β' τ'
  isGreenLine : IsGreenLine hσ (greenSum R R') (fun s : 𝓛 × 𝓜 => termSum (β s.1) (β' s.2)) τ
  areSumsOfSigns : AreSumsOfSigns R R' σ (fun s : 𝓛 × 𝓜 => β s.1) (fun s => β' s.2)
    (fun s t => τ₀ s.1 t.1) (fun s t => τ' s.2 t.2) τ
  isComplexFor : IsComplexFor (greenSum R R') J C
  mul_self (p : LimitPath β) (q : LimitPath β') : E p q * E p q = 1
  isPathRatio {p p' : LimitPath β} {q q' : LimitPath β'} (h : ArePartnerPaths R R' J C p.1.2 q.1.2)
    (h' : ArePartnerPaths R R' J C p'.1.2 q'.1.2) : IsPathRatio σ (greenSum R R') J C
      (besidePath J C p.1.2 q.1.2) (besidePath J C p'.1.2 q'.1.2)
        (τ (p.1.1, q.1.1) (p'.1.1, q'.1.1)) (E p q * E p' q')

variable {hσ : σ * σ = 1} {R : PathOperator H} {R' : PathOperator H'}
  {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} {β : 𝓛 → H →L[ℝ] H} {β' : 𝓜 → H' →L[ℝ] H'}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}

/-- **There are signs of pairs of limits.** -/
theorem IsGreenLine.exists_arePairSigns (h₀ : IsGreenLine hσ R β τ₀) (h' : IsGreenLine hσ R' β' τ')
    (hJ : IsComplexFor (greenSum R R') J C) : ∃ τ E, ArePairSigns hσ R R' J C β β' τ₀ τ' τ E := by
  obtain ⟨d, hd⟩ := h₀.exists_degree
  obtain ⟨d', hd'⟩ := h'.exists_degree
  obtain ⟨τ, hτ, h7, -⟩ := (h₀.comp (Prod.fst : 𝓛 × 𝓜 → 𝓛)).exists_sum (h'.comp Prod.snd)
    fun s t => hd' s.2 t.2
  have hs : AreSumsOfSigns R R' σ (fun s : 𝓛 × 𝓜 => β s.1) (fun s => β' s.2)
      (fun s t => τ₀ s.1 t.1) (fun s t => τ' s.2 t.2) τ := by
    refine ⟨_, _, fun s t => hd s.1 t.1, fun s t => hd' s.2 t.2, ?_⟩
    intro s t _ _ _ _ _ _ m₁ m₂ i₁ i₂
    have h5 := h7 m₁ m₂ i₁ i₂
    rw [hd s.1 t.1 m₁ i₁] at h5
    exact h5
  have h1 : (fun p : LimitPath β => p.1.2 0) = fun p => β p.1.1 := funext fun p => p.2
  have h2 : (fun q : LimitPath β' => q.1.2 0) = fun q => β' q.1.1 := funext fun q => q.2
  have h3 : (fun s : LimitPath β × LimitPath β' => termSum (s.1.1.2 0) (s.2.1.2 0)) =
      fun s => termSum (β s.1.1.1) (β' s.2.1.1) := funext fun s => by rw [s.1.2, s.2.2]
  obtain ⟨E, hE, h4, -⟩ := IsGreenLine.exists_isRatioBeside (hσ := hσ)
    (p := fun p : LimitPath β => p.1.2) (q := fun q : LimitPath β' => q.1.2)
    (h1.symm ▸ h₀.comp fun p : LimitPath β => p.1.1)
    (h2.symm ▸ h'.comp fun q : LimitPath β' => q.1.1)
    (h3.symm ▸ hτ.comp fun s : LimitPath β × LimitPath β' => (s.1.1.1, s.2.1.1))
    (fun {s t k l m n S T} e₁ e₂ m₁ m₂ i₁ i₂ => by
      obtain ⟨d, d', hd, hd', hs⟩ := hs
      rw [s.1.2, t.1.2] at m₁
      rw [s.2.2, t.2.2] at m₂
      have h5 := hs (s := (s.1.1.1, s.2.1.1)) (t := (t.1.1.1, t.2.1.1)) m₁ m₂ i₁ i₂
      have h6 := (hd (s.1.1.1, s.2.1.1) (t.1.1.1, t.2.1.1) m₁ i₁).symm
      rw [ZMod.natCast_eq_zero_iff_even.2 e₁] at h6
      dsimp only at h5
      rw [h6, mul_zero, ZMod.val_zero, pow_zero, one_mul, (e₂.mul_left _).neg_one_pow,
        one_mul] at h5
      exact h5) hJ
  exact ⟨τ, E, h₀, h', hτ, hs, hJ, hE, h4⟩

/-- **The signs of operators which become complex linear** beside a static one. -/
theorem ArePairSigns.isRatioBeside {τ E} (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E)
    {p p' : LimitPath β} {q : LimitPath β'} (hp : ArePartnerPaths R R' J C p.1.2 q.1.2)
    (hp' : ArePartnerPaths R R' J C p'.1.2 q.1.2) :
    IsRatioBeside σ R R' J C p.1.2 p'.1.2 (q.1.2 1) (τ₀ p.1.1 p'.1.1) (E p q * E p' q) := by
  obtain ⟨d, d', hd, hd', hs⟩ := h.areSumsOfSigns
  have h1 : (fun p : LimitPath β => p.1.2 0) = fun p => β p.1.1 := funext fun p => p.2
  have h2 : (fun q : LimitPath β' => q.1.2 0) = fun q => β' q.1.1 := funext fun q => q.2
  refine IsPathRatio.isRatioBeside (hσ := hσ) (p := fun p : LimitPath β => p.1.2)
    (q := fun q : LimitPath β' => q.1.2) (τ₀ := fun p p' => τ₀ p.1.1 p'.1.1)
    (τ' := fun q q' => τ' q.1.1 q'.1.1) (τ := fun s t => τ (s.1.1.1, s.2.1.1) (t.1.1.1, t.2.1.1))
    (h.isPathRatio hp hp') h.isComplexFor
    (h1.symm ▸ h.isGreenLine_left.comp fun p : LimitPath β => p.1.1)
    (h2.symm ▸ h.isGreenLine_right.comp fun q : LimitPath β' => q.1.1)
    (fun {k l m n S T} e₁ e₂ m₁ m₂ i₁ i₂ => ?_) hp hp'
  rw [p.2, p'.2] at m₁
  rw [q.2] at m₂
  have h5 := hs (s := (p.1.1, q.1.1)) (t := (p'.1.1, q.1.1)) m₁ m₂ i₁ i₂
  have h6 := (hd (p.1.1, q.1.1) (p'.1.1, q.1.1) m₁ i₁).symm
  rw [ZMod.natCast_eq_zero_iff_even.2 e₁] at h6
  dsimp only at h5
  rw [h6, mul_zero, ZMod.val_zero, pow_zero, one_mul, (e₂.mul_left _).neg_one_pow, one_mul] at h5
  exact h5

end FurtherProofs.InstantonKnot
