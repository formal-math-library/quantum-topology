/-
Signs of pairs of limits of operators over a line which depend on the degrees of the limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.RebasedPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TotalLines

/-!
# Pairs of limits and degrees

The signs of direct sums of operators of odd index depend on the order of the summands.  So the
numbers of pairs of limits may be multiplied with a sign of the degree of the first limit.  With
such signs, the numbers over two Green operators agree.

## Main results

* `FurtherProofs.InstantonKnot.ArePairSigns.exists_mul`: **other numbers of pairs.**
* `FurtherProofs.InstantonKnot.ArePairSigns.exists_of_isOtherGreen`: **the numbers over another
  Green operator** can be chosen as the old ones.
-/

open MeasureTheory Set
open private IsComplexFor.onUnknowns_eq IsOtherGreen.exists_operator from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.RebasedPairs

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Signs and their ratio with complex ones may be multiplied with a sign. -/
private theorem IsPathRatio.mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {σ : ℝ}
    {R : PathOperator H} {J C : H →L[ℝ] H} {p₀ p₁ : unitInterval → H →L[ℝ] H}
    {τ : BorderFunction (SquarePaths H) (SquarePaths H)} {c : ℤ}
    (h : IsPathRatio σ R J C p₀ p₁ τ c) {a : ℤ} (ha : a * a = 1) :
    IsPathRatio σ R J C p₀ p₁ ⟨fun S => a * τ S⟩ (a * c) := by
  obtain ⟨D, ς, hς, h0, h1⟩ := h
  refine ⟨D, fun z => ⟨fun S => a * ς z S⟩, ⟨hς.toIsMoving, fun z => ?_, fun hS i => ?_⟩,
    fun p q S hS i => ?_, fun p q S hS i => ?_⟩
  · exact (hς.orients z).of_isMultiple (fun _ _ _ _ _ => rfl) ha
  · exact (hς.eventually_eq hS i).mono fun _ h => congrArg (a * ·) h
  · exact (congrArg (a * ·) (h0 S hS i)).trans (mul_left_comm a 1 _)
  · exact (congrArg (a * ·) (h1 S hS i)).trans (mul_assoc a c _).symm

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {𝓛 𝓜 : Type*} {σ : ℝ}
  {hσ : σ * σ = 1} {R : PathOperator H} {R' : PathOperator H'}
  {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} {β : 𝓛 → H →L[ℝ] H} {β' : 𝓜 → H' →L[ℝ] H'}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}

/-- The signs of pairs may be multiplied with the sign of the degree of the first limit. -/
private theorem ArePairSigns.twist {τ E} (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E)
    {d : 𝓛 → ZMod 2} (hd : ∀ s t, HasParity (greenHull σ R (β s) (β t)) (d s + d t)) :
    ∃ τ₁, ArePairSigns hσ R R' J C β β' τ₀ τ' τ₁ fun p q => (-1) ^ (d p.1.1).val * E p q := by
  have h1 (s : 𝓛) : (-1 : ℤ) ^ (d s).val * (-1) ^ (d s).val = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  refine ⟨fun s t => ⟨fun S => (-1 : ℤ) ^ (d s.1).val * (-1) ^ (d t.1).val * τ s t S⟩,
    h.isGreenLine_left, h.isGreenLine_right,
    ⟨h.isGreenLine.isGreen, h.isGreenLine.isInvertible,
      h.isGreenLine.isSignedLine.twist (ρ := fun s : 𝓛 × 𝓜 => (-1 : ℤ) ^ (d s.1).val)
        fun s => h1 s.1⟩, ?_, h.isComplexFor, fun p q => ?_, fun {p p' q q'} hp hp' => ?_⟩
  · obtain ⟨e, d', he, hd', h2⟩ := h.areSumsOfSigns
    refine ⟨e, fun s => d' s + 1, he, fun s t => ?_, fun {s t p₁ q₁ p₂ q₂ S₁ S₂} m₁ m₂ i₁ i₂ => ?_⟩
    · rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
      exact hd' s t
    · have h3 : e s t = d s.1 + d t.1 := (he s t m₁ i₁).symm.trans (hd s.1 t.1 m₁ i₁)
      have h4 : ∀ a b c : ZMod 2, (-1 : ℤ) ^ b.val * (-1) ^ c.val * (-1) ^ (a * (b + c)).val =
        (-1) ^ ((a + 1) * (b + c)).val := by decide
      change (-1 : ℤ) ^ (d s.1).val * (-1) ^ (d t.1).val * τ s t (greenTogether S₁ S₂) = _
      rw [h2 m₁ m₂ i₁ i₂, h3, ← h4]
      ring
  · linear_combination E p q * E p q * h1 p.1.1 + h.mul_self p q
  · have h2 := (h.isPathRatio hp hp').mul (a := (-1) ^ (d p.1.1).val * (-1) ^ (d p'.1.1).val) (by
      linear_combination (-1) ^ (d p'.1.1).val * (-1) ^ (d p'.1.1).val * h1 p.1.1 + h1 p'.1.1)
    rwa [mul_mul_mul_comm]

/-- **Other signs of pairs**: they are multiplied with a sign `ε` which depends on the degree `d` of
the first limit. -/
theorem ArePairSigns.exists_mul {τ E} (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E) {d : 𝓛 → ZMod 2}
    (hd : ∀ s t, HasParity (greenHull σ R (β s) (β t)) (d s + d t)) {ε : ZMod 2 → ℤ}
    (hε : ∀ a, ε a * ε a = 1) :
    ∃ τ₁, ArePairSigns hσ R R' J C β β' τ₀ τ' τ₁ fun p q => ε (d p.1.1) * E p q := by
  have h1 {τ E} (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E) :
      ArePairSigns hσ R R' J C β β' τ₀ τ' τ fun p q => ε 0 * E p q :=
    { h with
      mul_self := fun p q => by linear_combination E p q * E p q * hε 0 + h.mul_self p q
      isPathRatio := fun {p p' q q'} hp hp' => by
        rw [mul_mul_mul_comm, hε, one_mul]
        exact h.isPathRatio hp hp' }
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h3 : ε 0 * ε 1 * (ε 0 * ε 1) = 1 := by linear_combination ε 1 * ε 1 * hε 0 + hε 1
  rcases mul_self_eq_one_iff.1 h3 with h3 | h3
  · have h4 : ε 1 = ε 0 := by linear_combination ε 0 * h3 - ε 1 * hε 0
    refine ⟨τ, ?_⟩
    convert h1 h using 4 with p q
    rcases h2 (d p.1.1) with h5 | h5 <;> rw [h5]
    exact h4
  · have h4 : ε 1 = -ε 0 := by linear_combination ε 0 * h3 - ε 1 * hε 0
    obtain ⟨τ₁, h5⟩ := h.twist hd
    refine ⟨τ₁, ?_⟩
    convert h1 h5 using 3 with p q
    rcases h2 (d p.1.1) with h6 | h6 <;> rw [h6]
    · simp
    · rw [h4, ZMod.val_one]
      ring

/-! ### Other Green operators -/

section Other

/-- Complex structures over another Green operator. -/
theorem IsComplexFor.of_isOtherGreen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {R R₁ : PathOperator H} {b J C : H →L[ℝ] H} (h : IsComplexFor R J C)
    (hR : IsOtherGreen b R R₁) : IsComplexFor R₁ J (otherTerm b J C) where
  comp_self := h.comp_self
  comp_comm := by
    have h1 (x : H) : J (J x) = -x := DFunLike.congr_fun h.comp_self x
    have h2 (x : H) : C (J x) = -J (C x) := DFunLike.congr_fun h.comp_comm x
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [otherTerm, add_apply, neg_apply, sub_apply, ContinuousLinearMap.comp_apply, map_add,
      map_sub, map_neg, h1, h2]
    abel
  comm f := by
    obtain ⟨G, hG, rfl⟩ := hR.exists_equiv
    obtain ⟨g, rfl⟩ := G.surjective f
    have h1 := congrArg (fun f => R (G.symm f)) (IsComplexFor.onUnknowns_eq hG h g)
    rw [G.symm_apply_apply, h.apply_onUnknowns, onUnknowns, add_apply, map_add, map_add] at h1
    exact sub_eq_iff_eq_add'.2 ((congrArg (fun f => J.compLpL 2 volume (R f))
      (G.symm_apply_apply g)).trans h1.symm)

variable {R₁ : PathOperator H} {R₁' : PathOperator H'} {b : H →L[ℝ] H} {b' : H' →L[ℝ] H'}
  {β₁ : 𝓛 → H →L[ℝ] H} {β₁' : 𝓜 → H' →L[ℝ] H'}
  {υ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {υ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}

/-- **The numbers of pairs of limits over other Green operators** can be chosen as the old ones. -/
theorem ArePairSigns.exists_of_isOtherGreen {τ E}
    (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E) (hR : IsOtherGreen b R R₁)
    (hR' : IsOtherGreen b' R' R₁') (hβ : ∀ s, β₁ s = β s - b) (hβ' : ∀ s, β₁' s = β' s - b')
    (h₁ : IsGreenLine hσ R₁ β₁ υ₀) (h₁' : IsGreenLine hσ R₁' β₁' υ')
    (h2 : ∀ s t, HasParity (greenHull σ R (β s) (β t)) 0 →
      AreOtherSigns b R (greenHull σ R (β s) (β t)) (τ₀ s t) (υ₀ s t))
    (h2' : ∀ s t, HasParity (greenHull σ R' (β' s) (β' t)) 0 →
      AreOtherSigns b' R' (greenHull σ R' (β' s) (β' t)) (τ' s t) (υ' s t)) :
    ∃ υ E₁, ArePairSigns hσ R₁ R₁' J (otherTerm (termSum b b') J C) β₁ β₁' υ₀ υ' υ E₁ ∧
      ∀ {p : LimitPath β} {q : LimitPath β'} {p₁ : LimitPath β₁} {q₁ : LimitPath β₁'},
        p₁.1 = (p.1.1, fun z => p.1.2 z - b) → q₁.1 = (q.1.1, fun z => q.1.2 z - b') →
          ArePartnerPaths R R' J C p.1.2 q.1.2 → E₁ p₁ q₁ = E p q := by
  classical
  obtain rfl : β₁ = fun s => β s - b := funext hβ
  obtain rfl : β₁' = fun s => β' s - b' := funext hβ'
  obtain ⟨υ, E₁, h3⟩ := h₁.exists_arePairSigns h₁' (h.isComplexFor.of_isOtherGreen (hR.sum hR'))
  obtain ⟨d, hd⟩ := h.isGreenLine_left.exists_degree
  obtain ⟨d', hd'⟩ := h.isGreenLine_right.exists_degree
  -- the degrees of the limits over the other Green operator
  have h4 (s t : 𝓛) : HasParity (greenHull σ R₁ (β s - b) (β t - b)) (d s + d t) := by
    obtain ⟨e, he⟩ := (h₁.isSignedLine.isOperatorClass s t).exists_hasParity
    obtain ⟨m, n, S, hS, hSi⟩ :=
      (h.isGreenLine_left.isSignedLine.isOperatorClass s t).exists_isInvertible
    obtain ⟨S', -, hS', hSi'⟩ := IsOtherGreen.exists_operator hR hS hSi
    rwa [← hd s t hS hSi, he hS' hSi']
  let s₁ (p : LimitPath β) : LimitPath fun s => β s - b :=
    ⟨(p.1.1, fun z => p.1.2 z - b), congrArg (· - b) p.2⟩
  let t₁ (q : LimitPath β') : LimitPath fun s => β' s - b' :=
    ⟨(q.1.1, fun z => q.1.2 z - b'), congrArg (· - b') q.2⟩
  -- the products of the numbers of partners with the same degree
  have h5 {p p' : LimitPath β} {q q' : LimitPath β'} (hp : ArePartnerPaths R R' J C p.1.2 q.1.2)
      (hp' : ArePartnerPaths R R' J C p'.1.2 q'.1.2) (hdp : d p.1.1 = d p'.1.1) :
      E p q * E p' q' = E₁ (s₁ p) (t₁ q) * E₁ (s₁ p') (t₁ q') := by
    have h5 (p : LimitPath β) (q : LimitPath β') : conjugateTerm J C
        (besidePath J C p.1.2 q.1.2 1) = besidePath J C p.1.2 q.1.2 1 := by
      rw [besidePath_one]
      exact h.isComplexFor.conjugateTerm_linearTerm _
    have h6 := (h.isPathRatio hp hp').hasParity h.isComplexFor (h5 p q) (h5 p' q')
    rw [besidePath_zero, besidePath_zero, p.2, p'.2, q.2, q'.2] at h6
    have h7 : HasParity (greenHull σ R (β p.1.1) (β p'.1.1)) 0 := by
      have h7 := hd p.1.1 p'.1.1
      rwa [hdp, CharTwo.add_self_eq_zero] at h7
    have h8 : HasParity (greenHull σ R' (β' q.1.1) (β' q'.1.1)) 0 := by
      obtain ⟨p₁, q₁, S, hS, i₁⟩ :=
        (h.isGreenLine_left.isSignedLine.isOperatorClass p.1.1 p'.1.1).exists_isInvertible
      obtain ⟨p₂, q₂, T, hT, i₂⟩ :=
        (h.isGreenLine_right.isSignedLine.isOperatorClass q.1.1 q'.1.1).exists_isInvertible
      have h8 := ZMod.natCast_eq_zero_iff_even.1 (h6 (corner_greenTogether_mem hS hT)
        (isInvertible_carried (isInvertible_together i₁ i₂)))
      rw [add_add_add_comm, Nat.even_add] at h8
      have h9 := ZMod.natCast_eq_zero_iff_even.2 (h8.1 (ZMod.natCast_eq_zero_iff_even.1 (h7 hS i₁)))
      have h10 := hd' q.1.1 q'.1.1
      rwa [← h10 hT i₂, h9] at h10
    exact h.mul_eq_mul_of_isOtherGreen h3 hR hR' rfl rfl rfl rfl hp hp' h7 (h2 _ _ h7) (h2' _ _ h8)
  -- the signs
  let ε (a : ZMod 2) : ℤ := if h : ∃ s : LimitPath β × LimitPath β',
      ArePartnerPaths R R' J C s.1.1.2 s.2.1.2 ∧ d s.1.1.1 = a then
    E h.choose.1 h.choose.2 * E₁ (s₁ h.choose.1) (t₁ h.choose.2) else 1
  have h6 (a : ZMod 2) : ε a * ε a = 1 := by
    by_cases h7 : ∃ s : LimitPath β × LimitPath β',
      ArePartnerPaths R R' J C s.1.1.2 s.2.1.2 ∧ d s.1.1.1 = a
    · simp only [ε, dif_pos h7]
      linear_combination E₁ _ _ * E₁ _ _ * h.mul_self h7.choose.1 h7.choose.2 +
        h3.mul_self (s₁ h7.choose.1) (t₁ h7.choose.2)
    · simp only [ε, dif_neg h7, one_mul]
  obtain ⟨ω, h7⟩ := h3.exists_mul h4 h6
  refine ⟨ω, _, h7, fun {p q p₁ q₁} hp hq h8 => ?_⟩
  obtain rfl : p₁ = s₁ p := Subtype.ext hp
  obtain rfl : q₁ = t₁ q := Subtype.ext hq
  have h9 : ∃ s : LimitPath β × LimitPath β',
    ArePartnerPaths R R' J C s.1.1.2 s.2.1.2 ∧ d s.1.1.1 = d p.1.1 := ⟨(p, q), h8, rfl⟩
  have h10 := h5 h9.choose_spec.1 h8 h9.choose_spec.2
  change ε (d p.1.1) * _ = _
  simp only [ε, dif_pos h9]
  linear_combination -E h9.choose.1 h9.choose.2 * h10 + E p q * h.mul_self h9.choose.1 h9.choose.2

end Other

end FurtherProofs.InstantonKnot
