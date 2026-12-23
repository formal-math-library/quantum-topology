/-
Signs of pairs of operators over a line, seen from a common limit.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TwistedSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TwistedLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairPotentials
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairSigns

/-!
# Signs of pairs from a common limit

Coherent signs of operators over a line can be continued to one more limit, from which operators
lead to all the others.  From there, the signs of two operators beside each other do not depend on
further parities.  So the signs of pairs of paths of limits are numbers which compare products of
signs with complex ones.

## Main results

* `FurtherProofs.InstantonKnot.IsGreenLine.exists_option`: **one more limit** for coherent signs.
* `FurtherProofs.InstantonKnot.IsGreenLine.exists_areSumsOfSigns_prod`: the signs of direct sums,
  seen from one limit.
* `FurtherProofs.InstantonKnot.AreLinearSigns.exists_arePairSigns`: **the signs of pairs** seen
  from the limit zero.
-/

open Filter MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Coherent signs are only read where operators are invertible. -/
theorem IsSignedLine.of_isMultiple {ι 𝓛 E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    {l : Filter ι} {Y : ι → ι → Pieces E F (E × E) (F × F)} {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)}
    {σ τ : 𝓛 → 𝓛 → BorderFunction E F} (h : IsSignedLine l Y 𝒟 σ)
    (hτ : ∀ s t, IsMultiple 1 (𝒟 s t) (σ s t) (τ s t)) : IsSignedLine l Y 𝒟 τ where
  isGlueing := h.isGlueing
  orients s t := (h.orients s t).of_isMultiple (hτ s t) (one_mul 1)
  multiplies r s t := by
    filter_upwards [h.isGlueing r s t, h.multiplies r s t] with i h1 h2
    exact h1.multiplies_of_isMultiple h2 (hτ r t) (hτ r s) (hτ s t) (one_mul 1) (one_mul 1)

/-- Coherent signs stay coherent when each label changes them by a sign. -/
private theorem isSignedLine_of_isMultiple_mul {ι 𝓛 E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    {l : Filter ι} {Y : ι → ι → Pieces E F (E × E) (F × F)} {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)}
    {σ τ : 𝓛 → 𝓛 → BorderFunction E F} {ρ : 𝓛 → ℤ} (h : IsSignedLine l Y 𝒟 σ)
    (hρ : ∀ s, ρ s = 1 ∨ ρ s = -1)
    (hτ : ∀ s t, IsMultiple (ρ s * ρ t) (𝒟 s t) (σ s t) (τ s t)) : IsSignedLine l Y 𝒟 τ where
  isGlueing := h.isGlueing
  orients s t := (h.orients s t).of_isMultiple (hτ s t) (by
    rcases hρ s with a | a <;> rcases hρ t with b | b <;> simp [a, b])
  multiplies r s t := by
    filter_upwards [h.isGlueing r s t, h.multiplies r s t] with i h1 h2
    have h3 := h1.multiplies_of_isMultiple h2 (hτ r t) (hτ r s) (hτ s t)
      (by rcases hρ r with a | a <;> rcases hρ s with b | b <;> rcases hρ t with c | c <;>
        simp [a, b, c])
      (by rcases hρ r with a | a <;> rcases hρ s with b | b <;> rcases hρ t with c | c <;>
        simp [a, b, c])
    have h4 : ρ r * ρ t * (ρ r * ρ s * (ρ s * ρ t)) * 1 = 1 := by
      rcases hρ r with a | a <;> rcases hρ s with b | b <;> rcases hρ t with c | c <;>
        simp [a, b, c]
    rw [h4] at h3
    exact h3

section Single

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H} {σ : ℝ}

private theorem isInvertible_greenOperator_zero (R : PathOperator H) :
    (greenOperator R (.const ℝ 0)).IsInvertible := by
  have h1 : greenOperator R (.const ℝ 0) = .id ℝ (SquarePaths H) := by
    change _ + FloerAnalysis.fibreMul volume 2 0 ∘L R = _
    rw [map_zero, ContinuousLinearMap.zero_comp, add_zero]
  exact ⟨.refl ℝ _, h1.symm⟩

variable [CompleteSpace H]

/-- **One more limit.**  Coherent signs are continued to the label `none`, whose limit is zero. -/
theorem IsGreenLine.exists_option {hσ : σ * σ = 1} {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}
    {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)} (h : IsGreenLine hσ R β τ) :
    ∃ υ, IsGreenLine hσ R (fun s : Option 𝓛 => s.elim 0 β) υ ∧
      ∀ s t, υ (some s) (some t) = τ s t := by
  have hi : ∀ s : Option 𝓛, (greenOperator R (.const ℝ (s.elim 0 β))).IsInvertible :=
    Option.forall.2 ⟨isInvertible_greenOperator_zero R, h.isInvertible⟩
  obtain ⟨υ, hυ⟩ := h.isGreen.exists_isGreenLine_of_isInvertible hσ hi
  obtain ⟨ρ, hρ, h1⟩ := h.isSignedLine.exists_isMultiple (hυ.comp some).isSignedLine
  let κ : Option 𝓛 → ℤ := fun s => s.elim 1 ρ
  let ω : Option 𝓛 → Option 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H) :=
    fun s t => { toFun := fun S => κ s * κ t * υ s t S }
  have h2 := isSignedLine_of_isMultiple_mul (τ := ω) (ρ := κ) hυ.isSignedLine
    (Option.forall.2 ⟨Or.inl rfl, fun s => mul_self_eq_one_iff.1 (hρ s)⟩)
    (fun s t => by
      intro p q S _ _
      rfl)
  refine ⟨fun s t => s.elim (ω s t) fun s' => t.elim (ω s t) (τ s'), ⟨h.isGreen, hi,
      h2.of_isMultiple ?_⟩, fun _ _ => rfl⟩
  rintro (_ | s) (_ | t)
  · exact .refl _ _
  · exact .refl _ _
  · exact .refl _ _
  · intro p q S hS hSi
    change τ s t S = 1 * (ρ s * ρ t * υ (some s) (some t) S)
    rw [h1 s t S hS hSi]
    linear_combination -(ρ t * ρ t * τ s t S) * hρ s - τ s t S * hρ t

/-- The index of operators which become complex linear is even. -/
theorem IsPathRatio.hasParity {J C : H →L[ℝ] H} {p₀ p₁ : unitInterval → H →L[ℝ] H}
    {τ : BorderFunction (SquarePaths H) (SquarePaths H)} {c : ℤ}
    (h : IsPathRatio σ R J C p₀ p₁ τ c) (hJ : IsComplexFor R J C)
    (h₀ : conjugateTerm J C (p₀ 1) = p₀ 1) (h₁ : conjugateTerm J C (p₁ 1) = p₁ 1) :
    HasParity (greenHull σ R (p₀ 0) (p₁ 0)) 0 := by
  obtain ⟨D, ς, hς, -⟩ := h
  exact hς.toIsMoving.hasParity (z₀ := 1) (hasParity_of_isAlmostComplex (J := onUnknowns R J C)
    (J' := J.compLpL 2 volume) (ContinuousLinearMap.ext hJ.onUnknowns_onUnknowns)
      (ContinuousLinearMap.ext hJ.apply_apply) fun T hT =>
        hJ.isAlmostComplex (hς.isOperatorClass 1) h₀ h₁ hT) 0

end Single

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {𝓛 𝓜 : Type*} {σ : ℝ}
  {hσ : σ * σ = 1} {R : PathOperator H} {R' : PathOperator H'} {β : 𝓛 → H →L[ℝ] H}
  {β' : 𝓜 → H' →L[ℝ] H'} {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}

/-- **The signs of direct sums**, seen from a limit `o` of the second summand: no further sign
depends on the parities. -/
theorem IsGreenLine.exists_areSumsOfSigns_prod (h : IsGreenLine hσ R β τ₀)
    (h' : IsGreenLine hσ R' β' τ') (o : 𝓜) :
    ∃ τ, IsGreenLine hσ (greenSum R R') (fun s : 𝓛 × 𝓜 => termSum (β s.1) (β' s.2)) τ ∧
      AreSumsOfSigns R R' σ (fun s : 𝓛 × 𝓜 => β s.1) (fun s => β' s.2) (fun s t => τ₀ s.1 t.1)
        (fun s t => τ' s.2 t.2) τ ∧
      ∀ {l : 𝓛} {t : 𝓛 × 𝓜} {p₁ q₁ p₂ q₂ : ℕ}
        {S : SquarePaths H × (Fin p₁ → ℝ) →L[ℝ] SquarePaths H × (Fin q₁ → ℝ)}
        {T : SquarePaths H' × (Fin p₂ → ℝ) →L[ℝ] SquarePaths H' × (Fin q₂ → ℝ)},
        corner S ∈ greenHull σ R (β l) (β t.1) → corner T ∈ greenHull σ R' (β' o) (β' t.2) →
          S.IsInvertible → T.IsInvertible →
            τ (l, o) t (greenTogether S T) =
              (-1) ^ (p₁ * (p₂ + q₂)) * (τ₀ l t.1 S * τ' o t.2 T) := by
  obtain ⟨e, he⟩ := h.exists_degree
  obtain ⟨d, hd⟩ := h'.exists_degree
  have h1 (s t : 𝓛 × 𝓜) :
      HasParity (greenHull σ R' (β' s.2) (β' t.2)) (d s.2 + d o + (d t.2 + d o)) := by
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
    exact hd s.2 t.2
  obtain ⟨τ, hτ, h2, -⟩ := (h.comp (Prod.fst : 𝓛 × 𝓜 → 𝓛)).exists_sum (h'.comp Prod.snd)
    (d := fun s => d s.2 + d o) h1
  refine ⟨τ, hτ, ⟨fun s t => e s.1 + e t.1, fun s => d s.2 + d o, fun s t => he s.1 t.1, h1,
    fun m₁ m₂ i₁ i₂ => ?_⟩, fun {l t p₁ q₁ p₂ q₂ S T} m₁ m₂ i₁ i₂ => ?_⟩
  · simpa only [← he _ _ m₁ i₁, Nat.cast_add] using h2 m₁ m₂ i₁ i₂
  · rw [h2 m₁ m₂ i₁ i₂, CharTwo.add_self_eq_zero, zero_mul, ZMod.val_zero, pow_zero, one_mul]

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The signs of direct sums of operators of even index are products. -/
theorem AreSumsOfSigns.eq_mul {β₁ : 𝓛 → H →L[ℝ] H} {β₂ : 𝓛 → H' →L[ℝ] H'}
    {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
    {σ₂ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H') (SquarePaths H')} {τ}
    (h : AreSumsOfSigns R R' σ β₁ β₂ σ₁ σ₂ τ) {s t : 𝓛} {p₁ q₁ p₂ q₂ : ℕ}
    {S : SquarePaths H × (Fin p₁ → ℝ) →L[ℝ] SquarePaths H × (Fin q₁ → ℝ)}
    {T : SquarePaths H' × (Fin p₂ → ℝ) →L[ℝ] SquarePaths H' × (Fin q₂ → ℝ)} (e₁ : Even (p₁ + q₁))
    (e₂ : Even (p₂ + q₂)) (m₁ : corner S ∈ greenHull σ R (β₁ s) (β₁ t))
    (m₂ : corner T ∈ greenHull σ R' (β₂ s) (β₂ t)) (i₁ : S.IsInvertible) (i₂ : T.IsInvertible) :
    τ s t (greenTogether S T) = σ₁ s t S * σ₂ s t T := by
  obtain ⟨e, d, he, -, h1⟩ := h
  rw [h1 m₁ m₂ i₁ i₂, ← he s t m₁ i₁, ZMod.natCast_eq_zero_iff_even.2 e₁, mul_zero, ZMod.val_zero,
    pow_zero, one_mul, (e₂.mul_left _).neg_one_pow, one_mul]

/-- **The signs of pairs** which compare products of signs, seen from the limit zero, with complex
ones. -/
theorem AreLinearSigns.exists_arePairSigns {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
    {f : (unitInterval → WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')) →
      BorderFunction (SquarePaths (WithLp 2 (H × H'))) (SquarePaths (WithLp 2 (H × H')))}
    (hf : AreLinearSigns hσ (greenSum R R') J C 0 f) (hJ : IsComplexFor (greenSum R R') J C)
    {υ : Option 𝓛 → Option 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
    {υ' : Option 𝓜 → Option 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
    (hυ : IsGreenLine hσ R (fun s : Option 𝓛 => s.elim 0 β) υ)
    (hυ' : IsGreenLine hσ R' (fun s : Option 𝓜 => s.elim 0 β') υ') :
    ∃ τ F, ArePairSigns hσ R R' J C β β' (fun s t => υ (some s) (some t))
        (fun s t => υ' (some s) (some t)) τ F ∧
      ∀ {p q}, ArePartnerPaths R R' J C p.1.2 q.1.2 → ∀ {p₁ q₁ p₂ q₂ : ℕ}
        {S : SquarePaths H × (Fin p₁ → ℝ) →L[ℝ] SquarePaths H × (Fin q₁ → ℝ)}
        {T : SquarePaths H' × (Fin p₂ → ℝ) →L[ℝ] SquarePaths H' × (Fin q₂ → ℝ)},
        corner S ∈ greenHull σ R 0 (β p.1.1) → corner T ∈ greenHull σ R' 0 (β' q.1.1) →
          S.IsInvertible → T.IsInvertible → f (besidePath J C p.1.2 q.1.2) (greenTogether S T) =
            F p q * ((-1) ^ (p₁ * (p₂ + q₂)) * (υ none p.1.1 S * υ' none q.1.1 T)) := by
  obtain ⟨τ, hτ, ⟨e, d, he, hd, hs⟩, hb⟩ := hυ.exists_areSumsOfSigns_prod hυ' none
  let a (p : Option (LimitPath β)) : unitInterval → H →L[ℝ] H := p.elim 0 fun p => p.1.2
  let b (q : Option (LimitPath β')) : unitInterval → H' →L[ℝ] H' := q.elim 0 fun q => q.1.2
  let l : Option (LimitPath β) → Option 𝓛 := Option.map fun p => p.1.1
  let m : Option (LimitPath β') → Option 𝓜 := Option.map fun q => q.1.1
  have ha : (fun p => a p 0) = fun p => (l p).elim 0 β :=
    funext (Option.forall.2 ⟨rfl, fun p => p.2⟩)
  have hb' : (fun q => b q 0) = fun q => (m q).elim 0 β' :=
    funext (Option.forall.2 ⟨rfl, fun q => q.2⟩)
  have hab : (fun s : Option (LimitPath β) × Option (LimitPath β') =>
      termSum (a s.1 0) (b s.2 0)) = fun s => termSum ((l s.1).elim 0 β) ((m s.2).elim 0 β') :=
    funext fun s => congrArg₂ termSum (congrFun ha s.1) (congrFun hb' s.2)
  have h0 : termSum (0 : H →L[ℝ] H) (0 : H' →L[ℝ] H') = 0 := ContinuousLinearMap.ext fun _ => rfl
  obtain ⟨F, hF, h1, h2, -⟩ := hf.exists_potential (p := a) (q := b) (o := (none, none))
    (ha.symm ▸ hυ.comp l) (hb'.symm ▸ hυ'.comp m) (hab.symm ▸ hτ.comp (Prod.map l m))
    (fun {s t k n k' n' S T} e₁ e₂ m₁ m₂ i₁ i₂ => by
      rw [congrFun ha s.1, congrFun ha t.1] at m₁
      rw [congrFun hb' s.2, congrFun hb' t.2] at m₂
      exact AreSumsOfSigns.eq_mul ⟨e, d, he, hd, hs⟩ (s := (l s.1, m s.2)) (t := (l t.1, m t.2))
        e₁ e₂ m₁ m₂ i₁ i₂)
    hJ h0
  refine ⟨fun s t => τ (some s.1, some s.2) (some t.1, some t.2), fun p q => F (some p) (some q),
    ⟨hυ.comp some, hυ'.comp some, hτ.comp (Prod.map some some), ⟨_, _,
      fun s t => he (some s.1, some s.2) (some t.1, some t.2),
      fun s t => hd (some s.1, some s.2) (some t.1, some t.2),
      fun {s t _ _ _ _ _ _} => hs (s := (some s.1, some s.2)) (t := (some t.1, some t.2))⟩, hJ,
      fun _ _ => hF _ _, fun {p p' q q'} =>
        h2 (s := some p) (t := some p') (i := some q) (j := some q')⟩,
    fun {p q} hp p₁ q₁ p₂ q₂ S T m₁ m₂ i₁ i₂ => ?_⟩
  have h5 := corner_greenTogether_mem m₁ m₂
  rw [h0, ← p.2, ← q.2] at h5
  rw [← hb (l := none) (t := (some p.1.1, some q.1.1)) m₁ m₂ i₁ i₂]
  exact h1 (s := some p) (i := some q) hp _ h5
    (isInvertible_carried (isInvertible_together i₁ i₂))

end FurtherProofs.InstantonKnot
