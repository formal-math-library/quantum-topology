/-
Discs on a link that are closed up by problems with unknowns.
-/
import Canon.Lemmas.KnotContact.OrientedSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.GluingSequence

/-!
# Signs of discs on a link for problems with unknowns

The source orients a rigid disc by the linear gluing sequence `C⁺ ⊕ L ⊕ C₁ ⊕ ⋯ ⊕ Cₘ ≈ F` with the
capping operators of its chords.  Some of these are not onto, and their determinant lines are
oriented by unknowns and equations together.  The sign of the disc is that for operators without
unknowns that have the same orientations.

## Main definitions

* `KnotContact.EndProblem.HasSumSign`: the sign of a problem that is closed up.
* `KnotContact.LinkDisc.HasSumSign`: the sign of a disc that is closed up by problems.

## Main results

* `KnotContact.LinkDisc.hasSumSign_iff`: it is the sign for operators with the same orientations.
-/

open Filter Supplements Set Topology

noncomputable section

namespace KnotContact

/-- The operator `C'` closes the problem `Z` up: `C'`, with translation at the neck, and then `Z`
give `σ` times the orientation of the real constants, at small scales. -/
def EndProblem.HasSumSign (Z : EndProblem) (C' : EndOperator) (r : Vec) (σ : ℤˣ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ lam in 𝓝[>] (0 : ℝ), (Z.closedBy C' r R lam).HasClosedSign σ

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- A problem that is closed up has at most one sign. -/
theorem EndProblem.HasSumSign.unique {Z : EndProblem} {C' : EndOperator} {r : Vec} {σ τ : ℤˣ}
    (h : Z.HasSumSign C' r σ) (h' : Z.HasSumSign C' r τ) : σ = τ := by
  obtain ⟨R, h1, h2⟩ := (h.and h').exists
  obtain ⟨lam, ⟨⟨Φ, hΦ⟩, h3⟩, -, h4⟩ := (h1.and h2).exists
  exact Units.ext ((h3 Φ hΦ).unique (h4 Φ hΦ))

/-- **The sign of a problem that is closed up** is its sign against the capping operator of the
chord, times a number that depends on the two operators alone. -/
theorem IsCapping.exists_hasSumSign (h : HasMorseLinkChords K p) {c : LinkChord K p}
    {C C' : EndOperator} (hC : IsCapping J c C) (hC' : IsCocapping J c C') :
    ∃ κ : ℤˣ, ∀ (Z : EndProblem) (σ : ℤˣ), Z.IsComparable C (c.radial J) → Even Z.unknowns →
      Z.HasSign C (c.radial J) σ → Z.HasSumSign C' (c.radial J) (κ * σ) := by
  obtain ⟨κ, hκ⟩ := exists_hasGluedSign h hC hC'
  obtain ⟨R₀, ho⟩ := hC.exists_isOpposite hC'
  refine ⟨(-1) ^ C.index * κ, fun Z σ hZ hu hσ => ?_⟩
  filter_upwards [hκ, eventually_ge_atTop R₀] with R h1 h2
  have h3 := h1.eventually_hasClosedSign (hC.isCap h) (hC'.isCap h) (ho.mono h2)
    (hC.index_add hC') hZ hu hσ
  rwa [((hC.isCap h).exists_isGauge_iff hZ.isOver hZ.isFramed).1 hZ.exists_gauge, pow_add,
    hu.neg_one_pow, one_mul, ← mul_assoc] at h3

namespace LinkDisc

variable (D : LinkDisc K p J)

/-- **The sign of a rigid disc that is closed up by problems** of its chords.  The problems `Z i`
are inserted at the finite punctures, with their unknowns and their equations, in their order.  A
cocapping operator closes the disc up at infinity; it comes first, oriented so that it closes `A` up
with the sign one. -/
def HasSumSign (A : EndProblem) (Z : Fin D.arity → EndProblem) (σ : ℤˣ) : Prop :=
  (∃ Q, D.IsSymmetryFraming Q) ∧ (∃ C, IsCocapping J D.top C) ∧
  ∀ Q : Fin 3 → (ℂ → Vec) → ℝ, D.IsSymmetryFraming Q →
  ∀ C, IsCocapping J D.top C → ∃ τ : ℤˣ, A.HasSumSign C (D.top.radial J) τ ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (((linkTarget K p J).problem D.puncture D.toFun (D.top.radial J)).filled
      A.toOperator Q Z ε).HasSumSign C (D.top.radial J) (τ * σ)

variable {D}

/-- A disc that is closed up has at most one sign. -/
theorem HasSumSign.unique {A : EndProblem} {Z : Fin D.arity → EndProblem} {σ τ : ℤˣ}
    (h : D.HasSumSign A Z σ) (h' : D.HasSumSign A Z τ) : σ = τ := by
  obtain ⟨⟨Q, hQ⟩, ⟨C, hC⟩, h⟩ := h
  obtain ⟨κ, h1, h2⟩ := h Q hQ C hC
  obtain ⟨κ', h3, h4⟩ := h'.2.2 Q hQ C hC
  obtain rfl := h1.unique h3
  obtain ⟨ε, h5, h6⟩ := (h2.and h4).exists
  exact mul_left_cancel (h5.unique h6)

/-- A disc whose symmetries are oriented by equations has a sign. -/
theorem exists_hasSign (h : HasMorseLinkChords K p) (hQ : ∃ Q, D.IsSymmetryFraming Q)
    {cap cocap : LinkChord K p → EndOperator} (hcap : D.HasCappingOperators cap cocap) :
    ∃ σ, D.HasSign cap cocap σ := by
  obtain ⟨Q, -, hQ, -⟩ := hQ
  refine (D.existsUnique_hasSign h (fun f hf => ?_) ?_ hcap).exists
  · obtain ⟨⟨ξ, v⟩, ⟨h1, h2⟩, -⟩ := hQ.2.2.2.2 f hf 0
    exact ⟨ξ, h1, v, congrArg Prod.fst h2⟩
  · have h1 : ((3 : ℕ) : ℤ) = D.dimension + 2 := (D.hasIndex h).eq_of_isFramedBy (Q := Q) hQ
    push_cast at h1
    linarith

/-- **The sign for problems of the chords** is that for operators without unknowns that have the
same orientations. -/
theorem hasSumSign_iff (h : HasMorseLinkChords K p) {cap cocap : LinkChord K p → EndOperator}
    (hcap : D.HasCappingOperators cap cocap) {A : EndProblem} {Z : Fin D.arity → EndProblem}
    (hA : A.IsComparable (cap D.top) (D.top.radial J) ∧ Even A.unknowns ∧
      A.HasSign (cap D.top) (D.top.radial J) 1)
    (hZ : ∀ i, (Z i).IsComparable (D.insertedAt cap cocap i) ((D.chord i).radial J) ∧
      Even (Z i).unknowns ∧ (Z i).HasSign (D.insertedAt cap cocap i) ((D.chord i).radial J) 1)
    (σ : ℤˣ) : D.HasSumSign A Z σ ↔ D.HasSign cap cocap σ := by
  have key {σ : ℤˣ} (hσ : D.HasSign cap cocap σ) : D.HasSumSign A Z σ := by
    refine ⟨hσ.2.1, D.top.exists_isCocapping D.cylindrical h, fun Q hQ C hC => ?_⟩
    obtain ⟨κ, hκ⟩ := hcap.1.exists_hasSumSign h hC
    refine ⟨κ, mul_one κ ▸ hκ A 1 hA.1 hA.2.1 hA.2.2, ?_⟩
    have hE i : bif D.isPositive i then IsCocapping J (D.chord i) (D.insertedAt cap cocap i)
        else IsCapping J (D.chord i) (D.insertedAt cap cocap i) := by
      rw [insertedAt]
      cases hi : D.isPositive i
      · exact (hcap.2 i).1
      · exact ((hcap.2 i).2 hi).1
    have hs := ((D.hasSign_iff cap cocap σ).1 hσ).2.2 Q hQ
    have hover := hA.1.isOver
    filter_upwards [hs.eventually_filled (D.hasIndex h) (hcap.1.isCap h)
      (fun i => (h.isCap (hE i)).1) (D.isDisc.hasEnds (T := linkTarget K p J) (s₀ := false) rfl
        subset_rfl (fun _ _ => rfl) h hcap.1 hE) hQ.2.1 (top' := A.toOperator)
        ⟨hover.1, hover.2, hover.3, hover.4⟩ (τ := fun _ => 1) hZ] with ε hε
    rw [Finset.prod_const_one, mul_one] at hε
    exact hκ _ σ hε.1 (Even.add ⟨D.arity, mul_two _⟩ (Finset.even_sum _ fun i _ => (hZ i).2.1)) hε.2
  refine ⟨fun hσ => ?_, key⟩
  obtain ⟨τ, hτ⟩ := exists_hasSign h hσ.1 hcap
  rwa [hσ.unique (key hτ)]

end LinkDisc

end KnotContact

end
