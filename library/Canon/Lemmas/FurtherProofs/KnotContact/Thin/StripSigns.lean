/-
The integers of the shortest words of thin knots after a change of signs at the long chords.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FamilySigns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.KnotFamily

/-!
# Signs of long chords

The signs of the long chords of thin knots are free, because the words of the strips of short chords
do not see them.  So the integers of the shortest words can be found for short chords and for long
ones apart.

## Main definition

* `KnotContact.Thin.KnotFamily.HasLocalStrips`: the shortest words of a family of thin knots have
  the expected integers after a change of signs.

## Main result

* `KnotContact.Thin.hasFamilyStrips_changeSigns`: the shortest words.
-/

open Filter

noncomputable section

namespace KnotContact.Thin

open NgDGA

variable {n M q : ℕ}

/-- **The shortest words of thin knots** after a change of the signs at the long chords. -/
theorem hasFamilyStrips_changeSigns
    {flat : Blocks n → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q))}
    {half : Blocks n → ℤˣ → SlicedChord n (M * q) →
      FreeAlgebra Coefficient (SlicedChord n (M * q))}
    {ε : OffDiag (Fin n) → Bool → ℤˣ} {ε' : Bool → ℤˣ}
    {S : Blocks n → SlicedChord n (M * q) → ℤˣ}
    (hS : ∀ β, β.IsClosed M → ∀ x : SlicedChord n (M * q), ¬ x.IsLong → S β x = 1)
    (hrest : ∀ β, β.IsClosed M → ∀ s p v, β.letter q s = none →
      wordCount [β.short q s (p, v)] (β.flatClass (.b s p) [β.short q s (p, v)])
        (flat β (.b s p)) = ε p v)
    (hletter : ∀ β, β.IsClosed M → ∀ s g p v, β.letter q s = some g →
      IsUnit (wordCount [β.short q s (p, v)] 0 (flat β (.b s p))))
    (hlong : ∀ β, β.IsClosed M → ∀ s i j v, wordCount [β.long q s i j v]
      (β.flatClass (.e s i j) [β.long q s i j v]) (changeSigns (S β) (flat β) (.e s i j)) = ε' v)
    (hturn : ∃ N : ℤ, ∀ β, β.IsClosed M → ∀ σ δ i, wordCount [] (turnClass σ δ)
      (changeSigns (S β) (half β σ) (.c (restSlice (M * q) σ) i i)) = N) :
    HasFamilyStrips (fun β => changeSigns (S β) (flat β)) (fun β σ => changeSigns (S β) (half β σ))
      fun o v => o.elim (ε' v) fun p => ε p v := by
  have h1 {β : Blocks n} (hβ : β.IsClosed M) (s p v) (a) :
      wordCount [β.short q s (p, v)] a (changeSigns (S β) (flat β) (.b s p)) =
        wordCount [β.short q s (p, v)] a (flat β (.b s p)) := by
    have h2 : ¬ (β.short q s (p, v)).IsLong := by cases v <;> exact id
    rw [wordCount_changeSigns, List.map_singleton, List.prod_singleton, hS β hβ _ h2,
      hS β hβ (.b s p) id, one_mul, Units.val_one, one_mul]
  exact ⟨fun β hβ s p v hs => (h1 hβ s p v _).trans (hrest β hβ s p v hs),
    fun β hβ s g p v hs => (h1 hβ s p v 0).symm ▸ hletter β hβ s g p v hs, hlong, hturn⟩

namespace KnotFamily

variable (T : KnotFamily n M q)

/-- For some structures near the model the shortest words have the expected integers, after a change
of signs that depends on the letters at the ends of the chords. -/
def HasLocalStrips : Prop :=
  ∃ (cap : ∀ β, ReebChord (T.knot β) → EndOperator) (J : ℕ → Phase → Phase →L[ℝ] Phase)
    (flat : ℕ → Blocks n → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q)))
    (half : ℕ → Blocks n → ℤˣ → SlicedChord n (M * q) →
      FreeAlgebra Coefficient (SlicedChord n (M * q))),
    T.IsCapping cap modelStructure ∧ T.IsApproximation cap J flat half ∧ ∃ᶠ j in atTop, ∃ S ε,
      IsLocalSign S ∧ HasFamilyStrips (fun β => changeSigns (S β) (flat j β))
        (fun β σ => changeSigns (S β) (half j β σ)) ε

variable {T}

/-- Capping operators for the model serve the structures near it. -/
theorem IsDifferential.isCapping {cap : ∀ β, ReebChord (T.knot β) → EndOperator}
    {J J₀ : Phase → Phase →L[ℝ] Phase}
    {flat : Blocks n → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q))}
    {half : Blocks n → ℤˣ → SlicedChord n (M * q) →
      FreeAlgebra Coefficient (SlicedChord n (M * q))}
    (h : T.IsDifferential cap J flat half) (hcap : T.IsCapping cap J₀) {δ b ε : ℝ}
    (hT : T.IsThin δ b ε) : T.IsCapping cap J where
  exists_eq β hβ c := by
    obtain ⟨x, rfl⟩ := (hT.isNaming β hβ).bijective.2 c
    obtain ⟨C, hC, -⟩ := h.flat β hβ x
    exact ⟨_, hC _⟩
  carry := hcap.carry

end KnotFamily

end KnotContact.Thin

end
