/-
The linear Gray category of words over some algebroids has duals.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.FrameRelation
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Path
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.UnitEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordFrames

/-!
# Words have duals

Let one of some algebroids be trivial, with element `e`.  The word of an object `r` from `h` to `g`
is the product of the free left modules at `g`, the word of `r` at `e`, and the values at `h`.  The
first and the last are dual to values and to free left modules, and the second has a dual if `r`
has one.

## Main results

* `Algebroid.hasDuals_wordGray`: words have duals if the objects have them.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification.Algebroid

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {ι : Type} {G : ι → Type u}
  {A : ∀ i, Algebroid D (G i)} {hA : ∀ i, (A i).IsCoherent} {hG : ∀ i, Nonempty (G i)}
  {hs : ∀ i, (A i).IsSplit} {o : ι} {e : G o}

/-- **Words have duals** if the objects have them, one of the algebroids is trivial and the
1-morphisms of words have adjoints. -/
theorem hasDuals_wordGray (he : (A o).IsTrivial e) (hD : D.HasDuals)
    (h : ∀ {i j : ι} {x y : (wordGray hA hG hs).hom i j} (f : x ⟶ y), HasAdjoints f) :
    (wordGray hA hG hs).HasDuals := by
  have h₁ {i : ι} (g : G i) : IsAdjointPair (wordObject hA hG hs e (D.unit 0) g)
      (wordObject hA hG hs g (D.unit 0) e) := by
    obtain ⟨ev, coev, -, h'⟩ := isEvaluation_word hA hG hs he g
    exact isAdjointPair_of_isDualPair h ⟨ev, coev, h'⟩
  have h₂ (x : (wordGray hA hG hs).hom o o) : ∃ y, IsAdjointPair x y := by
    obtain ⟨y, hy⟩ := (hasDuals_of_surjective ((unitValueFunctor hA hG hs he).comp (ofCorner D))
      (fun i j => by
        obtain rfl := Subsingleton.elim 0 i
        obtain rfl := Subsingleton.elim 0 j
        exact fun r => ⟨wordObject hA hG hs e r e, he.value_wordObj (hA o) r⟩)
      (isWeakEquivalence_unitValueFunctor hA hG hs he).isEquivalence hD (i := 0) (j := 0) x).1
    exact ⟨y, isAdjointPair_of_isDualPair h hy⟩
  have h₃ {i j : ι} (x : (wordGray hA hG hs).hom i j) : ∃ y, IsAdjointPair x y := by
    obtain ⟨U, hU⟩ := x
    cases hU with
    | one =>
      obtain ⟨ev, coev, -, h'⟩ := isEvaluation_unit (wordGray hA hG hs) i
      exact ⟨_, isAdjointPair_of_isDualPair h ⟨ev, coev, h'⟩⟩
    | word g r g' =>
      have e₁ : (wordGray hA hG hs).tensor (wordObject hA hG hs g (D.unit 0) e)
          ((wordGray hA hG hs).tensor (wordObject hA hG hs e r e)
            (wordObject hA hG hs e (D.unit 0) g')) = ⟨word hA g r g', .word g r g'⟩ := by
        refine Subtype.ext ((congrArg (ActedFamily.Fun.comp _) (word_comp hA e r e e _ g')).trans
          ((word_comp hA g _ e e _ g').trans ?_))
        rw [he.obj, D.unit_tensor, D.unit_tensor, D.unit_tensor, D.tensor_unit]
      obtain ⟨y, hy⟩ := h₂ (wordObject hA hG hs e r e)
      exact ⟨_, e₁ ▸ (isAdjointPair_symm h (h₁ g)).tensor (hy.tensor (h₁ g'))⟩
  exact fun {i j} x => ⟨(h₃ x).imp fun _ h' => h'.isDualPair,
    (h₃ x).imp fun _ h' => (isAdjointPair_symm h h').isDualPair⟩

end FurtherProofs.MultifusionClassification.Algebroid
