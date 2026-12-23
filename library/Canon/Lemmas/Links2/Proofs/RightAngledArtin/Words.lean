import Canon.Lemmas.GroupTheory.RightAngledArtinGroup.Words
import Canon.Published2.RightAngledArtin.Words

/-!
# Words in right-angled Artin groups

The proofs on right-angled Artin groups have their own steps of reduction, shuffles, reduced words
and normal forms.  They agree with the official ones, for all graphs and all words.

## Main results

* `Published2.Links.RightAngledArtin.reduceStep_iff`: steps of reduction.
* `Published2.Links.RightAngledArtin.shuffle_iff`: shuffles.
* `Published2.Links.RightAngledArtin.reduced_iff`: reduced words.
* `Published2.Links.RightAngledArtin.bijective_ofNormalForm`: normal forms.
-/

open SimpleGraph SimpleGraph.RightAngledArtinGroup Published2.RightAngledArtin

namespace Published2.Links.RightAngledArtin

variable {V : Type*} {G : SimpleGraph V} {w w' : List (V × Bool)}

/-- **Steps of reduction agree.**  The steps of reduction of the proofs are the official ones: an
exchange of two neighbouring letters with adjacent vertices, or the removal of a letter and its
inverse that stand side by side. -/
theorem reduceStep_iff : ReduceStep G w w' ↔ Reduction G w w' := by
  constructor
  · rintro (⟨p, q, x, y, h⟩ | ⟨p, q, ⟨a, e⟩⟩)
    · exact .inl (.swap p q h)
    · exact .inr .not
  · rintro (⟨p, q, h⟩ | h)
    · exact .swap p q _ _ h
    · cases h
      exact .cancel _ _ _

/-- **Shuffles agree.**  Two words differ by a shuffle of the proofs exactly when the official
shuffle equivalence relates them. -/
theorem shuffle_iff : Shuffle G w w' ↔ shuffle G w w' := by
  constructor
  · intro h
    suffices ∀ p, shuffle G (p ++ w) (p ++ w') by simpa using this []
    induction h with
    | refl w => exact fun p => .refl _
    | @cons x w w' _ ih => exact fun p => by simpa using ih (p ++ [x])
    | swap x y w h => exact fun p => .rel _ _ (.swap p w h)
    | trans _ _ ih₁ ih₂ => exact fun p => (ih₁ p).trans _ _ _ (ih₂ p)
  · intro h
    induction h with
    | rel _ _ h =>
      obtain ⟨p, q, h⟩ := h
      exact (Shuffle.swap _ _ q h).append_left p
    | refl w => exact .refl w
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Reduced words agree.**  A word is reduced in the sense of the proofs, which look for a letter
that can be moved to its inverse, exactly when it is so officially. -/
theorem reduced_iff : Reduced G w ↔ IsReduced G w := by
  refine ⟨fun h w' hw => FreeGroup.isReduced_iff_not_step.2 fun w'' hs => ?_, fun h => ?_⟩
  · have h' := (shuffle_iff.2 hw).reduced_iff.1 h
    cases hs
    exact Reduced.not_pattern (u := []) (by simp) h'
  · by_contra hw
    obtain ⟨p, x, u, q, rfl, hu⟩ := exists_of_not_reduced hw
    have ht := takeLetter_append_of_adj (x := letterInv x) hu (letterInv x :: q)
    rw [takeLetter_cons_self] at ht
    exact (h _ (shuffle_iff.1 (((shuffle_of_takeLetter ht).cons x).append_left p))).not_step .not

/-- A normal form of the proofs, a class of reduced words, as the set of its words. -/
def ofNormalForm : SimpleGraph.RightAngledArtinGroup.NormalForm G →
    Published2.RightAngledArtin.NormalForm G :=
  Quot.lift (fun w => ⟨{w' | shuffle G w.1 w'}, w.1, reduced_iff.1 w.2, rfl⟩) fun _ _ h =>
    Published2.RightAngledArtin.NormalForm.ext (Set.ext fun _ =>
      ⟨(shuffle_iff.1 h.symm).trans _ _ _, (shuffle_iff.1 h).trans _ _ _⟩)

/-- **Normal forms agree.**  The normal forms of the proofs are the official ones: a class of
reduced words corresponds to the set of all shuffles of one of them. -/
theorem bijective_ofNormalForm : Function.Bijective (ofNormalForm (G := G)) := by
  refine ⟨?_, fun ⟨W, w, hw, h⟩ => ⟨.mk w (reduced_iff.2 hw),
    Published2.RightAngledArtin.NormalForm.ext h.symm⟩⟩
  rintro ⟨w⟩ ⟨w'⟩ h
  have h' : {u | shuffle G w.1 u} = {u | shuffle G w'.1 u} :=
    congrArg Published2.RightAngledArtin.NormalForm.words h
  exact Quot.sound (shuffle_iff.2 (h'.symm.subset (.refl w'.1)))

end Published2.Links.RightAngledArtin
