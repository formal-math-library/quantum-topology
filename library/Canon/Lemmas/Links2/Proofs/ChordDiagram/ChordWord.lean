import Canon.Other.Proofs.FiniteType.ChordDiagram
import Canon.Published2.ChordWord

/-!
# Words of chord diagrams

The proofs on finite type invariants write a chord diagram on a skeleton, numbered circles and
intervals, by the words of the chord names along its components.  The official words are indexed by
any finite types of lines and circles.  For the lines and circles of a skeleton the two notions are
the same, up to the order in which lines and circles are named.

## Main results

* `Published2.Links.ChordWord.wordEquiv`: the words.
* `Published2.Links.ChordWord.equivalent_iff`: words of the same chord diagram.
* `Published2.Links.ChordWord.fourTermEquiv`, `Published2.Links.ChordWord.wordEquiv_insertWord`: the
  configurations of the four-term relation and their diagrams.
-/

namespace Published2.Links.ChordWord

variable (X : Canon.FiniteType.Skeleton) (α : Type*) [DecidableEq α] (n : ℕ)

/-- **The words of chord diagrams agree**: for every skeleton, the words along its components are
the official words along its intervals and circles. -/
def wordEquiv : Canon.FiniteType.ChordWord X α ≃
    Published2.ChordWord (Fin X.numIntervals) (Fin X.numCircles) α where
  toFun w := ⟨w.word ∘ Sum.swap, fun a =>
    ((Equiv.sumComm _ _).sum_comp fun c => (w.word c).count a).trans (w.count_eq_two a)⟩
  invFun w := ⟨w.word ∘ Sum.swap, fun a =>
    ((Equiv.sumComm _ _).sum_comp fun c => (w.word c).count a).trans (w.count_eq_two a)⟩
  left_inv w := Canon.FiniteType.ChordWord.ext (funext fun c => congrArg w.word (Sum.swap_swap c))
  right_inv w := by
    cases w
    simp [Function.comp_def]

variable {X α}

/-- **Two words belong to the same chord diagram in both senses or in none.** -/
theorem equivalent_iff {w v : Canon.FiniteType.ChordWord X α} :
    w.Equivalent v ↔ (wordEquiv X α w).Equivalent (wordEquiv X α v) :=
  exists_congr fun _ => ⟨fun h => ⟨fun l => h (.inr l), fun c => h (.inl c)⟩,
    fun h c => c.casesOn h.2 h.1⟩

/-- If the two words use different names, the names of the first are to be changed to those of the
second. -/
theorem equivalent_iff_exists {β : Type*} [DecidableEq β] {w : Canon.FiniteType.ChordWord X α}
    {v : Canon.FiniteType.ChordWord X β} :
    w.Equivalent v ↔ ∃ e : α ≃ β, (wordEquiv X β (w.relabel e)).Equivalent (wordEquiv X β v) := by
  simp_rw [← equivalent_iff]
  exact ⟨fun h => ⟨h.choose, (w.equivalent_relabel _).symm.trans h⟩,
    fun ⟨e, h⟩ => (w.equivalent_relabel e).trans h⟩

variable (X) in
/-- **The configurations of the four-term relation agree**, for every skeleton. -/
def fourTermEquiv : Canon.FiniteType.FourTermData X n ≃
    Published2.FourTermData (Fin X.numIntervals) (Fin X.numCircles) (Fin n) where
  toFun T :=
    { word := T.word ∘ Sum.swap
      moving := T.movingChord
      fixed := T.fixedChord
      fixed_ne_moving := T.fixedChord_ne_movingChord
      count_moving := ((Equiv.sumComm _ _).sum_comp fun c => (T.word c).count T.movingChord).trans
        ((T.count_eq _).trans (if_pos rfl))
      count_eq_two := fun a ha => ((Equiv.sumComm _ _).sum_comp fun c => (T.word c).count a).trans
        ((T.count_eq _).trans (if_neg ha)) }
  invFun T :=
    { word := T.word ∘ Sum.swap
      movingChord := T.moving
      fixedChord := T.fixed
      fixedChord_ne_movingChord := T.fixed_ne_moving
      count_eq := fun a => ((Equiv.sumComm _ _).sum_comp fun c => (T.word c).count a).trans
        (by
          split_ifs with h
          · exact h ▸ T.count_moving
          · exact T.count_eq_two a h) }
  left_inv T := by
    cases T
    simp [Function.comp_def]
  right_inv T := by
    cases T
    simp [Function.comp_def]

variable {n}

/-- The four diagrams of a configuration agree: putting the free end of the moving chord at a place
gives the same words. -/
theorem wordEquiv_insertWord (T : Canon.FiniteType.FourTermData X n) (c : X.Component) (i : ℕ)
    (hi : i ≤ (T.word c).length) : wordEquiv X (Fin n) (T.insertWord c i hi) =
      (fourTermEquiv X n T).insert c.swap
        ⟨i, Nat.lt_succ_of_le (hi.trans_eq (congrArg (fun c => (T.word c).length)
          (Sum.swap_swap c).symm))⟩ := by
  refine (Published2.ChordWord.mk.injEq ..).mpr (funext fun d => ?_)
  change Function.update T.word c ((T.word c).insertIdx i T.movingChord) d.swap =
    Function.update (T.word ∘ Sum.swap) c.swap ((T.word c.swap.swap).insertIdx i T.movingChord) d
  by_cases hd : d = c.swap
  · subst hd
    simp
  · rw [Function.update_of_ne hd, Function.update_of_ne fun h => hd (by rw [← h, Sum.swap_swap])]
    rfl

end Published2.Links.ChordWord
