/-
The feet of words of chords that may join an edge to itself.
-/
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.SplitFeet
import Canon.Lemmas.Kontsevich.FinalFramedTangleRelabel
import Canon.Lemmas.Kontsevich.Milnor.WordFeet

/-!
# Words of chords that may join an edge to itself

A chord from a point of a string link to the push-off of this point joins an edge of the string
picture to itself. In the list of the feet of a word along the strings the two feet of such a chord
are neighbours. This file describes the lists of the feet of all words by their order, and the
effect of exchanging the names of the two feet of some of the chords.

## Main results

* `Kontsevich.PushOff.eq_wordFeet`: the lists of the feet of a word are determined by their order.
* `Kontsevich.PushOff.keepFeet_wordFeet`: the feet of a family of the chords of a word.
* `Kontsevich.PushOff.ofFeet_flipChords`: the class of a diagram with renamed feet.
-/

noncomputable section

namespace Kontsevich.PushOff

open FurtherTheory.StringLinkIntegral Milnor Milnor.StringPicture stringLinkIntegral

variable {m a d : ℕ} {M : StringPicture m}

/-- The order of the feet of a word along the strings, also for chords that join an edge to
itself. -/
def FootLT (M : StringPicture m) (w : Fin d → Fin M.c × Fin M.c) (f g : Fin d × Bool) : Prop :=
  M.footEdge w f < M.footEdge w g ∨ (M.footEdge w f = M.footEdge w g ∧
    if M.up (M.footEdge w f) then toLex g < toLex f else toLex f < toLex g)

theorem FootLT.asymm {w : Fin d → Fin M.c × Fin M.c} {f g : Fin d × Bool} (h : FootLT M w f g) :
    ¬ FootLT M w g f := by
  rintro (h' | ⟨he, h'⟩)
  · rcases h with h | ⟨h, -⟩
    · exact lt_asymm h h'
    · exact h'.ne h.symm
  · rcases h with h | ⟨-, h⟩
    · exact h.ne he.symm
    · rw [he] at h'
      split_ifs at h h'
      · exact lt_asymm h h'
      · exact lt_asymm h h'

/-- The feet of a word are listed in their order along the strings. -/
theorem pairwise_wordFeet (w : Fin d → Fin M.c × Fin M.c) (i : Fin m) :
    (M.wordFeet w i).Pairwise (FootLT M w) := by
  unfold StringPicture.wordFeet
  rw [List.pairwise_flatMap]
  constructor
  · intro e _
    have h1 : ((allFeet d).filter fun f => M.footEdge w f = e).Pairwise
        fun f g => toLex f < toLex g := by
      refine ((pairwise_allFeet d).filter _).imp fun {f g} h => Prod.Lex.toLex_lt_toLex.2 ?_
      exact h.imp_right fun h => ⟨h.1, by rw [h.2.1, h.2.2]; exact Bool.false_lt_true⟩
    have h2 : (M.edgeFeet w e).Pairwise
        fun f g => if M.up e then toLex g < toLex f else toLex f < toLex g := by
      unfold edgeFeet
      cases hup : M.up e
      · simpa using h1
      · simpa [List.pairwise_reverse] using h1
    refine h2.imp_of_mem fun {f g} hf hg h => ?_
    rw [mem_edgeFeet] at hf hg
    exact Or.inr ⟨hf.trans hg.symm, by rw [hf]; exact h⟩
  · refine ((List.pairwise_lt_finRange M.c).filter _).imp fun {x y} hxy f hf g hg => ?_
    rw [mem_edgeFeet] at hf hg
    exact Or.inl (by rw [hf, hg]; exact hxy)

/-- The lists of the feet of a word are the only lists of its feet on each strand in their order
along it. -/
theorem eq_wordFeet {w : Fin d → Fin M.c × Fin M.c} {W : Fin m → List (Fin d × Bool)}
    (hmem : ∀ i f, f ∈ W i ↔ M.strand (M.footEdge w f) = i)
    (hord : ∀ i, (W i).Pairwise (FootLT M w)) : W = M.wordFeet w := by
  funext i
  have hnd : (W i).Nodup := (hord i).imp fun {f g} h hfg => by
    subst hfg
    exact h.asymm h
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hba hab.asymm) (hord i)
    (pairwise_wordFeet w i) ?_
  rw [List.perm_ext_iff_of_nodup hnd (nodup_wordFeet w i)]
  intro f
  rw [hmem, mem_wordFeet]

/-- The feet of a family of chords of a word are the feet of the word of this family. -/
theorem keepFeet_wordFeet (w : Fin d → Fin M.c × Fin M.c) (f : Fin a ↪ Fin d)
    (hf : StrictMono f) : keepFeet f (M.wordFeet w) = M.wordFeet fun i => w (f i) := by
  classical
  have he : ∀ g : Fin a × Bool,
      M.footEdge w (familyFoot f g) = M.footEdge (fun i => w (f i)) g := fun g => rfl
  have hlt : ∀ g g' : Fin a × Bool,
      toLex (familyFoot f g) < toLex (familyFoot f g') ↔ toLex g < toLex g' := fun g g' => by
    rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
    simp only [familyFoot_apply, hf.lt_iff_lt, f.injective.eq_iff]
  refine eq_wordFeet (fun i g => ?_) fun i => ?_
  · rw [mem_keepFeet_iff, mem_wordFeet, he]
  · have h := (pairwise_wordFeet w i).filter (fun g => decide (g.1 ∈ Set.range f))
    rw [← map_familyFoot_keepFeet, List.pairwise_map] at h
    refine h.imp fun {g g'} hg => ?_
    unfold FootLT at hg ⊢
    rwa [he, he, hlt, hlt] at hg

/-! ### Exchanging the names of the feet of some chords -/

/-- The exchange of the names of the two feet of the chords chosen by `s`. -/
def flipChords (s : Fin d → Bool) : Equiv.Perm (Fin d × Bool) :=
  Function.Involutive.toPerm (fun f => (f.1, xor f.2 (s f.1))) fun f => by simp

theorem flipChords_apply (s : Fin d → Bool) (f : Fin d × Bool) :
    flipChords s f = (f.1, xor f.2 (s f.1)) := rfl

theorem flipChords_flipChords (s : Fin d → Bool) (f : Fin d × Bool) :
    flipChords s (flipChords s f) = f := by
  simp [flipChords_apply]

/-- The class of a chord diagram does not change when the names of the two feet of some of its
chords are exchanged. -/
theorem ofFeet_flipChords (s : Fin d → Bool) (W : Fin m → List (Fin d × Bool)) :
    ofFeet (fun i => (W i).map (flipChords s)) = ofFeet W :=
  finalFramedTangleIntegral.ofFeet_map (fun _ => Jacobi.SiteKind.interval) (flipChords s)
    (fun f => by simp [flipChords_apply]) W

/-- The deframing of a chord diagram does not change when the names of the two feet of some of its
chords are exchanged. -/
theorem deframed_flipChords (s : Fin d → Bool) {W : Fin m → List (Fin d × Bool)}
    (hW : IsFeetCode W) : deframed (fun i => (W i).map (flipChords s)) = deframed W := by
  rw [← deframe_ofFeet hW, ← deframe_ofFeet
    (finalFramedTangleIntegral.isFeetCode_map (flipChords s) hW), ofFeet_flipChords]

end Kontsevich.PushOff

end
