/-
The deframing along some of the circles and the official deframing operators.
-/
import Canon.Lemmas.ChordDiagram.DeframingProjector
import Canon.Lemmas.ChordDiagram.SplitDeframe

/-!
# The deframing along some of the circles

`ChordDiagram.deframeOn R l` deframes the chord diagrams on `k` circles along the circles of a list
`l`: it treats the chords with both feet on one of these circles and leaves the others.  The
official operators are the deframing projector `deframingProjector` for one circle and `deframe` for
all `k` circles.

## Main results

* `Published2.Links.PartialDeframe.deframeOn_singleton`: for one circle the deframing along it is
  the deframing projector.
* `Published2.Links.PartialDeframe.deframeOn_eq_deframe_iff`: for a list without repetition and a
  nonzero ring of coefficients the deframing along the list is `deframe` exactly if every circle is
  in the list.
* `Published2.Links.PartialDeframe.deframeOn_ofWords_eq_deframe`: on a single diagram the two agree
  as soon as each chord with both feet on one circle has them on a circle of the list.
-/

noncomputable section

open ChordDiagram Finset

namespace Published2.Links.PartialDeframe

variable {k : ℕ} (R : Type*) [CommRing R] {l : List (Fin k)}

/-- On a diagram in which every chord with both feet on one circle has them on a circle of the list
`l`, the deframing along `l` is the official deframing. -/
theorem deframeOn_ofWords_eq_deframe (hl : l.Nodup) {w : Fin k → List ℕ} (hw : IsCode w)
    (h : ∀ c a, (w c).count a = 2 → c ∈ l) :
    deframeOn R l (Space.ofWords R w) = deframe R k (Space.ofWords R w) := by
  rw [deframe_eq_deframeOn, deframeOn_ofWords R hl hw,
    deframeOn_ofWords R (List.nodup_finRange k) hw]
  congr 2
  ext a
  simp only [mem_biUnion, List.mem_toFinset, List.mem_finRange, true_and, mem_selfOn]
  exact ⟨fun ⟨c, _, hc⟩ => ⟨c, hc⟩, fun ⟨c, hc⟩ => ⟨c, h c a hc, hc⟩⟩

/-- The deframing along all circles is the official deframing. -/
theorem deframeOn_eq_deframe (hl : l.Nodup) (h : ∀ c, c ∈ l) : deframeOn R l = deframe R k := by
  refine Space.hom_ext fun D => ?_
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [← Space.ofWords_of_isCode R hw]
  exact deframeOn_ofWords_eq_deframe R hl hw fun c _ _ => h c

/-- **One circle.**  For chord diagrams on one circle the deframing along it is the official
deframing projector. -/
theorem deframeOn_singleton : deframeOn R [(0 : Fin 1)] = deframingProjector R :=
  (deframeOn_eq_deframe R (List.nodup_singleton _) fun c => by
    rw [Subsingleton.elim c 0]; exact List.mem_singleton_self 0).trans
    (deframingProjector_eq_deframe R).symm

/-- The code of a single chord with both feet on the circle `c`. -/
def chordOn (c : Fin k) : Fin k → List ℕ := Function.update (fun _ => []) c [0, 0]

theorem chordOn_self (c : Fin k) : chordOn c c = [0, 0] := Function.update_self ..

theorem chordOn_of_ne {c d : Fin k} (h : d ≠ c) : chordOn c d = [] := Function.update_of_ne h ..

theorem isCode_chordOn (c : Fin k) : IsCode (chordOn c) := by
  intro d a ha
  rcases eq_or_ne d c with rfl | hd
  · rw [chordOn_self] at ha
    obtain rfl : a = 0 := by simpa using ha
    rw [Finset.sum_eq_single d (fun e _ he => by rw [chordOn_of_ne he]; rfl)
      fun h => absurd (mem_univ d) h, chordOn_self]
    rfl
  · rw [chordOn_of_ne hd] at ha
    exact absurd ha List.not_mem_nil

/-- **Several circles.**  For a list of circles without repetition and a nonzero ring of
coefficients the deframing along the list is the official deframing exactly if the list contains
every circle. -/
theorem deframeOn_eq_deframe_iff [Nontrivial R] (hl : l.Nodup) :
    deframeOn R l = deframe R k ↔ ∀ c, c ∈ l := by
  refine ⟨fun h c => ?_, deframeOn_eq_deframe R hl⟩
  by_contra hc
  have h1 : deframeOn R l (Space.ofWords R (chordOn c)) = Space.ofWords R (chordOn c) := by
    have h0 : (l.toFinset.biUnion fun d => selfOn d (chordOn c)) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
      obtain ⟨d, hd, had⟩ := mem_biUnion.1 ha
      rw [mem_selfOn, chordOn_of_ne fun h : d = c => hc (h ▸ List.mem_toFinset.1 hd)] at had
      simp at had
    rw [deframeOn_ofWords R hl (isCode_chordOn c), h0]
    simp [isolate_empty]
  have h2 : deframe R k (Space.ofWords R (chordOn c)) = 0 := by
    rw [Space.ofWords_of_isCode R (isCode_chordOn c), deframe_of]
    exact OnCircles.isolateSum_neg_one_eq_zero_of_hasIsolatedChord R
      (OnCircles.hasIsolatedChord_mk (isCode_chordOn c) (a := 0) (s := []) (v := [])
        (chordOn_self c) (by simp))
  have h3 := congrArg (onlyOn R c fun _ => (1 : R))
    (h1.symm.trans ((LinearMap.congr_fun h _).trans h2))
  rw [onlyOn_ofWords R c _ (isCode_chordOn c), onlyWords, if_pos fun d hd => chordOn_of_ne hd,
    map_zero] at h3
  exact one_ne_zero h3

end Published2.Links.PartialDeframe

end
