import Canon.Lemmas.Links2.Proofs.BorderedKnot.CrossingTables

/-!
# The generators of a word of crossings

The invariance proofs list the generators of a word of crossings by the corners of the crossings and
the occupied intervals above and below. For a window that contains the whole line this is a list of
the generators of the official type `DD` bimodule of the word.

## Main definitions

* `Published2.Links.BorderedKnot.generatorCorners`: the corners of a generator.

## Main results

* `Published2.Links.BorderedKnot.bijOn_gensOf`: the list of the generators.
-/

open _root_.BorderedKnot DDWindow Published2.BorderedKnot

namespace Published2.Links.BorderedKnot

variable {m k : ℕ} {S : Finset ℕ}

/-- In a window that contains the whole line a frame lists the generators with `k` occupied
intervals. -/
theorem bijOn_code {G : List DDWindow.Gen} {Z : Type*} (P : Frame m k 0 m G Z) :
    Set.BijOn P.code Set.univ {g | g ∈ G ∧ count m g.top 0 = k} := by
  refine ⟨fun z _ => ⟨P.code_mem z, ?_⟩, fun z _ z' _ h => ?_, fun g ⟨hg, hk⟩ => ?_⟩
  · refine (count_bitsAt (o := 0) (w := m) (P.top z).1 0).trans (Eq.trans ?_ (P.top z).card)
    exact congrArg _ (Finset.filter_true_of_mem fun t ht => by simpa using (P.top z).le t ht)
  · refine P.ext z z' (congrArg Gen.corners h) (Subtype.ext (Finset.ext fun a => ?_))
    have hb := congrArg (fun g : Gen => bit g.top a) h
    simp only [Frame.code, bit_bitsAt, zero_add, decide_eq_decide] at hb
    exact ⟨fun ha => (hb.1 ⟨(P.top z).le a ha, ha⟩).2, fun ha => (hb.2 ⟨(P.top z').le a ha, ha⟩).2⟩
  · let u : Finset ℕ := (Finset.range (m + 1)).filter fun a => bit g.top a = true
    have hu : u.card = k := by
      rw [← hk, count, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      congr 1
      ext a
      simp [u]
    obtain ⟨z, -, hz⟩ := P.exists_of g hg
      ⟨u, Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, hu⟩⟩
      fun a ha => by simp [u, Nat.lt_succ_of_le ha]
    exact ⟨z, Set.mem_univ z, hz⟩

/-- The corners of a generator of the type `DD` bimodule of a word of crossings, the last crossing
first. -/
def generatorCorners : (st : List (Bool × ℕ)) → (wordDD m k S st).Gen → List Corner
  | [], _ => []
  | x :: st, g => cornerOf x.1 g.1.1 :: generatorCorners st g.1.2

/-- The frame of the type `DD` bimodule of a word of crossings. -/
theorem exists_frame : ∀ st : List (Bool × ℕ), (∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ m) →
    ∃ P : Frame m k 0 m (gensOf m st) (wordDD m k S (shiftWord 0 st)).Gen,
      P.bot = (wordDD m k S (shiftWord 0 st)).left ∧
        (∀ g, complement (P.top g) = (wordDD m k S (shiftWord 0 st)).right g) ∧
          P.corners = generatorCorners (shiftWord 0 st)
  | [], _ => ⟨straightFrame (S := S) (zero_add m).le, rfl, fun _ => rfl, rfl⟩
  | x :: st, hst => by
    obtain ⟨P, hb, ht, hc⟩ := exists_frame st fun y hy => hst y (List.mem_cons_of_mem _ hy)
    let Y : DAOperations m k (upwardBelow (shiftWord 0 st) S) m k S :=
      { Gen := (wordDD m k S (shiftWord 0 st)).Gen
        fintype := inferInstance
        left := (wordDD m k S (shiftWord 0 st)).left
        right := P.top
        maslov := 0
        alexander := 0
        op := 0 }
    refine ⟨Frame.below (Y := Y) P hb (hst x List.mem_cons_self).1 (hst x List.mem_cons_self).2
      (zero_add m).le, rfl, fun g => ht g.1.2, funext fun g => ?_⟩
    exact congrArg (cornerOf x.1 g.1.1 :: ·) (congrFun hc g.1.2)

/-- **The generators of a word of crossings.** The list of the proofs, for a window that contains
the whole line, consists of the generators of the official type `DD` bimodule: a generator is
recorded by its corners and by the occupied intervals above and below the word, where its state in
the second algebra is the complement of the one above. -/
theorem bijOn_gensOf {st : List (Bool × ℕ)} (hst : ∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ m) :
    Set.BijOn (fun g : (wordDD m k S st).Gen => (⟨generatorCorners st g,
        bitsAt 0 m (complement ((wordDD m k S st).right g)).1,
        bitsAt 0 m ((wordDD m k S st).left g).1⟩ : DDWindow.Gen))
      Set.univ {g | g ∈ gensOf m st ∧ count m g.top 0 = k} := by
  have h0 : shiftWord 0 st = st := by simp [shiftWord]
  obtain ⟨P, hb, ht, hc⟩ := exists_frame (k := k) (S := S) st hst
  have h := bijOn_code P
  have hP : P.code = fun g => (⟨generatorCorners (shiftWord 0 st) g,
      bitsAt 0 m (complement ((wordDD m k S (shiftWord 0 st)).right g)).1,
      bitsAt 0 m ((wordDD m k S (shiftWord 0 st)).left g).1⟩ : DDWindow.Gen) := by
    funext g
    have h1 : (complement (complement (P.top g))).1 = (P.top g).1 :=
      Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.1 (P.top g).2).1
    rw [← ht g, h1, ← hb, ← hc, Frame.code]
  rw [hP, h0] at h
  exact h

end Published2.Links.BorderedKnot
