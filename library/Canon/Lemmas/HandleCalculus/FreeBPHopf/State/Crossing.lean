/-
The crossing of two neighbouring positions on layered states.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Quotient
import Mathlib.Data.List.Nodup

/-!
# Crossings on layered states

The crossing of the positions `i` and `i + 1` relabels a layout in which the strand that passes
over belongs to the higher chord, and flips the chord that has both ends there.

* `HandleCalculus.FreeBP.SwapData.cross`: the crossing on states; `cross_cls` computes it on any
  layout with that height order.
* `HandleCalculus.FreeBP.SwapData.cross_not_cross`: opposite crossings cancel.
-/

namespace HandleCalculus.FreeBP

/-- The position entering the crossing as the upper strand. -/
def upper (o : Bool) (i : ℕ) : ℕ := if o then i else i + 1

/-- The position entering the crossing as the lower strand. -/
def lower (o : Bool) (i : ℕ) : ℕ := if o then i + 1 else i

/-- No chord at the lower position stands above the chord at the upper position. -/
def UpperFirst (o : Bool) (i : ℕ) (l : List Chord) : Prop :=
  l.Pairwise fun u v => ¬(Has u (lower o i) ∧ Has v (upper o i))

/-- The ends of a relabelled chord. -/
theorem has_relabel (i j : ℕ) (u : Chord) :
    Has (relabel i u) j ↔ Has u (Equiv.swap i (i + 1) j) := by
  simp only [Has, relabel, Equiv.swap_apply_eq_iff]

/-- Relabelling keeps the ends away from the two positions. -/
theorem has_relabel_of_ne {i j : ℕ} (u : Chord) (h : j ≠ i) (h' : j ≠ i + 1) :
    Has (relabel i u) j ↔ Has u j := by
  rw [has_relabel, Equiv.swap_apply_of_ne_of_ne h h']

/-- A relabelled chord ends on the left where it ended on the right. -/
theorem has_relabel_left (i : ℕ) (u : Chord) : Has (relabel i u) i ↔ Has u (i + 1) := by
  rw [has_relabel, Equiv.swap_apply_left]

/-- A relabelled chord ends on the right where it ended on the left. -/
theorem has_relabel_right (i : ℕ) (u : Chord) : Has (relabel i u) (i + 1) ↔ Has u i := by
  rw [has_relabel, Equiv.swap_apply_right]

/-- A relabelled chord keeps its orientation unless it joins the two positions. -/
theorem relabel_lt {i : ℕ} {u : Chord} (h : u.1 < u.2) (hne : u ≠ (i, i + 1)) :
    (relabel i u).1 < (relabel i u).2 := by
  have : ¬(u.1 = i ∧ u.2 = i + 1) := fun e => hne (Prod.ext e.1 e.2)
  simp only [relabel, swap_succ_apply]
  split_ifs <;> omega

/-- Relabelled chords stay apart. -/
theorem apart_relabel {i : ℕ} {u v : Chord} (h : ChordApart u v) :
    ChordApart (relabel i u) (relabel i v) := by
  simpa [ChordApart, relabel] using h

/-- A relabelled layout is a layout. -/
theorem good_relabel {i : ℕ} {l : List Chord} (h : Good l) (hn : (i, i + 1) ∉ l) :
    Good (l.map (relabel i)) := by
  refine ⟨fun u hu => ?_, List.pairwise_map.2 (h.apart.imp apart_relabel)⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
  exact relabel_lt (h.lt v hv) fun e => hn (e ▸ hv)

/-- A relabelled pair is a pair. -/
theorem isPair_relabel {i : ℕ} {a b : Chord} (h : IsPair a b) (ha : a ≠ (i, i + 1))
    (hb : b ≠ (i, i + 1)) : IsPair (relabel i a) (relabel i b) :=
  ⟨relabel_lt h.left ha, relabel_lt h.right hb, apart_relabel h.apart⟩

/-- A relabelling keeps the relative position of two chords unless they meet at both positions. -/
theorem sameConfig_relabel {i : ℕ} {a b : Chord} (h : IsPair a b)
    (h₁ : ¬(Has a i ∧ Has b (i + 1))) (h₂ : ¬(Has a (i + 1) ∧ Has b i)) :
    SameConfig a b (relabel i a) (relabel i b) := by
  obtain ⟨ha, hb, hab⟩ := h
  simp only [Has, ChordApart] at h₁ h₂ hab
  simp only [SameConfig, relabel, swap_succ_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

/-- An exchange of two other chords keeps the place of a chord. -/
theorem idxOf_exchange {a b w : Chord} (pre post : List Chord) (ha : w ≠ a) (hb : w ≠ b) :
    (pre ++ b :: a :: post).idxOf w = (pre ++ a :: b :: post).idxOf w := by
  simp [List.idxOf_append, Ne.symm ha, Ne.symm hb]

/-- The place of a chord after a given prefix. -/
theorem idxOf_middle {a : Chord} {pre : List Chord} (post : List Chord) (h : a ∉ pre) :
    (pre ++ a :: post).idxOf a = pre.length := by
  simp [List.idxOf_append, h]

/-- An exchange keeps the upper strand higher unless it raises the lower one. -/
theorem UpperFirst.swap {o : Bool} {i : ℕ} {pre : List Chord} {a b : Chord} {post : List Chord}
    (h : UpperFirst o i (pre ++ a :: b :: post))
    (hba : ¬(Has b (lower o i) ∧ Has a (upper o i))) :
    UpperFirst o i (pre ++ b :: a :: post) := by
  simp only [UpperFirst, List.pairwise_append, List.pairwise_cons, List.mem_cons] at h ⊢
  obtain ⟨h1, ⟨h2, h3, h4⟩, h5⟩ := h
  refine ⟨h1, ⟨?_, fun v hv => h2 v (Or.inr hv), h4⟩, ?_⟩
  · rintro v (rfl | hv)
    · exact hba
    · exact h3 v hv
  · rintro u hu v (rfl | rfl | hv)
    · exact h5 u hu _ (Or.inr (Or.inl rfl))
    · exact h5 u hu _ (Or.inl rfl)
    · exact h5 u hu v (Or.inr (Or.inr hv))

namespace SwapData

variable {E : Type*} (S : SwapData E)

/-- The crossing of a layout: relabelled, or flipped at the chord with both ends there. -/
def crossRaw (o : Bool) (i : ℕ) (s : Raw E) : Raw E :=
  if (i, i + 1) ∈ s.1 then (s.1, S.flip o (s.1.idxOf (i, i + 1)) s.2)
  else (s.1.map (relabel i), s.2)

/-- The crossing of the positions `i` and `i + 1` on states, `o` telling whether the strand from
the left passes over. -/
def cross (o : Bool) (i : ℕ) : S.State → S.State :=
  S.liftKey [upper o i, lower o i] fun s => S.cls (S.crossRaw o i s)

/-- A crossed layout is valid. -/
theorem valid_crossRaw {o : Bool} {i : ℕ} {s : Raw E} (h : S.Valid s) :
    S.Valid (S.crossRaw o i s) := by
  unfold crossRaw
  split
  next => exact ⟨h.good, (S.len_flip _ _ _).trans h.len⟩
  next hn => exact ⟨good_relabel h.good hn, h.len.trans (List.length_map _).symm⟩

/-- The crossing ignores exchanges which keep the upper strand higher. -/
theorem crossRaw_exchange {o : Bool} {i : ℕ} {pre : List Chord} {a b : Chord} {post : List Chord}
    {x : E} (h : S.Valid (pre ++ a :: b :: post, x))
    (hok : UpperFirst o i (pre ++ a :: b :: post)) (ha : ¬ Has a (upper o i)) :
    UpperFirst o i (pre ++ b :: a :: post) ∧
      S.cls (S.crossRaw o i (pre ++ b :: a :: post, S.swap a b pre.length x)) =
        S.cls (S.crossRaw o i (pre ++ a :: b :: post, x)) := by
  refine ⟨hok.swap fun e => ha e.2, ?_⟩
  have hab : IsPair a b := by
    refine h.good.isPair (by simp) (by simp) ?_
    have := h.good.nodup
    simp [List.nodup_append] at this
    tauto
  have hlen : pre.length + 2 ≤ S.len x := by
    have := h.len
    simp only [List.length_append, List.length_cons] at this
    omega
  have hperm : (pre ++ b :: a :: post).Perm (pre ++ a :: b :: post) :=
    (List.Perm.swap a b post).append_left pre
  have hm : (i, i + 1) ∈ pre ++ b :: a :: post ↔ (i, i + 1) ∈ pre ++ a :: b :: post :=
    hperm.mem_iff
  by_cases hi : (i, i + 1) ∈ pre ++ a :: b :: post
  · simp only [crossRaw, hm, hi, if_true]
    have hia : (i, i + 1) ≠ a := by
      rintro rfl
      exact ha (by cases o <;> simp [Has, upper])
    rw [S.cls_exchange (x := S.flip o ((pre ++ a :: b :: post).idxOf (i, i + 1)) x)
      ⟨h.good, (S.len_flip _ _ _).trans h.len⟩]
    congr 1
    refine Prod.ext rfl ?_
    by_cases hib : (i, i + 1) = b
    · subst hib
      have hnd := h.good.nodup
      simp [List.nodup_append] at hnd
      have hbpre : (i, i + 1) ∉ pre := fun hm => by
        have := hnd.2.2 i (i + 1) hm
        simp at this
      rw [idxOf_middle _ hbpre, show pre ++ a :: (i, i + 1) :: post =
        (pre ++ [a]) ++ (i, i + 1) :: post by simp, idxOf_middle _ (by simp [hbpre, hia])]
      simp only [List.length_append, List.length_singleton]
      exact S.flip_swap' hab.symm rfl hlen
    · rw [idxOf_exchange pre post hia hib]
      have hj : (pre ++ a :: b :: post).idxOf (i, i + 1) < (pre ++ a :: b :: post).length :=
        List.idxOf_lt_length_iff.2 hi
      have hw := List.getElem_idxOf hj
      have hl := h.len
      simp only at hl
      refine S.flip_swap_far hab ?_ ?_ (by omega) hlen
      · intro e
        exact hia (hw.symm.trans (by simp [e]))
      · intro e
        exact hib (hw.symm.trans (by simp [e, List.getElem_append_right]))
  · simp only [crossRaw, hm, hi, if_false, List.map_append, List.map_cons]
    have hne : ∀ u ∈ pre ++ a :: b :: post, u ≠ (i, i + 1) := fun u hu e => hi (e ▸ hu)
    have ha' : a ≠ (i, i + 1) := hne a (by simp)
    have hb' : b ≠ (i, i + 1) := hne b (by simp)
    have hp := isPair_relabel hab ha' hb'
    have hcomb : ¬(Has a (lower o i) ∧ Has b (upper o i)) := by
      have := (List.pairwise_append.1 hok).2.1
      exact (List.pairwise_cons.1 this).1 b (by simp)
    have hv : S.Valid (pre.map (relabel i) ++ relabel i a :: relabel i b :: post.map (relabel i),
        x) := by
      have := S.valid_crossRaw (o := o) (i := i) h
      simpa [crossRaw, hi] using this
    have hc : S.swap (relabel i a) (relabel i b) = S.swap a b := by
      refine (S.swap_congr hab hp (sameConfig_relabel hab ?_ ?_)).symm
      · cases o
        · exact hcomb
        · exact fun e => ha e.1
      · cases o
        · exact fun e => ha e.1
        · exact hcomb
    have e := S.cls_exchange hv
    rw [hc, List.length_map] at e
    exact e.symm

/-- The crossing may be computed on every layout whose upper strand is higher. -/
theorem cross_cls {o : Bool} {i : ℕ} {s : Raw E} (hs : S.Valid s) (hok : UpperFirst o i s.1) :
    S.cross o i (S.cls s) = S.cls (S.crossRaw o i s) :=
  S.liftKey_cls (UpperFirst o i)
    (fun _ _ _ _ _ hv hk hp => S.crossRaw_exchange hv hk fun ha => by
      rw [posKey_cons_of_has ha] at hp
      exact absurd hp (Nat.not_lt_zero _))
    hs hok

/-- In a layout sorted for the crossing the upper strand is higher. -/
theorem upperFirst_sorted {o : Bool} {i : ℕ} {s : Raw E} (hs : S.Valid s) :
    UpperFirst o i (S.sorted (posKey [upper o i, lower o i]) s).1 := by
  have hp := S.sort_sorted (posKey [upper o i, lower o i]) 0 s.1 s.2
  have hv : S.Valid (S.sorted (posKey [upper o i, lower o i]) s) := S.valid_sorted hs
  refine (hp.and hv.good.apart).imp fun {u v} h e => ?_
  have hu : ¬ Has u (upper o i) := fun h' => h.2.not_has h' e.2
  have := h.1
  rw [posKey_cons_of_has e.2, posKey_cons_of_not hu] at this
  omega

/-- Opposite crossings of the same positions cancel. -/
theorem cross_not_cross {o : Bool} {i : ℕ} {q : S.State} (hq : S.IsValid q) :
    S.cross (!o) i (S.cross o i q) = q := by
  obtain ⟨s, hs, rfl⟩ := hq
  rw [← S.cls_sorted (key := posKey [upper o i, lower o i]) hs]
  have hok := S.upperFirst_sorted (o := o) (i := i) hs
  have hv := S.valid_sorted (key := posKey [upper o i, lower o i]) hs
  generalize S.sorted (posKey [upper o i, lower o i]) s = t at hv hok
  obtain ⟨l, x⟩ := t
  have hv' := S.valid_crossRaw (o := o) (i := i) hv
  rw [S.cross_cls hv hok]
  by_cases hi : (i, i + 1) ∈ l
  · simp only [crossRaw, if_pos hi] at hv' ⊢
    rw [S.cross_cls hv' ?_]
    · simp only [crossRaw, if_pos hi]
      congr 2
      refine S.flip_flip ?_
      have := hv.len
      have := List.idxOf_lt_length_iff.2 hi
      simp only at *
      omega
    · refine (hv.good.apart).imp_of_mem fun {u v} hu hv' h e => ?_
      have hw : Has ((i, i + 1) : Chord) (lower (!o) i) := by cases o <;> simp [Has, lower]
      have hw' : Has ((i, i + 1) : Chord) (upper (!o) i) := by cases o <;> simp [Has, upper]
      exact h.ne ((hv.good.eq_of_has hu hi e.1 hw).trans (hv.good.eq_of_has hv' hi e.2 hw').symm)
  · simp only [crossRaw, if_neg hi] at hv' ⊢
    have hn : (i, i + 1) ∉ l.map (relabel i) := by
      intro h
      obtain ⟨u, hu, e⟩ := List.mem_map.1 h
      have := hv.good.lt u hu
      have e' : relabel i (relabel i u) = relabel i (i, i + 1) := congrArg (relabel i) e
      rw [relabel_relabel] at e'
      simp only [relabel, Equiv.swap_apply_left, Equiv.swap_apply_right] at e'
      subst e'
      simp only at this
      omega
    rw [S.cross_cls hv' ?_]
    · simp only [crossRaw, if_neg hn, List.map_map]
      have : relabel i ∘ relabel i = id := funext (relabel_relabel i)
      rw [this, List.map_id]
    · refine List.pairwise_map.2 (hok.imp fun {u v} h e => h ?_)
      cases o <;>
        simp only [upper, lower, Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true,
          if_false, has_relabel_left, has_relabel_right] at e ⊢ <;>
        exact e

end SwapData

end HandleCalculus.FreeBP
