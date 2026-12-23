/-
The relations among crossings of layered states.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Crossing
import Mathlib.Algebra.Group.End
import Mathlib.Data.List.Basic

/-!
# Braid relations on layered states

* `HandleCalculus.FreeBP.SwapData.cross_comm`: distant crossings commute.
* `HandleCalculus.FreeBP.SwapData.cross_braid`: the braid relation of three positions.
-/

namespace HandleCalculus.FreeBP

/-- No chord at the position `q` stands above the chord at the position `p`. -/
def Above (p q : ℕ) (l : List Chord) : Prop :=
  l.Pairwise fun u v => ¬(Has u q ∧ Has v p)

/-- Relabelling moves the positions compared. -/
theorem above_map {i p q : ℕ} {l : List Chord} :
    Above p q (l.map (relabel i)) ↔
      Above (Equiv.swap i (i + 1) p) (Equiv.swap i (i + 1) q) l := by
  simp only [Above, List.pairwise_map, has_relabel]

/-- A layout without a chord at `q` has `p` above `q`. -/
theorem above_of_not_has {p q : ℕ} {l : List Chord} (h : ∀ u ∈ l, ¬ Has u q) : Above p q l :=
  List.pairwise_of_forall_mem_list fun u hu _ _ e => h u hu e.1

/-- A layout without a chord at `q` has `p` above `q`, whatever its order. -/
theorem above_of_not_has_upper {p q : ℕ} {l : List Chord}
    (h : ∀ u ∈ l, ¬ Has u p) : Above p q l :=
  List.pairwise_of_forall_mem_list fun _ _ v hv e => h v hv e.2

/-- A chord at both positions makes the comparison empty. -/
theorem above_of_mem {p q : ℕ} {l : List Chord} (hl : Good l) {a : Chord} (ha : a ∈ l)
    (hp : Has a p) (hq : Has a q) : Above p q l :=
  hl.apart.imp_of_mem fun hu hv h e =>
    h.ne ((hl.eq_of_has hu ha e.1 hq).trans (hl.eq_of_has hv ha e.2 hp).symm)

/-- In a sorted layout the first listed position is above every other. -/
theorem above_head {p : ℕ} {L : List ℕ} {l : List Chord} (hl : Good l)
    (hs : l.Pairwise fun u v => posKey (p :: L) u ≤ posKey (p :: L) v) (q : ℕ) : Above p q l :=
  (hs.and hl.apart).imp fun {u v} h e => by
    have := h.1
    rw [posKey_cons_of_has e.2, posKey_cons_of_not (fun h' => h.2.not_has h' e.2)] at this
    omega

/-- In a sorted layout the second listed position is above those not met by the first chord. -/
theorem above_second {p r : ℕ} {L : List ℕ} {l : List Chord} (hl : Good l)
    (hs : l.Pairwise fun u v => posKey (p :: r :: L) u ≤ posKey (p :: r :: L) v) {q : ℕ}
    (hq : ∀ u ∈ l, Has u q → ¬ Has u p) : Above r q l :=
  (hs.and hl.apart).imp_of_mem fun {u v} hu _ h e => by
    have := h.1
    rw [posKey_cons_of_not (hq u hu e.1),
      posKey_cons_of_not (fun h' => h.2.not_has h' e.2)] at this
    by_cases hv : Has v p
    · rw [posKey_cons_of_has hv] at this
      omega
    · rw [posKey_cons_of_not hv, posKey_cons_of_has e.2] at this
      omega

/-- A relabelled list keeps places. -/
theorem idxOf_map_relabel (i : ℕ) (l : List Chord) (u : Chord) :
    (l.map (relabel i)).idxOf (relabel i u) = l.idxOf u := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases e : a = u
    · simp [e]
    · simp [List.idxOf_cons_ne _ e, List.idxOf_cons_ne _ ((relabel_injective i).ne e), ih]

/-- A relabelled list has the relabelled members. -/
theorem mem_map_relabel {i : ℕ} {l : List Chord} {u : Chord} :
    u ∈ l.map (relabel i) ↔ relabel i u ∈ l := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
    rwa [relabel_relabel]
  · exact fun h => List.mem_map.2 ⟨_, h, relabel_relabel i u⟩

/-- Relabelling at distant positions fixes a distant pair. -/
theorem relabel_far {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    relabel i (j, j + 1) = (j, j + 1) := by
  simp only [relabel, Equiv.swap_apply_def]
  refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega

/-- Distant relabellings commute. -/
theorem relabel_comm {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) (u : Chord) :
    relabel i (relabel j u) = relabel j (relabel i u) := by
  simp only [relabel, Equiv.swap_apply_def]
  refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega

/-- The two composites of three neighbouring relabellings agree. -/
theorem relabel_braid (i : ℕ) (u : Chord) :
    relabel i (relabel (i + 1) (relabel i u)) =
      relabel (i + 1) (relabel i (relabel (i + 1) u)) := by
  let σ := Equiv.swap i (i + 1)
  let τ := Equiv.swap (i + 1) (i + 1 + 1)
  have e₁ : σ * τ * σ = Equiv.swap i (i + 1 + 1) := by
    simp only [σ, τ]
    rw [Equiv.swap_comm i (i + 1), Equiv.swap_comm (i + 1) (i + 1 + 1),
      Equiv.swap_mul_swap_mul_swap (by omega) (by omega)]
  have e₂ : τ * σ * τ = Equiv.swap i (i + 1 + 1) := by
    simp only [σ, τ]
    rw [Equiv.swap_mul_swap_mul_swap (by omega) (by omega), Equiv.swap_comm]
  have e : σ * τ * σ = τ * σ * τ := e₁.trans e₂.symm
  have key : ∀ p : ℕ, σ (τ (σ p)) = τ (σ (τ p)) := fun p =>
    congrArg (fun f : Equiv.Perm ℕ => f p) e
  exact Prod.ext (key _) (key _)

namespace SwapData

variable {E : Type*} (S : SwapData E)

/-- A crossing at the ends of one chord flips it. -/
theorem crossRaw_of_mem {o : Bool} {i : ℕ} {l : List Chord} {x : E} (h : (i, i + 1) ∈ l) :
    S.crossRaw o i (l, x) = (l, S.flip o (l.idxOf (i, i + 1)) x) :=
  if_pos h

/-- A crossing of two chords relabels. -/
theorem crossRaw_of_not_mem {o : Bool} {i : ℕ} {l : List Chord} {x : E} (h : (i, i + 1) ∉ l) :
    S.crossRaw o i (l, x) = (l.map (relabel i), x) :=
  if_neg h

/-- A crossing between two chords. -/
theorem cross_cls_map {o : Bool} {i : ℕ} {l : List Chord} {x : E} (hv : S.Valid (l, x))
    (h : (i, i + 1) ∉ l) (hok : Above (upper o i) (lower o i) l) :
    S.cross o i (S.cls (l, x)) = S.cls (l.map (relabel i), x) ∧
      S.Valid (l.map (relabel i), x) := by
  have := S.valid_crossRaw (o := o) (i := i) hv
  rw [S.crossRaw_of_not_mem h] at this
  exact ⟨(S.cross_cls hv hok).trans (congrArg S.cls (S.crossRaw_of_not_mem h)), this⟩

/-- A crossing of the ends of one chord. -/
theorem cross_cls_flip {o : Bool} {i : ℕ} {l : List Chord} {x : E} (hv : S.Valid (l, x))
    (h : (i, i + 1) ∈ l) :
    S.cross o i (S.cls (l, x)) = S.cls (l, S.flip o (l.idxOf (i, i + 1)) x) ∧
      S.Valid (l, S.flip o (l.idxOf (i, i + 1)) x) := by
  refine ⟨(S.cross_cls hv (above_of_mem hv.good h ?_ ?_)).trans
    (congrArg S.cls (S.crossRaw_of_mem h)), hv.good, (S.len_flip _ _ _).trans hv.len⟩ <;>
    cases o <;> simp [Has, upper, lower]

/-- The square identity of two chords crossed at distant positions, at one element. -/
def Square (i j k : ℕ) (a b : Chord) : Prop :=
  ∀ x, k + 2 ≤ S.len x →
    S.swap (relabel i a) (relabel i b) k x =
      S.swap (relabel i (relabel j a)) (relabel i (relabel j b)) k
        (S.swap (relabel j b) (relabel j a) k (S.swap a b k x))

/-- Exchanging the sense of the first crossing keeps the square identity. -/
theorem Square.conj_left {i j k : ℕ} {a b : Chord} (hij : i + 2 ≤ j ∨ j + 2 ≤ i)
    (hPj : IsPair (relabel j a) (relabel j b))
    (hPij : IsPair (relabel i (relabel j a)) (relabel i (relabel j b)))
    (h : S.Square i j k (relabel i a) (relabel i b)) : S.Square i j k a b := by
  intro x hx
  have e := h x hx
  simp only [relabel_relabel, ← relabel_comm hij] at e
  rw [e, S.swap_swap hPj (by simp only [S.len_swap]; exact hx),
    S.swap_swap hPij.symm (by simp only [S.len_swap]; exact hx)]

/-- Exchanging the sense of the second crossing keeps the square identity. -/
theorem Square.conj_right {i j k : ℕ} {a b : Chord} (hab : IsPair a b)
    (hPj : IsPair (relabel j a) (relabel j b))
    (h : S.Square i j k (relabel j a) (relabel j b)) : S.Square i j k a b := by
  intro x hx
  have e := h (S.swap (relabel j b) (relabel j a) k (S.swap a b k x))
    (by simp only [S.len_swap]; exact hx)
  simp only [relabel_relabel] at e
  rw [e, S.swap_swap hPj.symm (by simp only [S.len_swap]; exact hx), S.swap_swap hab hx]

/-- Distant relabelling keeps a chord away from joining two neighbours. -/
theorem relabel_ne_pair {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) {u : Chord}
    (hu : u ≠ (j, j + 1)) : relabel i u ≠ (j, j + 1) := fun e => by
  apply hu
  have := congrArg (relabel i) e
  rwa [relabel_relabel, relabel_far h] at this

/-- The square identity for any senses of the two crossings. -/
theorem square_of_senses {a b : Chord} {i j : ℕ} (k : ℕ) {o o' : Bool} (hab : IsPair a b)
    (hij : i + 2 ≤ j ∨ j + 2 ≤ i) (ha : Has a (upper o i)) (hb : Has b (lower o i))
    (hb' : Has b (upper o' j)) (ha' : Has a (lower o' j)) (hi : a ≠ (i, i + 1))
    (hi' : b ≠ (i, i + 1)) (hj : a ≠ (j, j + 1)) (hj' : b ≠ (j, j + 1)) :
    S.Square i j k a b := by
  have hPi := isPair_relabel hab hi hi'
  have hPj := isPair_relabel hab hj hj'
  have hPij : IsPair (relabel i (relabel j a)) (relabel i (relabel j b)) := by
    rw [relabel_comm hij, relabel_comm hij]
    exact isPair_relabel hPi (relabel_ne_pair hij hj) (relabel_ne_pair hij hj')
  have hji : IsPair (relabel j (relabel i a)) (relabel j (relabel i b)) := by
    rw [← relabel_comm hij, ← relabel_comm hij]
    exact hPij
  have hjji : IsPair (relabel i (relabel j (relabel i a)))
      (relabel i (relabel j (relabel i b))) := by
    rw [relabel_comm hij, relabel_comm hij, relabel_relabel, relabel_relabel]
    exact hPj
  cases o <;> cases o' <;>
    simp only [upper, lower, Bool.false_eq_true, if_false, if_true] at ha hb hb' ha'
  · refine Square.conj_left S hij hPj hPij (Square.conj_right S hPi hji ?_)
    exact fun x hx => S.swap_square hji hij
      (by rw [has_relabel_of_ne _ (by omega) (by omega), has_relabel_left]; exact ha)
      (by rw [has_relabel_of_ne _ (by omega) (by omega), has_relabel_right]; exact hb)
      (by rw [has_relabel_left, has_relabel_of_ne _ (by omega) (by omega)]; exact hb')
      (by rw [has_relabel_right, has_relabel_of_ne _ (by omega) (by omega)]; exact ha') hx
  · refine Square.conj_left S hij hPj hPij ?_
    exact fun x hx => S.swap_square hPi hij
      (by rw [has_relabel_left]; exact ha)
      (by rw [has_relabel_right]; exact hb)
      (by rw [has_relabel_of_ne _ (by omega) (by omega)]; exact hb')
      (by rw [has_relabel_of_ne _ (by omega) (by omega)]; exact ha') hx
  · refine Square.conj_right S hab hPj ?_
    exact fun x hx => S.swap_square hPj hij
      (by rw [has_relabel_of_ne _ (by omega) (by omega)]; exact ha)
      (by rw [has_relabel_of_ne _ (by omega) (by omega)]; exact hb)
      (by rw [has_relabel_left]; exact hb')
      (by rw [has_relabel_right]; exact ha') hx
  · exact fun x hx => S.swap_square hab hij ha hb hb' ha' hx

/-- Distant crossings commute on a layout which suits both. -/
theorem cross_comm_of_above {o o' : Bool} {i j : ℕ} {l : List Chord} {x : E}
    (hij : i + 2 ≤ j ∨ j + 2 ≤ i) (hv : S.Valid (l, x))
    (h₁ : Above (upper o i) (lower o i) l) (h₂ : Above (upper o' j) (lower o' j) l) :
    S.cross o' j (S.cross o i (S.cls (l, x))) = S.cross o i (S.cross o' j (S.cls (l, x))) := by
  have hfix : ∀ {m m' : ℕ}, (m + 2 ≤ m' ∨ m' + 2 ≤ m) → ∀ {p : ℕ},
      (p = m' ∨ p = m' + 1) →
      Equiv.swap m (m + 1) p = p := fun h _ hp => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hends : ∀ (o : Bool) (m : ℕ), (upper o m = m ∨ upper o m = m + 1) ∧
      (lower o m = m ∨ lower o m = m + 1) := fun o m => by cases o <;> simp [upper, lower]
  have hmap : ∀ {m m' : ℕ} (o : Bool), (m + 2 ≤ m' ∨ m' + 2 ≤ m) →
      Above (upper o m') (lower o m') l →
      Above (upper o m') (lower o m') (l.map (relabel m)) := fun o h ha => by
    rw [above_map, hfix h (hends o _).1, hfix h (hends o _).2]
    exact ha
  have hpair : ∀ {m m' : ℕ}, (m + 2 ≤ m' ∨ m' + 2 ≤ m) →
      ((m', m' + 1) ∈ l.map (relabel m) ↔ (m', m' + 1) ∈ l) := fun h => by
    rw [mem_map_relabel, relabel_far h]
  have hidx : ∀ {m m' : ℕ}, (m + 2 ≤ m' ∨ m' + 2 ≤ m) →
      (l.map (relabel m)).idxOf (m', m' + 1) = l.idxOf (m', m' + 1) := fun h => by
    conv_lhs => rw [← relabel_far h]
    exact idxOf_map_relabel _ _ _
  by_cases hi : (i, i + 1) ∈ l <;> by_cases hj : (j, j + 1) ∈ l
  · obtain ⟨e, v⟩ := S.cross_cls_flip (o := o) hv hi
    obtain ⟨e', v'⟩ := S.cross_cls_flip (o := o') hv hj
    rw [e, e', (S.cross_cls_flip v hj).1, (S.cross_cls_flip v' hi).1, S.flip_comm]
    · intro h
      have := (List.idxOf_inj hj).1 h
      simp only [Prod.mk.injEq] at this
      omega
    all_goals
      have := hv.len
      have := List.idxOf_lt_length_iff.2 hi
      have := List.idxOf_lt_length_iff.2 hj
      simp only at *
      omega
  · obtain ⟨e, v⟩ := S.cross_cls_flip (o := o) hv hi
    obtain ⟨e', v'⟩ := S.cross_cls_map (o := o') hv hj h₂
    rw [e, e', (S.cross_cls_map v hj h₂).1,
      (S.cross_cls_flip v' ((hpair hij.symm).2 hi)).1, hidx hij.symm]
  · obtain ⟨e, v⟩ := S.cross_cls_map (o := o) hv hi h₁
    obtain ⟨e', v'⟩ := S.cross_cls_flip (o := o') hv hj
    rw [e, e', (S.cross_cls_flip v ((hpair hij).2 hj)).1, hidx hij,
      (S.cross_cls_map v' hi h₁).1]
  · obtain ⟨e, v⟩ := S.cross_cls_map (o := o) hv hi h₁
    obtain ⟨e', v'⟩ := S.cross_cls_map (o := o') hv hj h₂
    rw [e, e', (S.cross_cls_map v (fun h => hj ((hpair hij).1 h)) (hmap o' hij h₂)).1,
      (S.cross_cls_map v' (fun h => hi ((hpair hij.symm).1 h)) (hmap o hij.symm h₁)).1,
      List.map_map, List.map_map]
    exact congrArg (fun f => S.cls (List.map f l, x)) (funext fun u => (relabel_comm hij u).symm)

/-- The chords at the first two listed positions lead a sorted layout. -/
theorem exists_eq_cons_cons {p r : ℕ} {L : List ℕ} {l : List Chord} (hl : Good l)
    (hs : l.Pairwise fun u v => posKey (p :: r :: L) u ≤ posKey (p :: r :: L) v) {a b : Chord}
    (ha : a ∈ l) (hap : Has a p) (hb : b ∈ l) (hbr : Has b r) (hne : a ≠ b) :
    ∃ post, l = a :: b :: post := by
  obtain ⟨c, t, rfl⟩ : ∃ c t, l = c :: t := by
    cases l with
    | nil => exact absurd ha (List.not_mem_nil)
    | cons c t => exact ⟨c, t, rfl⟩
  obtain ⟨hc, ht⟩ := List.pairwise_cons.1 hs
  obtain rfl : c = a := by
    rcases List.mem_cons.1 ha with h | h
    · exact h.symm
    · have := hc a h
      rw [posKey_cons_of_has hap] at this
      by_cases hcp : Has c p
      · exact hl.eq_of_has (by simp) ha hcp hap
      · rw [posKey_cons_of_not hcp] at this
        omega
  have hbt : b ∈ t := (List.mem_cons.1 hb).resolve_left (Ne.symm hne)
  obtain ⟨d, t', rfl⟩ : ∃ d t', t = d :: t' := by
    cases t with
    | nil => exact absurd hbt (List.not_mem_nil)
    | cons d t' => exact ⟨d, t', rfl⟩
  refine ⟨t', ?_⟩
  have hdp : ∀ u ∈ d :: t', ¬ Has u p := fun u hu h =>
    ((List.pairwise_cons.1 hl.apart).1 u hu).not_has hap h
  obtain rfl : d = b := by
    rcases List.mem_cons.1 hbt with h | h
    · exact h.symm
    · have := (List.pairwise_cons.1 ht).1 b h
      rw [posKey_cons_of_not (hdp _ (by simp)), posKey_cons_of_not (hdp b (by simp [h])),
        posKey_cons_of_has hbr] at this
      by_cases hdr : Has d r
      · exact hl.eq_of_has (by simp) (by simp [h]) hdr hbr
      · rw [posKey_cons_of_not hdr] at this
        omega
  rfl

/-- The position of the top chord is above every other. -/
theorem above_of_cons {p q : ℕ} {a : Chord} {t : List Chord} (hl : Good (a :: t))
    (h : Has a p) : Above p q (a :: t) :=
  List.pairwise_cons.2 ⟨fun v hv e => ((List.pairwise_cons.1 hl.apart).1 v hv).not_has h e.2,
    List.pairwise_of_forall_mem_list fun _ _ v hv e =>
      ((List.pairwise_cons.1 hl.apart).1 v hv).not_has h e.2⟩

/-- Distant crossings commute. -/
theorem cross_comm {o o' : Bool} {i j : ℕ} (hij : i + 2 ≤ j ∨ j + 2 ≤ i) {q : S.State}
    (hq : S.IsValid q) : S.cross o' j (S.cross o i q) = S.cross o i (S.cross o' j q) := by
  obtain ⟨⟨l, x⟩, hv, rfl⟩ := hq
  have sorted : ∀ L : List ℕ, ∃ l' y, S.Valid (l', y) ∧ S.cls (l', y) = S.cls (l, x) ∧
      l'.Perm l ∧ l'.Pairwise (fun u v => posKey L u ≤ posKey L v) := fun L =>
    ⟨_, _, S.valid_sorted hv, S.cls_sorted hv, S.sort_perm _ 0 l x, S.sort_sorted _ 0 l x⟩
  by_cases hA : ∀ u ∈ l, Has u (lower o i) → ¬ Has u (upper o' j)
  · obtain ⟨l', y, hv', e, hp, hs⟩ := sorted [upper o' j, upper o i]
    rw [← e]
    exact S.cross_comm_of_above hij hv'
      (above_second hv'.good hs fun u hu => hA u (hp.mem_iff.1 hu))
      (above_head hv'.good hs _)
  by_cases hB : ∀ u ∈ l, Has u (lower o' j) → ¬ Has u (upper o i)
  · obtain ⟨l', y, hv', e, hp, hs⟩ := sorted [upper o i, upper o' j]
    rw [← e]
    exact S.cross_comm_of_above hij hv' (above_head hv'.good hs _)
      (above_second hv'.good hs fun u hu => hB u (hp.mem_iff.1 hu))
  push Not at hA hB
  obtain ⟨b, hbl, hb₁, hb₂⟩ := hA
  obtain ⟨a, hal, ha₂, ha₁⟩ := hB
  obtain ⟨l', y, hv', e, hp, hs⟩ := sorted [upper o i, lower o i]
  rw [← e]
  have hui : upper o i ≠ lower o i := by cases o <;> simp [upper, lower]
  have huj : upper o' j ≠ lower o' j := by cases o' <;> simp [upper, lower]
  have hfar : upper o i ≠ upper o' j ∧ upper o i ≠ lower o' j ∧ lower o i ≠ upper o' j ∧
      lower o i ≠ lower o' j := by
    cases o <;> cases o' <;> simp [upper, lower] <;> omega
  have hne : a ≠ b := by
    rintro rfl
    unfold Has at *
    omega
  obtain ⟨post, rfl⟩ := exists_eq_cons_cons hv'.good hs (hp.mem_iff.2 hal) ha₁
    (hp.mem_iff.2 hbl) hb₁ hne
  have hab : IsPair a b := good_head hv'.good
  have hni : ∀ u : Chord, u ∈ a :: b :: post → u ≠ (i, i + 1) := fun u hu e => by
    have h1 : u = a := hv'.good.eq_of_has hu (by simp)
      (by subst e; cases o <;> simp [Has, upper]) ha₁
    have h2 : u = b := hv'.good.eq_of_has hu (by simp)
      (by subst e; cases o <;> simp [Has, lower]) hb₁
    exact hne (h1.symm.trans h2)
  have hnj : ∀ u : Chord, u ∈ a :: b :: post → u ≠ (j, j + 1) := fun u hu e => by
    have h1 : u = a := hv'.good.eq_of_has hu (by simp)
      (by subst e; cases o' <;> simp [Has, lower]) ha₂
    have h2 : u = b := hv'.good.eq_of_has hu (by simp)
      (by subst e; cases o' <;> simp [Has, upper]) hb₂
    exact hne (h1.symm.trans h2)
  have hi' : (i, i + 1) ∉ a :: b :: post := fun h => hni _ h rfl
  have hj' : (j, j + 1) ∉ a :: b :: post := fun h => hnj _ h rfl
  have hfixi : ∀ {p}, (p = j ∨ p = j + 1) → Equiv.swap i (i + 1) p = p :=
    fun hp => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hfixj : ∀ {p}, (p = i ∨ p = i + 1) → Equiv.swap j (j + 1) p = p :=
    fun hp => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hmi : ∀ {l : List Chord}, (j, j + 1) ∉ l → (j, j + 1) ∉ l.map (relabel i) :=
    fun h h' => by
    rw [mem_map_relabel, relabel_far hij] at h'
    exact h h'
  have hmj : ∀ {l : List Chord}, (i, i + 1) ∉ l → (i, i + 1) ∉ l.map (relabel j) :=
    fun h h' => by
    rw [mem_map_relabel, relabel_far hij.symm] at h'
    exact h h'
  -- the first crossing first
  obtain ⟨e₁, v₁⟩ := S.cross_cls_map (o := o) hv' hi' (above_of_cons hv'.good ha₁)
  simp only [List.map_cons] at e₁ v₁
  have v₁' := Valid.exchange (S := S) (pre := []) v₁
  have hj₁ : (j, j + 1) ∉ relabel i b :: relabel i a :: post.map (relabel i) := by
    have := hmi hj'
    simpa [and_left_comm] using this
  have hb₂' : Has (relabel i b) (upper o' j) := by
    rw [has_relabel, hfixi (by cases o' <;> simp [upper])]
    exact hb₂
  obtain ⟨e₂, v₂⟩ := S.cross_cls_map (o := o') v₁' hj₁ (above_of_cons v₁'.good hb₂')
  -- the second crossing first
  have v₃ := Valid.exchange (S := S) (pre := []) hv'
  have hj₃ : (j, j + 1) ∉ b :: a :: post := by simpa [and_left_comm] using hj'
  obtain ⟨e₄, v₄⟩ := S.cross_cls_map (o := o') v₃ hj₃ (above_of_cons v₃.good hb₂)
  simp only [List.map_cons, List.nil_append, List.length_nil] at e₄ v₄
  have v₄' := Valid.exchange (S := S) (pre := []) v₄
  have hi₄ : (i, i + 1) ∉ relabel j a :: relabel j b :: post.map (relabel j) := by
    have := hmj hi'
    simpa [and_left_comm] using this
  have ha₁' : Has (relabel j a) (upper o i) := by
    rw [has_relabel, hfixj (by cases o <;> simp [upper])]
    exact ha₁
  obtain ⟨e₅, v₅⟩ := S.cross_cls_map (o := o) v₄' hi₄ (above_of_cons v₄'.good ha₁')
  simp only [List.map_cons, List.nil_append, List.length_nil] at e₂ v₂ e₅ v₅
  have x₁ := S.cls_exchange (pre := []) v₁
  have x₂ := S.cls_exchange (pre := []) v₄
  have x₃ := S.cls_exchange (pre := []) hv'
  have x₅ := S.cls_exchange (pre := []) v₅
  simp only [List.nil_append, List.length_nil] at x₁ x₂ x₃ x₅
  rw [e₁, x₁, e₂, x₃, e₄, x₂, e₅, x₅]
  have hlen : 0 + 2 ≤ S.len y := by
    have := hv'.len
    simp only [List.length_cons] at this
    omega
  rw [S.square_of_senses 0 hab hij ha₁ hb₁ hb₂ ha₂ (hni a (by simp)) (hni b (by simp))
    (hnj a (by simp)) (hnj b (by simp)) y hlen]
  simp only [List.map_map, relabel_comm hij]
  exact congrArg (fun f => S.cls (_ :: _ :: List.map f post, _))
    (funext fun u => (relabel_comm hij u).symm)

/-- The braid relation of three neighbouring crossings. -/
theorem cross_braid (i : ℕ) {q : S.State} (hq : S.IsValid q) :
    S.cross true i (S.cross true (i + 1) (S.cross true i q)) =
      S.cross true (i + 1) (S.cross true i (S.cross true (i + 1) q)) := by
  obtain ⟨⟨l₀, x₀⟩, hv₀, rfl⟩ := hq
  rw [← S.cls_sorted (key := posKey [i, i + 1]) hv₀]
  have hv := S.valid_sorted (key := posKey [i, i + 1]) hv₀
  have hs := S.sort_sorted (posKey [i, i + 1]) 0 l₀ x₀
  change List.Pairwise _ (S.sorted (posKey [i, i + 1]) (l₀, x₀)).1 at hs
  generalize S.sorted (posKey [i, i + 1]) (l₀, x₀) = t at hv hs
  obtain ⟨l, x⟩ := t
  simp only at hs
  have hg := hv.good
  have t0 : Equiv.swap i (i + 1) (i + 2) = i + 2 :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have t1 : Equiv.swap (i + 1) (i + 1 + 1) i = i :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have r : ∀ m : ℕ, relabel m (m, m + 1) = (m + 1, m) := fun m => by simp [relabel]
  have r1 : relabel (i + 1) (i, i + 1) = (i, i + 2) := by simp [relabel, t1]
  have r2 : relabel i (i, i + 2) = (i + 1, i + 2) := by simp [relabel, t0]
  have r1' : relabel (i + 1) (i, i + 2) = (i, i + 1) := by simp [relabel, t1]
  have r2' : relabel i (i + 1, i + 2) = (i, i + 2) := by simp [relabel, t0]
  have hnot : ∀ {u w : Chord}, w ∈ l → u ≠ w → (∃ p, Has u p ∧ Has w p) → u ∉ l :=
    fun hw hne ⟨p, hu, hp⟩ h => hne (hg.eq_of_has h hw hu hp)
  by_cases h01 : (i, i + 1) ∈ l
  · -- the ends of one chord at the first two positions
    have h12 : (i + 1, i + 2) ∉ l := hnot h01 (by simp) ⟨i + 1, Or.inl rfl, Or.inr rfl⟩
    have h02 : (i, i + 2) ∉ l := hnot h01 (by simp) ⟨i, Or.inl rfl, Or.inl rfl⟩
    have hab : Above (i + 1) (i + 1 + 1) l :=
      above_second hg hs fun u hu h h' => by
        have := hg.eq_of_has hu h01 h' (Or.inl rfl)
        subst this
        simp [Has] at h
        omega
    have hidx : ∀ m, (l.map (relabel m)).idxOf (relabel m (i, i + 1)) = l.idxOf (i, i + 1) :=
      fun m => idxOf_map_relabel m l _
    obtain ⟨a₁, w₁⟩ := S.cross_cls_flip (o := true) hv h01
    obtain ⟨a₂, w₂⟩ := S.cross_cls_map (o := true) w₁ h12 hab
    have n₁ : (i, i + 1) ∉ l.map (relabel (i + 1)) := by rwa [mem_map_relabel, r1]
    have ab₁ : Above (upper true i) (lower true i) (l.map (relabel (i + 1))) := by
      rw [above_map]
      show Above (Equiv.swap (i + 1) (i + 1 + 1) i)
        (Equiv.swap (i + 1) (i + 1 + 1) (i + 1)) l
      rw [t1, Equiv.swap_apply_left]
      exact above_head hg hs _
    obtain ⟨a₃, -⟩ := S.cross_cls_map (o := true) w₂ n₁ ab₁
    obtain ⟨b₁, u₁⟩ := S.cross_cls_map (o := true) hv h12 hab
    obtain ⟨b₂, u₂⟩ := S.cross_cls_map (o := true) u₁ n₁ ab₁
    have m₁ : (i + 1, i + 1 + 1) ∈ (l.map (relabel (i + 1))).map (relabel i) := by
      rwa [mem_map_relabel, mem_map_relabel, r2', r1']
    obtain ⟨b₃, -⟩ := S.cross_cls_flip (o := true) u₂ m₁
    rw [a₁, a₂, a₃, b₁, b₂, b₃]
    rw [show ((i + 1, i + 1 + 1) : Chord) = relabel i (relabel (i + 1) (i, i + 1)) by
      rw [r1, r2], idxOf_map_relabel, idxOf_map_relabel]
  by_cases h12 : (i + 1, i + 2) ∈ l
  · -- the ends of one chord at the last two positions
    obtain ⟨a₁, w₁⟩ := S.cross_cls_map (o := true) hv h01 (above_head hg hs _)
    have n₁ : (i + 1, i + 1 + 1) ∉ l.map (relabel i) := by
      rw [mem_map_relabel, r2']
      exact hnot h12 (by simp) ⟨i + 2, Or.inr rfl, Or.inr rfl⟩
    have ab₁ : Above (upper true (i + 1)) (lower true (i + 1)) (l.map (relabel i)) := by
      rw [above_map]
      show Above (Equiv.swap i (i + 1) (i + 1)) (Equiv.swap i (i + 1) (i + 2)) l
      rw [t0, Equiv.swap_apply_right]
      exact above_head hg hs _
    obtain ⟨a₂, w₂⟩ := S.cross_cls_map (o := true) w₁ n₁ ab₁
    have m₁ : (i, i + 1) ∈ (l.map (relabel i)).map (relabel (i + 1)) := by
      rwa [mem_map_relabel, mem_map_relabel, r1, r2]
    obtain ⟨a₃, -⟩ := S.cross_cls_flip (o := true) w₂ m₁
    obtain ⟨b₁, u₁⟩ := S.cross_cls_flip (o := true) hv h12
    obtain ⟨b₂, u₂⟩ := S.cross_cls_map (o := true) u₁ h01 (above_head hg hs _)
    obtain ⟨b₃, -⟩ := S.cross_cls_map (o := true) u₂ n₁ ab₁
    rw [a₁, a₂, a₃, b₁, b₂, b₃]
    rw [show ((i, i + 1) : Chord) = relabel (i + 1) (relabel i (i + 1, i + 2)) by
      rw [r2', r1'], idxOf_map_relabel, idxOf_map_relabel]
  by_cases h02 : (i, i + 2) ∈ l
  · by_cases hb : ∃ b ∈ l, Has b (i + 1)
    · -- the middle position belongs to another chord
      obtain ⟨b, hbl, hb⟩ := hb
      have hne : ((i, i + 2) : Chord) ≠ b := by
        rintro rfl
        simp [Has] at hb
      obtain ⟨post, rfl⟩ := exists_eq_cons_cons hg hs h02 (Or.inl rfl) hbl hb hne
      have hab : IsPair (i, i + 2) b := good_head hg
      have hlen : 0 + 2 ≤ S.len x := by
        have := hv.len
        simp only [List.length_cons] at this
        omega
      obtain ⟨a₁, w₁⟩ := S.cross_cls_map (o := true) hv h01 (above_head hg hs _)
      simp only [List.map_cons, r2] at a₁ w₁
      have hpost : ∀ m u, u ∈ post.map (relabel m) → ∀ p,
          (Has (relabel m (i, i + 2)) p ∨ Has (relabel m b) p) → ¬ Has u p := by
        intro m u hu p hp
        obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
        simp only [has_relabel] at hp ⊢
        obtain ⟨hh₁, hh₂⟩ := List.pairwise_cons.1 hg.apart
        rcases hp with hp | hp
        · exact (hh₁ u' (List.mem_cons_of_mem _ hu')).not_has hp
        · exact ((List.pairwise_cons.1 hh₂).1 u' hu').not_has hp
      obtain ⟨a₂, w₂⟩ := S.cross_cls_flip (o := true) (i := i + 1) w₁ (by simp)
      simp only [List.idxOf_cons_self] at a₂ w₂
      have w₂' := Valid.exchange (S := S) (pre := []) w₂
      simp only [List.nil_append, List.length_nil] at w₂'
      have n₂ : (i, i + 1) ∉ relabel i b :: (i + 1, i + 2) :: post.map (relabel i) := by
        intro h
        rcases List.mem_cons.1 h with h | h
        · have := w₂'.good.lt _ (List.mem_cons_self (a := relabel i b))
          have e := congrArg (relabel i) h
          rw [relabel_relabel, r i] at e
          have := hg.lt b hbl
          rw [← e] at this
          dsimp only at this
          omega
        · rcases List.mem_cons.1 h with h | h
          · simp at h
          · exact hpost i _ h i (Or.inr (by rw [has_relabel_left]; exact hb)) (Or.inl rfl)
      obtain ⟨a₃, w₃⟩ := S.cross_cls_map (o := true) w₂' n₂
        (above_of_cons w₂'.good ((has_relabel_left i b).2 hb))
      simp only [List.map_cons, relabel_relabel, r2', List.map_map] at a₃
      have v₁ := Valid.exchange (S := S) (pre := []) hv
      simp only [List.nil_append, List.length_nil] at v₁
      have n₁ : (i + 1, i + 1 + 1) ∉ b :: (i, i + 2) :: post := fun h => h12 (by
        simpa [and_left_comm] using h)
      obtain ⟨b₁, u₁⟩ := S.cross_cls_map (o := true) v₁ n₁ (above_of_cons v₁.good hb)
      simp only [List.map_cons, r1'] at b₁ u₁
      obtain ⟨b₂, u₂⟩ := S.cross_cls_flip (o := true) (i := i) u₁ (by simp)
      have hbne : relabel (i + 1) b ≠ (i, i + 1) := fun e => by
        have e' := congrArg (relabel (i + 1)) e
        rw [relabel_relabel, r1] at e'
        exact hne e'.symm
      simp only [List.idxOf_cons_ne _ hbne, List.idxOf_cons_self] at b₂ u₂
      have u₂' := Valid.exchange (S := S) (pre := []) u₂
      simp only [List.nil_append, List.length_nil] at u₂'
      have n₃ : (i + 1, i + 1 + 1) ∉ (i, i + 1) :: relabel (i + 1) b ::
          post.map (relabel (i + 1)) := by
        intro h
        rcases List.mem_cons.1 h with h | h
        · simp at h
        · rcases List.mem_cons.1 h with h | h
          · have e := congrArg (relabel (i + 1)) h
            rw [relabel_relabel, r] at e
            have := hg.lt b hbl
            rw [← e] at this
            dsimp only at this
            omega
          · exact hpost (i + 1) _ h (i + 1) (Or.inl (by rw [r1']; exact Or.inr rfl)) (Or.inl rfl)
      obtain ⟨b₃, u₃⟩ := S.cross_cls_map (o := true) u₂' n₃
        (above_of_cons u₂'.good (Or.inr rfl))
      simp only [List.map_cons, relabel_relabel, r1, List.map_map] at b₃ u₃
      have xa := S.cls_exchange (pre := []) w₂
      have xb := S.cls_exchange (pre := []) hv
      have xc := S.cls_exchange (pre := []) u₂
      have xd := S.cls_exchange (pre := []) u₃
      simp only [List.nil_append, List.length_nil] at xa xb xc xd
      rw [a₁, a₂, xa, a₃, xb, b₁, b₂, xc, b₃, xd]
      have hid : ∀ m : ℕ, post.map (relabel m ∘ relabel m) = post := fun m => by
        rw [show relabel m ∘ relabel m = id from funext (relabel_relabel m), List.map_id]
      rw [hid, hid]
      congr 1
      refine Prod.ext rfl ?_
      show S.swap (i + 1, i + 2) (relabel i b) 0 (S.flip true 0 x) = _
      have hP' : IsPair (i + 1, i + 2) (relabel i b) := by
        rw [← r2]
        refine isPair_relabel hab (by simp) fun e => h01 (e ▸ hbl)
      rw [← S.flip_swap hP' rfl hlen]
      have := S.flip_braid hab hb hlen
      rw [r2, r1'] at this
      rw [this]
      congr 1
      have hP'' : IsPair (i, i + 1) (relabel (i + 1) b) := by
        rw [← r1']
        refine isPair_relabel hab (by simp) fun e => h12 (e ▸ hbl)
      exact S.flip_swap' hP'' rfl (by rw [S.len_swap]; exact hlen)
    · -- the middle position is free
      simp only [not_exists, not_and] at hb
      have hfree : ∀ m p, Equiv.swap m (m + 1) p = i + 1 →
          ∀ u ∈ l.map (relabel m), ¬ Has u p := by
        intro m p hp u hu
        obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
        rw [has_relabel, hp]
        exact hb u' hu'
      obtain ⟨a₁, w₁⟩ := S.cross_cls_map (o := true) hv h01 (above_head hg hs _)
      have m₁ : (i + 1, i + 1 + 1) ∈ l.map (relabel i) := by rwa [mem_map_relabel, r2']
      obtain ⟨a₂, w₂⟩ := S.cross_cls_flip (o := true) w₁ m₁
      have n₂ : (i, i + 1) ∉ l.map (relabel i) := fun h =>
        hfree i i (by simp) _ h (Or.inl rfl)
      obtain ⟨a₃, -⟩ := S.cross_cls_map (o := true) w₂ n₂
        (above_of_not_has_upper (hfree i i (by simp)))
      obtain ⟨b₁, u₁⟩ := S.cross_cls_map (o := true) hv h12
        (above_of_not_has_upper hb)
      have m₂ : (i, i + 1) ∈ l.map (relabel (i + 1)) := by rwa [mem_map_relabel, r1]
      obtain ⟨b₂, u₂⟩ := S.cross_cls_flip (o := true) u₁ m₂
      have n₃ : (i + 1, i + 1 + 1) ∉ l.map (relabel (i + 1)) := fun h =>
        hfree (i + 1) (i + 1 + 1) (by simp) _ h (Or.inr rfl)
      obtain ⟨b₃, -⟩ := S.cross_cls_map (o := true) u₂ n₃
        (above_of_not_has (hfree (i + 1) (i + 1 + 1) (by simp)))
      rw [a₁, a₂, a₃, b₁, b₂, b₃, List.map_map, List.map_map]
      rw [show relabel i ∘ relabel i = id from funext (relabel_relabel i),
        show relabel (i + 1) ∘ relabel (i + 1) = id from funext (relabel_relabel (i + 1))]
      conv_lhs => rw [show ((i + 1, i + 1 + 1) : Chord) = relabel i (i, i + 2) from r2.symm,
        idxOf_map_relabel]
      conv_rhs => rw [show ((i, i + 1) : Chord) = relabel (i + 1) (i, i + 2) from r1'.symm,
        idxOf_map_relabel]
  -- three different chords
  have ab12 : Above (i + 1) (i + 1 + 1) l := above_second hg hs fun u hu h h' => by
    have := hg.lt u hu
    apply h02
    unfold Has at *
    have : u = (i, i + 2) := Prod.ext (by simp only; omega) (by simp only; omega)
    exact this ▸ hu
  obtain ⟨a₁, w₁⟩ := S.cross_cls_map (o := true) hv h01 (above_head hg hs _)
  have n₁ : (i + 1, i + 1 + 1) ∉ l.map (relabel i) := by rwa [mem_map_relabel, r2']
  obtain ⟨a₂, w₂⟩ := S.cross_cls_map (o := true) w₁ n₁ (by
    rw [above_map]
    show Above (Equiv.swap i (i + 1) (i + 1)) (Equiv.swap i (i + 1) (i + 2)) l
    rw [t0, Equiv.swap_apply_right]
    exact above_head hg hs _)
  have n₂ : (i, i + 1) ∉ (l.map (relabel i)).map (relabel (i + 1)) := by
    rwa [mem_map_relabel, mem_map_relabel, r1, r2]
  obtain ⟨a₃, -⟩ := S.cross_cls_map (o := true) w₂ n₂ (by
    rw [above_map, above_map]
    show Above (Equiv.swap i (i + 1) (Equiv.swap (i + 1) (i + 1 + 1) i))
      (Equiv.swap i (i + 1) (Equiv.swap (i + 1) (i + 1 + 1) (i + 1))) l
    rw [t1, Equiv.swap_apply_left, Equiv.swap_apply_left, t0]
    exact ab12)
  obtain ⟨b₁, u₁⟩ := S.cross_cls_map (o := true) hv h12 ab12
  have n₃ : (i, i + 1) ∉ l.map (relabel (i + 1)) := by rwa [mem_map_relabel, r1]
  obtain ⟨b₂, u₂⟩ := S.cross_cls_map (o := true) u₁ n₃ (by
    rw [above_map]
    show Above (Equiv.swap (i + 1) (i + 1 + 1) i) (Equiv.swap (i + 1) (i + 1 + 1) (i + 1)) l
    rw [t1, Equiv.swap_apply_left]
    exact above_head hg hs _)
  have n₄ : (i + 1, i + 1 + 1) ∉ (l.map (relabel (i + 1))).map (relabel i) := by
    rwa [mem_map_relabel, mem_map_relabel, r2', r1']
  obtain ⟨b₃, -⟩ := S.cross_cls_map (o := true) u₂ n₄ (by
    rw [above_map, above_map]
    show Above (Equiv.swap (i + 1) (i + 1 + 1) (Equiv.swap i (i + 1) (i + 1)))
      (Equiv.swap (i + 1) (i + 1 + 1) (Equiv.swap i (i + 1) (i + 2))) l
    rw [Equiv.swap_apply_right, t0, t1, Equiv.swap_apply_right]
    exact above_head hg hs _)
  rw [a₁, a₂, a₃, b₁, b₂, b₃, List.map_map, List.map_map, List.map_map, List.map_map]
  exact congrArg (fun f => S.cls (List.map f l, x)) (funext fun u => relabel_braid i u)

end SwapData

end HandleCalculus.FreeBP
