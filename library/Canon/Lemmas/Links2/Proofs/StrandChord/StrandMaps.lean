import Canon.Lemmas.Links2.Proofs.StrandChord.ChordSeries
import Canon.Other.Proofs.FiniteType.ChordOperations
import Canon.StrandChord.Completion

/-!
# Deleting, doubling and permuting the strands of chord diagrams

The proofs pull chord diagrams back along a map `f` of strands, replacing each strand by the strands
over it and summing over the lifts of the chord ends, and they move strands along an injection. Both
are cases of the official cabling map `StrandChord.ChordAlgebra.pull`. In particular the deletion,
the doubling and the permutation of strands of the proofs are the official ones, on framed chord
diagrams with `n` chords and on series of chord diagrams.

## Main statements

* `Published2.Links.StrandWords.ofFramed_pullStrands`, `chordSeriesEquiv_pullStrands`: pulling back
  along a map of strands is the cabling map.
* `Published2.Links.StrandWords.ofFramed_extendStrands`, `chordSeriesEquiv_extendStrands`: moving
  the strands along an injection is a cabling map.
* `Published2.Links.StrandWords.chordSeriesEquiv_deleteStrand`, `chordSeriesEquiv_doubleStrand`,
  `chordSeriesEquiv_permuteStrands`: the operations on series.
* `Published2.Links.StrandWords.ofFramedCompleted_deleteStrand`, `ofFramedCompleted_permuteStrands`:
  the operations on framed chord diagrams.
-/

noncomputable section

namespace Published2.Links.StrandWords

open StrandChord StrandChord.Diagram
open Canon.FiniteType (Skeleton ChordWord FramedChordSpace liftEnds)

section LiftEnds

variable {ι κ β : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ] [DecidableEq β] {f : κ → ι}

omit [DecidableEq β] in
theorem mem_of_mem_liftEnds {E : List (ι × β)} {v : κ → List β} (hv : v ∈ liftEnds f E) {j : κ}
    {b : β} (hb : b ∈ v j) : (f j, b) ∈ E := by
  induction E generalizing v with
  | nil =>
    rw [liftEnds, Multiset.mem_singleton] at hv
    subst hv
    exact absurd hb List.not_mem_nil
  | cons e E ih =>
    obtain ⟨s, a⟩ := e
    simp only [liftEnds, Multiset.mem_bind, Multiset.mem_map] at hv
    obtain ⟨w, hw, i, hi, rfl⟩ := hv
    have hi : f i = s := by simpa using hi
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact List.mem_cons.2 (Or.inl (by rw [hi]))
      · exact List.mem_cons_of_mem _ (ih hw hb)
    · rw [Function.update_of_ne hji] at hb
      exact List.mem_cons_of_mem _ (ih hw hb)

omit [DecidableEq β] in
/-- Different choices of strands for the ends give different words. -/
theorem nodup_liftEnds {E : List (ι × β)} (hE : E.Nodup) : (liftEnds f E).Nodup := by
  induction E with
  | nil => exact Multiset.nodup_singleton _
  | cons e E ih =>
    obtain ⟨s, a⟩ := e
    obtain ⟨ha, hE⟩ := List.nodup_cons.1 hE
    rw [liftEnds, Multiset.nodup_bind]
    refine ⟨fun w _ => ?_, Multiset.Nodup.pairwise ?_ (ih hE)⟩
    · refine Multiset.Nodup.map (fun i j hij => ?_) (Finset.nodup _)
      by_contra hne
      have h := congrFun hij i
      simp only [Function.update_self, Function.update_of_ne hne] at h
      simpa using congrArg List.length h
    · intro w hw w' hw' hne
      rw [Function.onFun, Multiset.disjoint_left]
      intro v hv hv'
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hv
      obtain ⟨j, hj, hij⟩ := Multiset.mem_map.1 hv'
      have hi : f i = s := by simpa using hi
      by_cases h : i = j
      · subst h
        refine hne (funext fun k => ?_)
        have hk := congrFun hij k
        by_cases hki : k = i
        · subst hki
          simpa using hk.symm
        · simpa [hki] using hk.symm
      · have hk := congrFun hij i
        rw [Function.update_self, Function.update_of_ne h] at hk
        exact ha (hi ▸ mem_of_mem_liftEnds hw' (hk ▸ List.mem_cons_self))

/-- The words that `liftEnds` lists are given by a choice of a strand for every end. -/
theorem mem_liftEnds_iff {E : List (ι × β)} (hE : E.Nodup) {v : κ → List β} :
    v ∈ liftEnds f E ↔ ∃ g : ι × β → Option κ, (∀ e ∈ E, ∃ j, g e = some j ∧ f j = e.1) ∧
      ∀ j, v j = (E.filter fun e => g e = some j).map Prod.snd := by
  induction E generalizing v with
  | nil =>
    rw [liftEnds, Multiset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨fun _ => none, by simp, fun _ => rfl⟩
    · rintro ⟨g, -, hv⟩
      exact funext hv
  | cons e E ih =>
    obtain ⟨s, a⟩ := e
    obtain ⟨ha, hE⟩ := List.nodup_cons.1 hE
    simp only [liftEnds, Multiset.mem_bind, Multiset.mem_map]
    constructor
    · rintro ⟨w, hw, i, hi, rfl⟩
      have hi : f i = s := by simpa using hi
      obtain ⟨g, hg, hgw⟩ := (ih hE).1 hw
      have hne : ∀ e ∈ E, e ≠ (s, a) := fun e he h => ha (h ▸ he)
      refine ⟨Function.update g (s, a) (some i), ?_, fun j => ?_⟩
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨i, Function.update_self _ _ _, hi⟩
        · rw [Function.update_of_ne (hne e he)]
          exact hg e he
      · have hfilter : E.filter (fun e => Function.update g (s, a) (some i) e = some j) =
            E.filter fun e => g e = some j :=
          List.filter_congr fun e he => by rw [Function.update_of_ne (hne e he)]
        rw [List.filter_cons, Function.update_self, hfilter]
        by_cases hji : j = i
        · subst hji
          simp [hgw]
        · simp [hji, Ne.symm hji, hgw]
    · rintro ⟨g, hg, hv⟩
      obtain ⟨i, hi, his⟩ := hg _ List.mem_cons_self
      refine ⟨fun j => (E.filter fun e => g e = some j).map Prod.snd,
        (ih hE).2 ⟨g, fun e he => hg e (List.mem_cons_of_mem _ he), fun _ => rfl⟩, i,
        by simpa using his, funext fun j => ?_⟩
      rw [hv, List.filter_cons, hi]
      by_cases hji : j = i
      · subst hji
        simp
      · simp [hji, Ne.symm hji]

end LiftEnds

section Lifts

variable {α : Type*} [DecidableEq α] {m m' n : ℕ} {L : Fin m → List (ℕ × α)}

/-- The ends of words with heights, strand by strand. -/
def endsOf (L : Fin m → List (ℕ × α)) : List (Fin m × (ℕ × α)) :=
  (List.finRange m).flatMap fun s => (L s).map fun p => (s, p)

omit [DecidableEq α] in
theorem mem_endsOf {s : Fin m} {p : ℕ × α} : (s, p) ∈ endsOf L ↔ p ∈ L s := by
  simp only [endsOf, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨t, q, hq, ht, hqp⟩ => ht ▸ hqp ▸ hq, fun h => ⟨s, p, h, rfl, rfl⟩⟩

omit [DecidableEq α] in
/-- On each strand the ends are listed by increasing height. -/
theorem pairwise_endsOf (hL : Increasing L) :
    (endsOf L).Pairwise fun e e' => e.1 = e'.1 → e.2.1 < e'.2.1 := by
  rw [endsOf, List.pairwise_flatMap]
  refine ⟨fun s _ => ?_, (List.nodup_finRange m).imp fun hst e he e' he' h => ?_⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_map.1 (hL s)).imp ?_
    intro p q h _
    exact h
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 he
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 he'
    exact absurd h hst

omit [DecidableEq α] in
theorem nodup_endsOf (hL : Increasing L) : (endsOf L).Nodup :=
  (pairwise_endsOf hL).imp fun {e e'} h he => by
    subst he
    exact lt_irrefl _ (h rfl)

variable {f : Fin m' → Fin m}

/-- The words got by lifting the ends have increasing heights. -/
theorem increasing_of_mem_liftEnds (hL : Increasing L) {v : Fin m' → List (ℕ × α)}
    (hv : v ∈ liftEnds f (endsOf L)) : Increasing v := by
  intro j
  obtain ⟨g, hg, hgv⟩ := (mem_liftEnds_iff (nodup_endsOf hL)).1 hv
  rw [hgv j, List.map_map, List.pairwise_map]
  refine ((pairwise_endsOf hL).filter _).imp_of_mem fun {e e'} he he' h => ?_
  have hj : ∀ {e}, e ∈ (endsOf L).filter (fun e => g e = some j) → e.1 = f j := by
    intro e he
    obtain ⟨he, hej⟩ := List.mem_filter.1 he
    obtain ⟨i, hi, hie⟩ := hg e he
    have hij : some i = some j := hi.symm.trans (of_decide_eq_true hej)
    rw [← hie, Option.some_injective _ hij]
  exact h ((hj he).trans (hj he').symm)

/-- The letters of the lifted words lie over the letters of the given words, one over each. -/
theorem marks_of_mem_liftEnds (hL : Increasing L) {v : Fin m' → List (ℕ × α)}
    (hv : v ∈ liftEnds f (endsOf L)) :
    (∀ {z a}, (z, a) ∈ marks v → ((f z.1, z.2), a) ∈ marks L) ∧
      (∀ {z z' a}, (z, a) ∈ marks v → (z', a) ∈ marks v → f z.1 = f z'.1 → z.2 = z'.2 → z = z') ∧
      ∀ {x a}, (x, a) ∈ marks L → ∃ z, (z, a) ∈ marks v ∧ f z.1 = x.1 ∧ z.2 = x.2 := by
  obtain ⟨g, hg, hgv⟩ := (mem_liftEnds_iff (nodup_endsOf hL)).1 hv
  have hmem : ∀ {z a}, (z, a) ∈ marks v ↔
      (z.2, a) ∈ L (f z.1) ∧ g (f z.1, (z.2, a)) = some z.1 := by
    intro z a
    rw [mem_marks, hgv, List.mem_map]
    constructor
    · rintro ⟨⟨s, p⟩, he, rfl⟩
      obtain ⟨he, hz⟩ := List.mem_filter.1 he
      obtain ⟨i, hi, his⟩ := hg _ he
      have hiz : some i = some z.1 := hi.symm.trans (of_decide_eq_true hz)
      obtain rfl := Option.some_injective _ hiz
      obtain rfl : f z.1 = s := his
      exact ⟨mem_endsOf.1 he, hi⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(f z.1, (z.2, a)), List.mem_filter.2 ⟨mem_endsOf.2 h1, decide_eq_true h2⟩, rfl⟩
  refine ⟨fun h => mem_marks.2 (hmem.1 h).1, fun {z z' a} h h' h1 h2 => ?_, fun {x a} h => ?_⟩
  · have e1 := (hmem.1 h).2
    rw [h1, h2, (hmem.1 h').2] at e1
    exact Prod.ext (Option.some_injective _ e1).symm h2
  · obtain ⟨j, hj, hjx⟩ := hg _ (mem_endsOf.2 (mem_marks.1 h))
    simp only at hjx
    refine ⟨(j, x.2), hmem.2 ⟨?_, ?_⟩, hjx, rfl⟩
    · simp only [hjx]
      exact mem_marks.1 h
    · simp only [hjx]
      exact hj

/-- The lifted words have every letter as often as the given words. -/
theorem count_of_mem_liftEnds {v : Fin m' → List (ℕ × α)} (hv : v ∈ liftEnds f (endsOf L)) (a : α) :
    ∑ j, ((v j).map Prod.snd).count a = ∑ s, ((L s).map Prod.snd).count a := by
  have h : (fun j => (v j).map Prod.snd) ∈
      liftEnds f ((endsOf L).map fun p => (p.1, p.2.2)) := by
    rw [Canon.FiniteType.liftEnds_map]
    exact Multiset.mem_map_of_mem _ hv
  rw [Canon.FiniteType.count_liftEnds h, endsOf, List.map_map, List.map_flatMap, List.count_flatMap,
    Fin.sum_univ_def]
  simp [Function.comp_def, List.map_map]

variable [Fintype α]

/-- The chords joined by lifted words lie over the chords joined by the given words. -/
theorem joined_mem_rawLifts (hL : Increasing L)
    (hc : ∀ a, ∑ s, ((L s).map Prod.snd).count a = 2) {v : Fin m' → List (ℕ × α)}
    (hv : v ∈ liftEnds f (endsOf L)) :
    joined (marks v) ∈ rawLifts (fun j => some (f j)) (joined (marks L)) := by
  have hv1 := increasing_of_mem_liftEnds hL hv
  have hv2 : ∀ a, ∑ j, ((v j).map Prod.snd).count a = 2 := fun a =>
    (count_of_mem_liftEnds hv a).trans (hc a)
  obtain ⟨hdown, huniq, hup⟩ := marks_of_mem_liftEnds hL hv
  rw [mem_rawLifts, card_joined_marks hL hc, card_joined_marks hv1 hv2]
  refine ⟨rfl, Finset.Subset.antisymm ?_ ?_⟩
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    induction d using Sym2.ind with
    | _ z z' =>
      obtain ⟨hne, a, hz, hz'⟩ := mk_mem_joined.1 hd
      refine Finset.mem_image.2 ⟨s((f z.1, z.2), (f z'.1, z'.2)),
        mk_mem_joined.2 ⟨fun h => hne ?_, a, hdown hz, hdown hz'⟩, rfl⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact huniq hz hz' h1 h2
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    induction d using Sym2.ind with
    | _ x x' =>
      obtain ⟨hne, a, hx, hx'⟩ := mk_mem_joined.1 hd
      obtain ⟨z, hz, h1, h2⟩ := hup hx
      obtain ⟨z', hz', h1', h2'⟩ := hup hx'
      refine Finset.mem_image.2 ⟨s(z, z'), mk_mem_joined.2 ⟨?_, a, hz, hz'⟩, ?_⟩
      · rintro rfl
        exact hne (Prod.ext (h1.symm.trans h1') (h2.symm.trans h2'))
      · rw [Sym2.map_mk, Sym2.map_mk]
        have e1 : Prod.map (fun j => some (f j)) id z = Prod.map some id x :=
          Prod.ext (congrArg some h1) h2
        have e2 : Prod.map (fun j => some (f j)) id z' = Prod.map some id x' :=
          Prod.ext (congrArg some h1') h2'
        rw [e1, e2]

omit [Fintype α] in
/-- Lifted words are determined by the chords that they join. -/
theorem joined_injOn_liftEnds (hL : Increasing L)
    (hc : ∀ a, ∑ s, ((L s).map Prod.snd).count a = 2) {v w : Fin m' → List (ℕ × α)}
    (hv : v ∈ liftEnds f (endsOf L)) (hw : w ∈ liftEnds f (endsOf L))
    (h : joined (marks v) = joined (marks w)) : v = w := by
  have key : ∀ {v w : Fin m' → List (ℕ × α)}, v ∈ liftEnds f (endsOf L) →
      w ∈ liftEnds f (endsOf L) → joined (marks v) = joined (marks w) →
        ∀ j p, p ∈ v j → p ∈ w j := by
    intro v w hv hw h j p hp
    have hpv : ((j, p.1), p.2) ∈ marks v := mem_marks.2 hp
    have hpt : (j, p.1) ∈ Raw.points (joined (marks w)) := by
      rw [← h, mem_points_joined (increasing_of_mem_liftEnds hL hv) fun a =>
        (count_of_mem_liftEnds hv a).trans (hc a)]
      exact ⟨p.2, hpv⟩
    obtain ⟨b, hb⟩ := exists_mem_marks hpt
    have h1 := (marks_of_mem_liftEnds hL hv).1 hpv
    have h2 := (marks_of_mem_liftEnds hL hw).1 hb
    have e := (isPaired_marks hL fun a => (hc a).le).letter_eq h1 h2
    rw [← e] at hb
    exact mem_marks.1 hb
  have hlt : ∀ {v : Fin m' → List (ℕ × α)}, v ∈ liftEnds f (endsOf L) → ∀ j,
      (v j).Pairwise fun p q => p.1 < q.1 := fun hv j =>
    List.pairwise_map.1 (increasing_of_mem_liftEnds hL hv j)
  funext j
  refine List.Perm.eq_of_pairwise (fun p q _ _ hpq hqp => absurd hpq hqp.asymm)
    (hlt hv j) (hlt hw j)
    ((List.perm_ext_iff_of_nodup ((hlt hv j).imp fun {p q} h e => ?_)
      ((hlt hw j).imp fun {p q} h e => ?_)).2 fun p => ⟨key hv hw h j p, key hw hv h.symm j p⟩)
  · exact h.ne (congrArg Prod.fst e)
  · exact h.ne (congrArg Prod.fst e)

/-- Every set of chords over the chords joined by the given words is joined by lifted words. -/
theorem exists_joined_eq_of_mem_rawLifts (hL : Increasing L)
    (hc : ∀ a, ∑ s, ((L s).map Prod.snd).count a = 2) {S : Finset (Sym2 (Fin m' × ℕ))}
    (hS : S ∈ rawLifts (fun j => some (f j)) (joined (marks L))) :
    ∃ v ∈ liftEnds f (endsOf L), joined (marks v) = S := by
  classical
  have hT : Raw.IsValid (joined (marks L)) := (isPaired_marks hL fun a => (hc a).le).isValid
  have hover : ∀ e ∈ endsOf L, ∃ j, f j = e.1 ∧ (j, e.2.1) ∈ Raw.points S := by
    rintro ⟨s, h, a⟩ he
    have hx : (s, h) ∈ Raw.points (joined (marks L)) :=
      (mem_points_joined hL hc).2 ⟨a, mem_marks.2 (mem_endsOf.1 he)⟩
    obtain ⟨d, hd, hxd⟩ := Raw.mem_points.1 hx
    obtain ⟨c, hcS, hcd⟩ := exists_over_of_mem _ hS hd
    have hm : Prod.map some id (s, h) ∈ Sym2.map (Prod.map (fun j => some (f j)) id) c := by
      rw [hcd]
      exact Sym2.mem_map.2 ⟨(s, h), hxd, rfl⟩
    obtain ⟨z, hz, hzx⟩ := Sym2.mem_map.1 hm
    obtain ⟨h1, h2⟩ := Prod.mk.inj hzx
    obtain rfl : z.2 = h := h2
    exact ⟨z.1, Option.some_injective _ h1, Raw.mem_points.2 ⟨c, hcS, hz⟩⟩
  let g : Fin m × (ℕ × α) → Option (Fin m') := fun e =>
    if h : ∃ j, f j = e.1 ∧ (j, e.2.1) ∈ Raw.points S then some h.choose else none
  have hg : ∀ {e j}, g e = some j → f j = e.1 ∧ (j, e.2.1) ∈ Raw.points S := by
    intro e j h
    simp only [g] at h
    split_ifs at h with hex
    exact Option.some_injective _ h ▸ hex.choose_spec
  have hgE : ∀ e ∈ endsOf L, ∃ j, g e = some j ∧ f j = e.1 := by
    intro e he
    exact ⟨_, dif_pos (hover e he), (hover e he).choose_spec.1⟩
  set v : Fin m' → List (ℕ × α) := fun j =>
    ((endsOf L).filter fun e => g e = some j).map Prod.snd with hvdef
  have hv : v ∈ liftEnds f (endsOf L) :=
    (mem_liftEnds_iff (nodup_endsOf hL)).2 ⟨g, hgE, fun _ => rfl⟩
  have hvS : ∀ {z a}, (z, a) ∈ marks v → z ∈ Raw.points S := by
    intro z a hz
    rw [mem_marks, hvdef, List.mem_map] at hz
    obtain ⟨e, he, hea⟩ := hz
    have h := (hg (of_decide_eq_true (List.mem_filter.1 he).2)).2
    rwa [hea] at h
  have hR := joined_mem_rawLifts hL hc hv
  refine ⟨v, hv, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro c hcv
    induction c using Sym2.ind with
    | _ z z' =>
      obtain ⟨hne, a, hz, hz'⟩ := mk_mem_joined.1 hcv
      obtain ⟨d, hd, hdc⟩ := exists_of_mem_rawLifts _ hR hcv
      obtain ⟨c, hcS, hcd⟩ := exists_over_of_mem _ hS hd
      have hinj := injOn_points_of_mem_rawLifts _ hT hS
      rw [hdc] at hcd
      have h1 : c = s(z, z') := by
        induction c using Sym2.ind with
        | _ u u' =>
          have hu : u ∈ Raw.points S := Raw.mem_points.2 ⟨_, hcS, Sym2.mem_mk_left u u'⟩
          have hu' : u' ∈ Raw.points S := Raw.mem_points.2 ⟨_, hcS, Sym2.mem_mk_right u u'⟩
          rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hcd
          rw [Sym2.eq_iff]
          rcases hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hinj hu (hvS hz) h1, hinj hu' (hvS hz') h2⟩
          · exact Or.inr ⟨hinj hu (hvS hz') h1, hinj hu' (hvS hz) h2⟩
      exact h1 ▸ hcS
  · rw [((mem_rawLifts _).1 hS).1, ((mem_rawLifts _).1 hR).1]

/-- The chords joined by the lifts of words are the sets of chords over the chords joined by the
words, each once. -/
theorem map_joined_liftEnds (hL : Increasing L)
    (hc : ∀ a, ∑ s, ((L s).map Prod.snd).count a = 2) :
    (liftEnds f (endsOf L)).map (fun v => joined (marks v)) =
      (rawLifts (fun j => some (f j)) (joined (marks L))).val := by
  refine (Multiset.Nodup.ext ?_ (Finset.nodup _)).2 fun S => ?_
  · exact Multiset.Nodup.map_on (fun v hv w hw h => joined_injOn_liftEnds hL hc hv hw h)
      (nodup_liftEnds (nodup_endsOf hL))
  · rw [Multiset.mem_map]
    exact ⟨fun ⟨v, hv, h⟩ => h ▸ joined_mem_rawLifts hL hc hv,
      exists_joined_eq_of_mem_rawLifts hL hc⟩

end Lifts

variable (R : Type*) [CommRing R] {m m' n : ℕ}

/-- The class of a diagram given by words, in the algebra of chord diagrams. -/
theorem ofFramed_classOf {w : Fin m → List (Fin n)} (hw : ∀ a, ∑ s, (w s).count a = 2) :
    ofFramed R m n (ChordWord.classOf R n
      (Sum.elim (fun c => c.elim0) w : (Skeleton.strands m).Component → List (Fin n))) =
        ChordAlgebra.of R (Fin m) (ofWords w) := by
  rw [ChordWord.classOf_word_fin ⟨_, fun a => (sum_strands _).trans (hw a)⟩, ofFramed_ofDiagram,
    ofOther_mk]
  rfl

/-- Pulling chord diagrams back along a map of strands is the cabling map. -/
theorem ofFramed_pullStrands (f : Fin m' → Fin m) (x : FramedChordSpace R (Skeleton.strands m) n) :
    ofFramed R m' n (FramedChordSpace.pullStrands f x) =
      ChordAlgebra.pull R (fun j => some (f j)) (ofFramed R m n x) := by
  refine LinearMap.congr_fun (f := ofFramed R m' n ∘ₗ FramedChordSpace.pullStrands f)
    (g := (ChordAlgebra.pull R fun j => some (f j)).toLinearMap ∘ₗ ofFramed R m n)
    (FramedChordSpace.linearMap_ext fun D => ?_) x
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  set L := places fun s => w.word (Sum.inr s) with hLdef
  have hL : Increasing L := increasing_places _
  have hc : ∀ a, ∑ s, ((L s).map Prod.snd).count a = 2 := fun a => by
    simp only [hLdef, map_snd_places, count_strandWord w a]
  have hE : ChordWord.ends w.word = (endsOf L).map fun p => (p.1, p.2.2) := by
    rw [ChordWord.ends, endsOf, List.map_flatMap]
    refine List.flatMap_congr fun s _ => ?_
    rw [List.map_map]
    conv_lhs => rw [← map_snd_places (fun s => w.word (Sum.inr s)) s, List.map_map]
    rfl
  simp only [LinearMap.comp_apply, FramedChordSpace.pullStrands_ofDiagram,
    Canon.FiniteType.ChordDiagram.pullSum_mk, ofFramed_ofDiagram, AlgHom.toLinearMap_apply,
    ChordAlgebra.pull_of, ofOther_mk]
  rw [ChordWord.lifts, hE, Canon.FiniteType.liftEnds_map, map_multiset_sum, Diagram.lifts,
    chords_ofWords (count_strandWord w), ← hLdef, ← map_joined_liftEnds hL hc]
  simp only [Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun v hv => ?_)
  have hv2 : ∀ a, ∑ j, ((v j).map Prod.snd).count a = 2 := fun a =>
    (count_of_mem_liftEnds hv a).trans (hc a)
  simp only [Function.comp_apply]
  rw [ofFramed_classOf R hv2, ofRaw_joined_marks (increasing_of_mem_liftEnds hL hv) fun a =>
    (hv2 a).le]

/-- The only lifting of a diagram along a map of strands that gives every old strand one copy and
all other strands nothing. -/
theorem lifts_of_embedding {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ] (e : ι ↪ κ)
    {g : κ → Option ι} (h1 : ∀ s, g (e s) = some s) (h2 : ∀ j s, g j = some s → e s = j)
    (D : Diagram ι) : D.lifts g = {ofRaw (D.chords.image (Sym2.map (Prod.map e id)))} := by
  have hmem : D.chords.image (Sym2.map (Prod.map e id)) ∈ rawLifts g D.chords := by
    rw [mem_rawLifts]
    refine ⟨Finset.card_image_of_injective _ (Sym2.map.injective (e.injective.prodMap
      Function.injective_id)), ?_⟩
    rw [Raw.image_image_map]
    refine congrArg (fun φ => D.chords.image (Sym2.map φ)) (funext fun x => ?_)
    exact Prod.ext (h1 x.1) rfl
  have h : rawLifts g D.chords = {D.chords.image (Sym2.map (Prod.map e id))} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, fun S hS => ?_⟩
    refine Finset.eq_of_subset_of_card_le (fun c hc => ?_)
      (((mem_rawLifts g).1 hmem).1.trans ((mem_rawLifts g).1 hS).1.symm).le
    obtain ⟨d, hd, hdc⟩ := exists_of_mem_rawLifts g hS hc
    refine Finset.mem_image.2 ⟨d, hd, ?_⟩
    induction c using Sym2.ind with
    | _ z z' =>
      induction d using Sym2.ind with
      | _ x x' =>
        have key : ∀ {x : ι × ℕ} {z : κ × ℕ}, Prod.map some id x = Prod.map g id z →
            Prod.map e id x = z := fun {x z} h => by
          obtain ⟨h3, h4⟩ := Prod.mk.inj h
          exact Prod.ext (h2 _ _ h3.symm) h4
        rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hdc
        rw [Sym2.map_mk, Sym2.eq_iff]
        exact hdc.imp (fun h => ⟨key h.1, key h.2⟩) fun h => ⟨key h.1, key h.2⟩
  rw [Diagram.lifts, h]
  rfl

/-- Moving the strands of a diagram along an injection. -/
theorem ofOther_extendStrands (e : Fin m ↪ Fin m')
    (D : Canon.FiniteType.ChordDiagram (Skeleton.strands m) n) :
    ofOther (D.extendStrands e) = ofRaw ((ofOther D).chords.image (Sym2.map (Prod.map e id))) := by
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  rw [Canon.FiniteType.ChordDiagram.extendStrands_mk, ofOther_mk, ofOther_mk,
    chords_ofWords (count_strandWord w), ofWords]
  rw [← joined_image fun p _ q _ h => e.injective.prodMap Function.injective_id h]
  refine congrArg _ (congrArg _ (Finset.ext fun ⟨x, a⟩ => ?_))
  rw [mem_marks, mem_places, Finset.mem_image]
  constructor
  · intro h
    by_cases hx : ∃ s, e s = x.1
    · obtain ⟨s, hs⟩ := hx
      refine ⟨((s, x.2), a), ?_, Prod.ext (Prod.ext hs rfl) rfl⟩
      rw [mem_marks, mem_places]
      simpa [ChordWord.extendStrands, ChordWord.extendWord, ← hs, e.injective.extend_apply] using h
    · simp [ChordWord.extendStrands, ChordWord.extendWord, Function.extend_apply' _ _ _ hx] at h
  · rintro ⟨⟨y, b⟩, hy, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [mem_marks, mem_places] at hy
    simpa [ChordWord.extendStrands, ChordWord.extendWord, e.injective.extend_apply] using hy

/-- Moving the strands of chord diagrams along an injection is the cabling map of a left inverse of
the injection. -/
theorem ofFramed_extendStrands (e : Fin m ↪ Fin m') {g : Fin m' → Option (Fin m)}
    (h1 : ∀ s, g (e s) = some s) (h2 : ∀ j s, g j = some s → e s = j)
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    ofFramed R m' n (FramedChordSpace.extendStrands e x) =
      ChordAlgebra.pull R g (ofFramed R m n x) := by
  refine LinearMap.congr_fun (f := ofFramed R m' n ∘ₗ FramedChordSpace.extendStrands e)
    (g := (ChordAlgebra.pull R g).toLinearMap ∘ₗ ofFramed R m n)
    (FramedChordSpace.linearMap_ext fun D => ?_) x
  simp only [LinearMap.comp_apply, FramedChordSpace.extendStrands_ofDiagram, ofFramed_ofDiagram,
    AlgHom.toLinearMap_apply, ChordAlgebra.pull_of, lifts_of_embedding e h1 h2,
    ofOther_extendStrands, Multiset.map_singleton, Multiset.sum_singleton]

section Series

open Canon.FiniteType (ChordSeries)

variable {R}

/-- A series of chord diagrams is determined by the classes of its parts. -/
theorem chordSeriesEquiv_eq {x : ChordSeries R m} {y : CompletedChordAlgebra R (Fin m)}
    (h : ∀ n, ofFramed R m n (ChordSeries.component R m n x) =
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin m)) n y) :
    chordSeriesEquiv R m x = y :=
  GradedCompletion.ext fun n => (component_chordSeriesEquiv R n x).trans (h n)

/-- Moving the strands of series of chord diagrams along an injection. -/
theorem chordSeriesEquiv_extendStrands (e : Fin m ↪ Fin m') {g : Fin m' → Option (Fin m)}
    (h1 : ∀ s, g (e s) = some s) (h2 : ∀ j s, g j = some s → e s = j) (x : ChordSeries R m) :
    chordSeriesEquiv R m' (ChordSeries.extendStrands e x) =
      CompletedChordAlgebra.pull R g (chordSeriesEquiv R m x) :=
  chordSeriesEquiv_eq fun n => by
    rw [ChordSeries.component_extendStrands, ofFramed_extendStrands R e h1 h2,
      ← component_chordSeriesEquiv]
    exact (GradedCompletion.component_map _ _ n _).symm

/-- Pulling series of chord diagrams back along a map of strands. -/
theorem chordSeriesEquiv_pullStrands (f : Fin m' → Fin m) (x : ChordSeries R m) :
    chordSeriesEquiv R m' (ChordSeries.pullStrands f x) =
      CompletedChordAlgebra.pull R (fun j => some (f j)) (chordSeriesEquiv R m x) :=
  chordSeriesEquiv_eq fun n => by
    rw [ChordSeries.component_pullStrands, ofFramed_pullStrands, ← component_chordSeriesEquiv]
    exact (GradedCompletion.component_map _ _ n _).symm

/-- Deleting a strand of series of chord diagrams. -/
theorem chordSeriesEquiv_deleteStrand (i : Fin (m + 1)) (x : ChordSeries R (m + 1)) :
    chordSeriesEquiv R m (ChordSeries.deleteStrand i x) =
      CompletedChordAlgebra.delete R i (chordSeriesEquiv R (m + 1) x) :=
  chordSeriesEquiv_pullStrands i.succAbove x

/-- Doubling a strand of series of chord diagrams. -/
theorem chordSeriesEquiv_doubleStrand (i : Fin m) (x : ChordSeries R m) :
    chordSeriesEquiv R (m + 1) (ChordSeries.doubleStrand i x) =
      CompletedChordAlgebra.double R i (chordSeriesEquiv R m x) :=
  chordSeriesEquiv_pullStrands i.predAbove x

/-- Permuting the strands of series of chord diagrams. -/
theorem chordSeriesEquiv_permuteStrands (σ : Equiv.Perm (Fin m)) (x : ChordSeries R m) :
    chordSeriesEquiv R m (ChordSeries.permuteStrands σ x) =
      CompletedChordAlgebra.permute R σ (chordSeriesEquiv R m x) :=
  chordSeriesEquiv_extendStrands σ.toEmbedding (fun s => by simp)
    (fun j s h => by simpa using (congrArg σ (Option.some_injective _ h)).symm) x

variable (R m n) in
/-- The class of a framed chord diagram with `n` chords of the proofs in the completed algebra of
chord diagrams: the series whose only term is this class. -/
def ofFramedCompleted :
    FramedChordSpace R (Skeleton.strands m) n →ₗ[R] CompletedChordAlgebra R (Fin m) :=
  GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart R (Fin m)) n ∘ₗ
    (ofFramed R m n).codRestrict _ fun x => range_ofFramed R ▸ LinearMap.mem_range_self _ x

theorem component_ofFramedCompleted (x : FramedChordSpace R (Skeleton.strands m) n) (k : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin m)) k (ofFramedCompleted R m n x) =
      if k = n then ofFramed R m n x else 0 :=
  GradedCompletion.component_ofHomogeneous _ _ _

/-- A map of strands on framed chord diagrams and on their classes in the completed algebra. -/
theorem ofFramedCompleted_eq {g : Fin m' → Option (Fin m)}
    {φ : FramedChordSpace R (Skeleton.strands m) n →ₗ[R] FramedChordSpace R (Skeleton.strands m') n}
    (hφ : ∀ x, ofFramed R m' n (φ x) = ChordAlgebra.pull R g (ofFramed R m n x))
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    ofFramedCompleted R m' n (φ x) =
      CompletedChordAlgebra.pull R g (ofFramedCompleted R m n x) := by
  refine GradedCompletion.ext fun k => ?_
  rw [component_ofFramedCompleted, CompletedChordAlgebra.pull, GradedCompletion.component_map,
    component_ofFramedCompleted, hφ]
  split_ifs <;> simp

/-- Deleting a strand of framed chord diagrams. -/
theorem ofFramedCompleted_deleteStrand (i : Fin (m + 1))
    (x : FramedChordSpace R (Skeleton.strands (m + 1)) n) :
    ofFramedCompleted R m n (FramedChordSpace.deleteStrand i x) =
      CompletedChordAlgebra.delete R i (ofFramedCompleted R (m + 1) n x) :=
  ofFramedCompleted_eq (ofFramed_pullStrands R i.succAbove) x

/-- Permuting the strands of framed chord diagrams. -/
theorem ofFramedCompleted_permuteStrands (σ : Equiv.Perm (Fin m))
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    ofFramedCompleted R m n (FramedChordSpace.permuteStrands σ x) =
      CompletedChordAlgebra.permute R σ (ofFramedCompleted R m n x) :=
  ofFramedCompleted_eq (ofFramed_extendStrands R σ.toEmbedding (fun s => by simp)
    fun j s h => by simpa using (congrArg σ (Option.some_injective _ h)).symm) x

end Series

end Published2.Links.StrandWords
