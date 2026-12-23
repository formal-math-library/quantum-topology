/-
Erasing the crossings of a link diagram in two steps.
-/
import Canon.Lemmas.Checks.CodeMoves.BigonMoves
import Canon.Lemmas.Khovanov.Transverse.Renumber

/-!
# Erasing crossings in two steps

Crossings of a link diagram can be erased one list after the other. So four crossings that can be
erased as two bigons, the second of which may appear only after the first one has been removed,
are erased by two Reidemeister moves of the second kind.

## Main results

* `Diagram.PD.ErasesVia.exists_of_append`: the diagram without the crossings of two lists is
  obtained from the diagram without those of the first list.
* `Diagram.PD.reidemeisterEquivalent_of_erases_two_bigons`: two bigons removed one after the other.
* `Diagram.PD.closedStrands_eq_zero`: no strand closes up when crossings are erased, if every strand
  through them meets another crossing.
-/

namespace Diagram.PD

variable {D' E D : PD} {cs : List D'.Crossing} {g : E.Crossing → D'.Crossing}

/-- The arcs pulled straight through the crossings of two lists, one list after the other. -/
theorem ErasesVia.straightened_append (hE : D'.ErasesVia cs E g fun _ => 0) :
    ∀ (ds : List E.Crossing) (d : E.Dart), D'.straightened (ds.map g ++ cs) (g d.1, d.2) =
      (g (E.straightened ds d).1, (E.straightened ds d).2)
  | [], d => by
    have h := hE.2.2.2.1 d.1 d.2
    simp only [add_zero] at h
    exact h
  | a :: ds, d => by
    have hinj : Function.Injective fun d : E.Dart => ((g d.1, d.2) : D'.Dart) := fun x y h =>
      Prod.ext (hE.2.1 (congrArg Prod.fst h)) (congrArg (fun z : D'.Dart => z.2) h)
    exact detach_map_injective hinj
      (fun d => detach_map_injective hinj (fun d => hE.straightened_append ds d) (a, 0) (a, 2) d)
      (a, 1) (a, 3) d

/-- The strands that close up when the crossings of two lists are erased, one list after the
other. -/
theorem ErasesVia.closedStrands_append (hE : D'.ErasesVia cs E g fun _ => 0) :
    ∀ ds : List E.Crossing,
      D'.closedStrands (ds.map g ++ cs) = D'.closedStrands cs + E.closedStrands ds
  | [] => rfl
  | a :: ds => by
    have hinj : Function.Injective fun d : E.Dart => ((g d.1, d.2) : D'.Dart) := fun x y h =>
      Prod.ext (hE.2.1 (congrArg Prod.fst h)) (congrArg (fun z : D'.Dart => z.2) h)
    have key : ∀ (p : E.Dart → E.Dart) (p' : D'.Dart → D'.Dart),
        (∀ d : E.Dart, p' (g d.1, d.2) = (g (p d).1, (p d).2)) → ∀ x y : E.Dart,
        (p' (g x.1, x.2) = ((g y.1, y.2) : D'.Dart)) ↔ p x = y := fun p p' hp x y =>
      ⟨fun h => hinj ((hp x).symm.trans h), fun h => (hp x).trans (h ▸ rfl)⟩
    have hd := hE.straightened_append ds
    simp only [List.map_cons, List.cons_append, closedStrands]
    rw [hE.closedStrands_append ds, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
    refine congrArg _ (congrArg _ (congrArg₂ (· + ·) ?_ ?_))
    · exact if_congr (key _ _ hd (a, 0) (a, 2)) rfl rfl
    · exact if_congr (key _ _
        (fun d => detach_map_injective hinj hd (a, 0) (a, 2) d) (a, 1) (a, 3)) rfl rfl

/-- **Erasing crossings in two steps.** If `E` is `D'` with the crossings of one list erased and `D`
is `D'` with those of two lists erased, then `D` is `E` with the crossings of the second list
erased. -/
theorem ErasesVia.exists_of_append (hE : D'.ErasesVia cs E g fun _ => 0) {ds : List E.Crossing}
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    (h : D'.ErasesVia (ds.map g ++ cs) D f r) : E.Erases ds D := by
  have hinj : Function.Injective fun d : E.Dart => ((g d.1, d.2) : D'.Dart) := fun x y h =>
    Prod.ext (hE.2.1 (congrArg Prod.fst h)) (congrArg (fun z : D'.Dart => z.2) h)
  obtain ⟨hl, hf, hmem, hedge, hover⟩ := h
  have hex : ∀ x, ∃ y, g y = f x := fun x => by
    by_contra hc
    push Not at hc
    exact (hmem (f x)).1 (List.mem_append_right _ ((hE.2.2.1 (f x)).2 hc)) x rfl
  choose f' hf' using hex
  refine ⟨f', r, ?_, fun x y hxy => hf (by rw [← hf', ← hf', hxy]), fun b => ?_, fun x i => ?_,
    fun x i => ?_⟩
  · rw [hl, hE.closedStrands_append, hE.1, Nat.add_assoc]
  · have h1 : b ∈ ds ↔ g b ∈ ds.map g ++ cs := by
      rw [List.mem_append, List.mem_map_of_injective hE.2.1]
      exact ⟨Or.inl, fun h => h.resolve_right fun hb => (hE.2.2.1 (g b)).1 hb b rfl⟩
    rw [h1, hmem]
    exact forall_congr' fun x => by rw [← hf', hE.2.1.ne_iff]
  · refine hinj ?_
    have h1 := hE.straightened_append ds (f' x, i + r x)
    simp only [hf'] at h1 ⊢
    exact h1.symm.trans (hedge x i)
  · have h1 := hE.2.2.2.2 (f' x) (i + r x)
    rw [hf', add_zero] at h1
    exact h1.symm.trans (hover x i)

/-- **Two bigons.** Let `a`, `b` be the corners of a face with two sides, one strand of which is on
top at both corners, and let `c`, `d` be such corners after the strands have been pulled straight
through the crossings of `a` and `b`. Then erasing the four crossings is done by two Reidemeister
moves. -/
theorem reidemeisterEquivalent_of_erases_two_bigons {a b c d : D'.Dart} (hab : a.1 ≠ b.1)
    (h1 : D'.edge (D'.rot a) = b) (h2 : D'.edge (D'.rot b) = a) (hov : D'.isOver a ≠ D'.isOver b)
    (hc : c.1 ∉ [a.1, b.1]) (hd : d.1 ∉ [a.1, b.1]) (hcd : c.1 ≠ d.1)
    (h3 : D'.straightened [a.1, b.1] (D'.rot c) = d)
    (h4 : D'.straightened [a.1, b.1] (D'.rot d) = c) (hov' : D'.isOver c ≠ D'.isOver d)
    (h : D'.Erases [c.1, d.1, a.1, b.1] D) : D'.ReidemeisterEquivalent D := by
  obtain ⟨E, g, hE⟩ := Checks.CodeMoves.exists_erasesVia_bigon hab h1 h2
  have hinj : Function.Injective fun d : E.Dart => ((g d.1, d.2) : D'.Dart) := fun x y h =>
    Prod.ext (hE.2.1 (congrArg Prod.fst h)) (congrArg (fun z : D'.Dart => z.2) h)
  have hex : ∀ x : D'.Dart, x.1 ∉ [a.1, b.1] → ∃ y : E.Dart, (g y.1, y.2) = x := fun x hx => by
    have : ∃ y, g y = x.1 := by
      by_contra hc
      push Not at hc
      exact hx ((hE.2.2.1 x.1).2 hc)
    obtain ⟨y, hy⟩ := this
    exact ⟨(y, x.2), by rw [hy]⟩
  obtain ⟨c', rfl⟩ := hex c hc
  obtain ⟨d', rfl⟩ := hex d hd
  obtain ⟨f, r, h⟩ := h
  have h5 : E.Erases [c'.1, d'.1] D := hE.exists_of_append (ds := [c'.1, d'.1]) h
  have h6 (x : E.Dart) :
      D'.straightened [a.1, b.1] (g x.1, x.2) = (g (E.edge x).1, (E.edge x).2) :=
    hE.straightened_append [] x
  have hov2 : ∀ x : E.Dart, D'.isOver (g x.1, x.2) = E.isOver x := fun x => by
    have := hE.2.2.2.2 x.1 x.2
    rwa [add_zero] at this
  have m1 : D'.IsOmega2 E := ⟨Or.inr ⟨a, b, hab, h1, h2, hov, g, _, hE⟩, sameGenus _ _⟩
  have m2 : E.IsOmega2 D := ⟨Or.inr ⟨c', d', fun h => hcd (congrArg g h),
    hinj ((h6 (E.rot c')).symm.trans h3), hinj ((h6 (E.rot d')).symm.trans h4),
    by rwa [← hov2, ← hov2], h5⟩, sameGenus _ _⟩
  have s1 : D'.ReidemeisterEquivalent E := .single (Or.inr (Or.inr (Or.inl m1)))
  have s2 : E.ReidemeisterEquivalent D := .single (Or.inr (Or.inr (Or.inl m2)))
  exact Relation.ReflTransGen.trans s1 s2

/-- A path through the crossings of a list that leaves them at once. -/
theorem Exits.of_edge_eq {D : PD} {cs : List D.Crossing} {d d' : D.Dart} (h : D.edge d = d')
    (hd : d'.1 ∉ cs) : D.Exits cs (D.edge d) d' :=
  h ▸ .done (h ▸ hd)

/-- A path through the crossings of a list that passes the first one. -/
theorem Exits.of_edge_eq_step {D : PD} {cs : List D.Crossing} {d d' y : D.Dart} (h : D.edge d = d')
    (hd : d'.1 ∈ cs) (h' : D.Exits cs (D.edge (D.opp d')) y) : D.Exits cs (D.edge d) y :=
  h ▸ .step hd h'

/-- If, starting from each of some darts at the crossing `c`, the strand followed through the
crossings of `cs` comes back to one of them, then from none of these darts the strand followed
through the crossings of `c :: cs` arrives at another crossing. -/
theorem not_exits_of_returns {D : PD} {c : D.Crossing} {cs : List D.Crossing} {T : Set D.Dart}
    (hT : ∀ z ∈ T, z.1 = c ∧ ∃ z' ∈ T, D.Exits cs (D.edge (D.opp z)) z') {x y : D.Dart}
    (h : D.Exits (c :: cs) x y) : ¬∃ z ∈ T, D.Exits cs x z := by
  induction h with
  | @done x hx =>
    rintro ⟨z, hz, h⟩
    cases h with
    | done _ => exact hx ((hT x hz).1 ▸ List.mem_cons_self)
    | step h' _ => exact hx (List.mem_cons_of_mem _ h')
  | @step x y hx h ih =>
    rintro ⟨z, hz, h'⟩
    cases h' with
    | done _ => exact ih (hT x hz).2
    | step _ h' => exact ih ⟨z, hz, h'⟩

/-- **No strand closes up** when the crossings of a list are erased, if from each of their darts the
strand arrives at a crossing that is not in the list. -/
theorem closedStrands_eq_zero {D : PD} : ∀ {cs : List D.Crossing}, cs.Nodup →
    (∀ c ∈ cs, ∀ i, ∃ y, D.Exits cs (D.edge (c, i)) y) → D.closedStrands cs = 0
  | [], _, _ => rfl
  | c :: cs, hcs, h => by
    obtain ⟨hc, hcs'⟩ := List.nodup_cons.1 hcs
    have h0 : D.closedStrands cs = 0 := closedStrands_eq_zero hcs' fun c' hc' i => by
      obtain ⟨y, hy⟩ := h c' (List.mem_cons_of_mem _ hc') i
      obtain ⟨u, hu, -⟩ := hy.decompose hc
      exact ⟨u, hu⟩
    have hex : ∀ i, D.Exits cs (D.edge (c, i)) (D.straightened cs (c, i)) := fun i =>
      Checks.CodeMoves.exits_straightened hcs' hc
    have key (T : Set D.Dart) (i : ZMod 4)
        (hT : ∀ z ∈ T, z.1 = c ∧ D.straightened cs (D.opp z) ∈ T) :
        D.straightened cs (c, i) ∉ T := fun hi => by
      obtain ⟨y, hy⟩ := h c List.mem_cons_self i
      refine not_exits_of_returns (T := T) (fun z hz => ⟨(hT z hz).1, _, (hT z hz).2, ?_⟩) hy
        ⟨_, hi, hex i⟩
      have h1 : D.opp z = (c, z.2 + 2) := Prod.ext (hT z hz).1 rfl
      rw [h1]
      exact hex _
    rw [closedStrands_cons, h0, if_neg, if_neg]
    · rw [detach_closes_iff (D.straightened_straightened cs) (D.straightened_ne cs)]
      rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine key {(c, 3)} 1 ?_ h1
        rintro _ rfl
        exact ⟨rfl, h1⟩
      · refine key {(c, 0), (c, 3)} 1 ?_ (Or.inl h1)
        rintro _ (rfl | rfl)
        exacts [⟨rfl, Or.inr h2⟩, ⟨rfl, Or.inl h1⟩]
      · refine key {(c, 2), (c, 3)} 1 ?_ (Or.inl h1)
        rintro _ (rfl | rfl)
        exacts [⟨rfl, Or.inr h2⟩, ⟨rfl, Or.inl h1⟩]
    · intro h1
      refine key {(c, 2)} 0 ?_ h1
      rintro _ rfl
      exact ⟨rfl, h1⟩

end Diagram.PD
