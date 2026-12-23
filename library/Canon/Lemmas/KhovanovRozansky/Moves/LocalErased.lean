/-
The dart wiring of a tangle diagram with some crossings pulled straight, split into the factors
at the crossings of a move and the rest.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.LocalWiring

/-!
# The local part of a dart wiring with crossings pulled straight

Let `cs : Fin k → D.Crossing` be crossings of an oriented tangle diagram and let `P` mark the
inner darts among their darts, as in `KhovanovRozansky.restCodes`.  The dart wiring of the
diagram in which some of the crossings `cs` are replaced by the two arcs through them is, up to
the order of its factors: the factors at the crossings `cs`, the arcs along the edges that start
at inner darts, and the rest `restCodes D o cs P`, which is the same whichever crossings are
pulled straight (`KhovanovRozansky.perm_dartCodesErased`).

The file also gives the directions at the four darts of a crossing in terms of `Raw.outIndex`
(`KhovanovRozansky.out_outIndex_add`).
-/

namespace KhovanovRozansky

/-- A list without repetition is, up to order, a list `J` of some of its members without
repetition followed by its members outside `J`. -/
theorem perm_append_filter_of_iff {α : Type*} {l J : List α} (hl : l.Nodup) (hJ : J.Nodup)
    (h : ∀ x ∈ J, x ∈ l) (p : α → Bool) (hp : ∀ x ∈ l, (p x = true ↔ x ∉ J)) :
    l.Perm (J ++ l.filter p) := by
  refine (List.perm_ext_iff_of_nodup hl (hJ.append (hl.filter p) fun x hx hx' =>
    (hp x (List.mem_filter.1 hx').1).1 (List.mem_filter.1 hx').2 hx)).2 fun x => ?_
  rw [List.mem_append, List.mem_filter]
  by_cases hx : x ∈ J
  · exact ⟨fun _ => Or.inl hx, fun _ => h x hx⟩
  · exact ⟨fun hxl => Or.inr ⟨hxl, (hp x hxl).2 hx⟩,
      fun hxl => hxl.elim (fun h' => absurd h' hx) And.left⟩

variable {a b : ℕ}

/-- The directions at the four darts of a crossing: the strands leave the crossing `c` at the
positions `Raw.outIndex o c` and `Raw.outIndex o c + 1` and arrive at the two others. -/
theorem out_outIndex_add {D : TangleB.RawPD a b} (o : D.Orientation) (c : D.Crossing) (r : ZMod 4) :
    o.out (Sum.inl (c, Raw.outIndex o c + r)) = decide (r = 0 ∨ r = 1) := by
  obtain ⟨h₀, h₁⟩ := out_outIndex o c
  have h₂ : o.out (Sum.inl (c, Raw.outIndex o c + 2)) = false := by
    have := o.out_opp (c, Raw.outIndex o c)
    rw [h₀] at this
    exact this
  have h₃ : o.out (Sum.inl (c, Raw.outIndex o c + 3)) = false := by
    have := o.out_opp (c, Raw.outIndex o c + 1)
    rw [h₁] at this
    have e : Raw.outIndex o c + 1 + 2 = Raw.outIndex o c + 3 := by ring
    rw [TangleB.RawPD.opp, e] at this
    exact this
  have hcases : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases hcases r with rfl | rfl | rfl | rfl
  · rw [add_zero, h₀]; rfl
  · rw [h₁]; rfl
  · rw [h₂]; rfl
  · rw [h₃]; rfl

/-- The dart wiring of an oriented diagram, with the crossings of a list `es` pulled straight,
is, up to the order of its factors: the factors at the crossings `cs`, among which are those of
`es`, the arcs along the edges that start at the inner darts, and the rest. -/
theorem perm_dartCodesErased (D : TangleB.RawPD a b) (o : D.Orientation) {k : ℕ}
    {cs : Fin k → D.Crossing} (hcs : Function.Injective cs) (P : Fin k × ZMod 4 → Prop)
    [DecidablePred P] {es : List D.Crossing} (hes : ∀ c ∈ es, ∃ i, cs i = c) :
    (Raw.dartCodesErased D o es).Perm
      ((List.ofFn cs).flatMap
          (fun c => if c ∈ es then Raw.throughCodes D o c else [Raw.crossingCode D o c]) ++
        ((allLocalDarts k).filter fun x => P x ∧ o.out (localDart D cs x) = true).map
          (fun x => PieceCode.arc (localDart D cs x) (D.edge (localDart D cs x))) ++
        restCodes D o cs P) := by
  have hc : (List.finRange D.numCrossings).Perm
      (List.ofFn cs ++ (List.finRange D.numCrossings).filter fun c => ∀ i, cs i ≠ c) :=
    perm_append_filter_of_iff (List.nodup_finRange _) (List.nodup_ofFn.2 hcs)
      (fun x _ => List.mem_finRange x) _ fun x _ => by simp [List.mem_ofFn]
  have hd : ((Raw.allDarts D).filter fun d => o.out d).Perm
      (((allLocalDarts k).filter fun x => P x ∧ o.out (localDart D cs x) = true).map
          (localDart D cs) ++
        ((Raw.allDarts D).filter fun d => o.out d).filter
          fun d => ∀ x, P x → localDart D cs x ≠ d) := by
    refine perm_append_filter_of_iff ((nodup_allDarts D).filter _)
      (((nodup_allLocalDarts k).filter _).map (localDart_injective D hcs)) (fun d hd => ?_) _
      fun d hd => ?_
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
      have hx' := (List.mem_filter.1 hx).2
      simp only [decide_eq_true_eq] at hx'
      exact List.mem_filter.2 ⟨Raw.mem_allDarts D _, hx'.2⟩
    · have hout : o.out d = true := (List.mem_filter.1 hd).2
      simp only [decide_eq_true_eq, List.mem_map, List.mem_filter, mem_allLocalDarts, true_and,
        not_exists, not_and]
      exact ⟨fun h x hx => h x hx.1, fun h x hx hxd => h x ⟨hx, hxd ▸ hout⟩ hxd⟩
  have hrest : ((List.finRange D.numCrossings).filter fun c => ∀ i, cs i ≠ c).flatMap
      (fun c => if c ∈ es then Raw.throughCodes D o c else [Raw.crossingCode D o c]) =
      ((List.finRange D.numCrossings).filter fun c => ∀ i, cs i ≠ c).map
        (Raw.crossingCode D o) := by
    rw [← List.flatMap_pure_eq_map]
    refine List.flatMap_congr fun c hc => ?_
    have hc' : ∀ i, cs i ≠ c := by simpa using (List.mem_filter.1 hc).2
    rw [if_neg fun h => (hes c h).elim fun i hi => hc' i hi]
    rfl
  have hfilter : ((Raw.allDarts D).filter fun d => o.out d).filter
      (fun d => ∀ x, P x → localDart D cs x ≠ d) =
      (Raw.allDarts D).filter fun d => o.out d = true ∧ ∀ x, P x → localDart D cs x ≠ d := by
    rw [List.filter_filter]
    refine List.filter_congr fun d _ => ?_
    rw [Bool.and_comm, Bool.decide_and, Bool.decide_eq_true]
  unfold Raw.dartCodesErased Raw.edgeCodes restCodes
  refine ((((hc.flatMap_right _).trans (by rw [List.flatMap_append, hrest])).append
    ((hd.map _).trans (by rw [List.map_append, List.map_map, hfilter]))).append_right
      _).trans ?_
  simp only [List.append_assoc]
  exact (List.perm_append_comm_assoc _ _ _).append_left _

end KhovanovRozansky
