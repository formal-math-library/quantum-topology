/-
Strings can be laid along all paths on the lattice.
-/
import Canon.Lemmas.FurtherNotions.BoundaryStrings.EdgePath.Curves
import Canon.FurtherNotions.BoundaryStrings.StringPath

/-!
# The paths on the lattice along which strings can be laid

A string is laid along a path on the boundary surface of the thickened one-skeleton, which is drawn
with the help of disjoint closed curves. These paths are those along the edges of the lattice that
run along no edge twice, over or under each edge as one likes, and do not come back to their ends.

## Main definitions

* `FurtherNotions.BoundaryStrings.StringPath.edges`: the edges along which a string runs.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.exists_edges_eq_iff`: these are all paths on the lattice.
-/

open CombinatorialMapB LatticeConjectures FurtherNotions.BoundaryStrings.EdgePath

namespace FurtherNotions.BoundaryStrings

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}

/-- The edges along which a string runs, each given by the dart through which the string comes to
the next vertex, with the sheet of the string: `true` if it runs over the edge, `false` if it runs
under it. -/
def StringPath.edges {Q : Type*} {K : PlaquetteCurves Γ Q} (C : StringPath K) : List (D × Bool) :=
  ((C.start :: (C.inner ++ [C.stop])).filter fun x => !x.2.1).map fun x => (x.1, x.2.2.1)

section

variable {c : V → D} {s : E → Bool}

/-- The points of a path along the edges of the darts `l`, which ends on the edge of `e`, before its
last point. Where the path changes its sheet it has a point on a corner. -/
private def route (hc : ∀ v, Γ.vert (c v) = v) (e : D) : List D → List (Point Γ c s)
  | [] => []
  | d :: l => point d :: ((if s (Γ.edge d) = s (Γ.edge (l.headD e)) then [] else
      [joinPoint (other hc (point d))]) ++ route hc e l)

private theorem exists_route_append (hc : ∀ v, Γ.vert (c v) = v) (e : D) (l : List D) :
    ∃ r, route hc e l ++ [point e] = (point (l.headD e) : Point Γ c s) :: r := by
  cases l
  exacts [⟨[], rfl⟩, ⟨_, rfl⟩]

private theorem filter_route (hΓ : Γ.IsTrivalent) (hc : ∀ v, Γ.vert (c v) = v) {e : D} :
    ∀ {l : List D}, (l ++ [e]).IsChain (TurnsAt Γ c) →
      (route hc e l ++ [point e] : List (Point Γ c s)).IsChain
          (fun x y => y = joinPoint (other hc x)) ∧
        (route hc e l).filter (fun x => !x.2.1) = l.map (point : D → Point Γ c s) ∧
        ∀ x ∈ (route hc e l : List (Point Γ c s)), ∃ d ∈ l, Γ.vert x.1 = Γ.vert d
  | [], _ => by simp [route]
  | d :: l, h => by
    obtain ⟨h1, h2, h3⟩ := filter_route hΓ hc h.tail
    obtain ⟨r, hr⟩ := exists_route_append (s := s) hc e l
    have hd : TurnsAt Γ c d (l.headD e) := by
      cases l with
      | nil => exact (List.isChain_cons_cons.1 h).1
      | cons f l => exact (List.isChain_cons_cons.1 h).1
    have h4 : ∀ x ∈ (route hc e l : List (Point Γ c s)), ∃ f ∈ d :: l, Γ.vert x.1 = Γ.vert f :=
      fun x hx => (h3 x hx).imp fun f hf => ⟨List.mem_cons_of_mem _ hf.1, hf.2⟩
    by_cases hs : s (Γ.edge d) = s (Γ.edge (l.headD e))
    · simp only [route, if_pos hs, List.nil_append, List.cons_append, hr] at h1 ⊢
      refine ⟨List.isChain_cons_cons.2 ⟨(joinPoint_other_point hΓ hc hd hs).symm, h1⟩, ?_,
        List.forall_mem_cons.2 ⟨⟨d, List.mem_cons_self, rfl⟩, h4⟩⟩
      rw [List.filter_cons_of_pos rfl, h2, List.map_cons]
    · obtain ⟨h5, h6⟩ := joinPoint_other_point_of_ne hΓ hc hd hs
      simp only [route, if_neg hs, List.cons_append, List.nil_append, hr] at h1 ⊢
      refine ⟨List.isChain_cons_cons.2 ⟨rfl, List.isChain_cons_cons.2 ⟨h6.symm, h1⟩⟩, ?_,
        List.forall_mem_cons.2 ⟨⟨d, List.mem_cons_self, rfl⟩, List.forall_mem_cons.2
          ⟨⟨d, List.mem_cons_self, ?_⟩, h4⟩⟩⟩
      · rw [List.filter_cons_of_pos rfl, List.filter_cons_of_neg (by simp [joinPoint_side, h5]),
          h2, List.map_cons]
      · rw [joinPoint_dart_of_corner h5]
        exact vert_other hc _

end

variable {x y : D × Bool} {l : List (D × Bool)}

private theorem exists_edges_eq (hΓ : Γ.IsTrivalent)
    (h₁ : (x :: (l ++ [y])).IsChain fun z w => Γ.vert (Γ.flip w.1) = Γ.vert z.1)
    (h₂ : ((x :: l).map fun z => Γ.edge z.1).Nodup)
    (h₃ : y = x ∨ ∀ z ∈ x :: l, Γ.edge z.1 ≠ Γ.edge y.1 ∧ Γ.vert z.1 ≠ Γ.vert (Γ.flip x.1) ∧
      Γ.vert z.1 ≠ Γ.vert y.1) :
    ∃ (Q : Type u) (K : PlaquetteCurves Γ Q) (C : StringPath K), C.edges = x :: (l ++ [y]) := by
  classical
  obtain ⟨c, hc, h₄⟩ := exists_corners hΓ h₁ h₂ (h₃.imp_right fun h z hz => (h z hz).1)
  have hinj : ∀ z ∈ x :: (l ++ [y]), ∀ w ∈ x :: (l ++ [y]), Γ.edge z.1 = Γ.edge w.1 → z = w := by
    have h5 : ∀ z ∈ x :: l, ∀ w ∈ x :: l, Γ.edge z.1 = Γ.edge w.1 → z = w :=
      fun z hz w hw h => List.inj_on_of_nodup_map h₂ hz hw h
    intro z hz w hw h
    rw [← List.cons_append, List.mem_append, List.mem_singleton] at hz hw
    rcases h₃ with rfl | h₃
    · exact h5 z (hz.elim id fun h => h ▸ List.mem_cons_self) w
        (hw.elim id fun h => h ▸ List.mem_cons_self) h
    · rcases hz with hz | rfl <;> rcases hw with hw | rfl
      exacts [h5 z hz w hw h, ((h₃ z hz).1 h).elim, ((h₃ w hw).1 h.symm).elim, rfl]
  obtain ⟨s, hs⟩ : ∃ s : E → Bool, ∀ z ∈ x :: (l ++ [y]), s (Γ.edge z.1) = z.2 := by
    refine ⟨fun e => decide (∃ z ∈ x :: (l ++ [y]), Γ.edge z.1 = e ∧ z.2 = true), fun z hz => ?_⟩
    rcases hb : z.2 with _ | _
    · refine decide_eq_false fun ⟨w, hw, h5, h6⟩ => ?_
      rw [hinj w hw z hz h5, hb] at h6
      exact Bool.false_ne_true h6
    · exact decide_eq_true ⟨z, hz, rfl, hb⟩
  let chord : Equiv.Perm (Point Γ c s) := Function.Involutive.toPerm (other hc) (other_other hΓ hc)
  obtain ⟨Q, start, h₅, h₆⟩ := exists_start chord (other_other hΓ hc) (other_eq_false hc)
  let K : PlaquetteCurves Γ Q :=
    { trivalent := hΓ
      mid := fun _ _ => 2
      corner := crossings Γ c s
      chord := chord
      start := start
      chord_chord := other_other hΓ hc
      chord_ne := other_ne hc
      chord_vert := vert_other hc
      chord_sheet := fun _ => rfl
      noncrossing := fun _ _ => noncrossing hΓ hc
      start_mid := h₅
      cover := h₆ }
  obtain ⟨h₇, h₈, h₉⟩ := filter_route (s := s) hΓ hc h₄
  let C : StringPath K :=
    { start := point x.1
      inner := (route hc y.1 ((x :: l).map Prod.fst)).tail
      stop := point y.1
      source := Γ.vert (Γ.flip x.1)
      target := Γ.vert y.1
      ends_mid := ⟨rfl, rfl⟩
      source_eq := rfl
      target_eq := rfl
      isChain := h₇.imp fun _ _ => .inl
      once := by
        have h10 : (((x :: l).map Prod.fst).map (point : D → Point Γ c s)).Pairwise
            fun p q => Γ.edge p.1 ≠ Γ.edge q.1 := by
          rw [List.map_map, List.pairwise_map]
          exact List.pairwise_map.1 h₂
        rw [← h₈, List.pairwise_filter] at h10
        exact h10.imp fun h hp hq => h (by simp [hp]) (by simp [hq])
      closed_or_open := h₃.imp (fun h => by rw [h]) fun h p hp => by
        obtain ⟨d, hd, h10⟩ := h₉ p hp
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hd
        rw [h10]
        refine ⟨fun h11 => ?_, (h z hz).2⟩
        have h12 := List.mem_filter (p := fun q : Point Γ c s => !q.2.1).2 ⟨hp, by simp [h11]⟩
        change p ∈ (route hc y.1 ((x :: l).map Prod.fst) : List (Point Γ c s)).filter _ at h12
        rw [h₈, List.map_map] at h12
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h12
        exact (h w hw).1 }
  refine ⟨Q, K, C, ?_⟩
  change ((route hc y.1 ((x :: l).map Prod.fst) ++ [point y.1] : List (Point Γ c s)).filter
    fun p => !p.2.1).map (fun p => (p.1, p.2.2.1)) = (x :: l) ++ [y]
  rw [List.filter_append, h₈, List.map_append, List.map_map, List.map_map]
  refine congrArg₂ _ ((List.map_congr_left fun z hz => ?_).trans (List.map_id _)) ?_
  · exact Prod.ext rfl (hs z (List.mem_append_left [y] hz))
  · exact congrArg (fun b => [(y.1, b)]) (hs y (List.mem_append_right (x :: l) List.mem_cons_self))

/-- Between two middles of edges a path stays at one vertex. -/
private theorem isChain_filter {Q : Type*} {K : PlaquetteCurves Γ Q} :
    ∀ {l : List (Γ.SidePoint K.mid K.corner)} {x : Γ.SidePoint K.mid K.corner},
      (x :: l).IsChain (fun x y => y = K.next x ∨
        ∃ d top i j, K.next x = ⟨d, false, top, i⟩ ∧ y = ⟨d, false, top, j⟩) →
      (x :: l.filter fun x => !x.2.1).IsChain fun x y => Γ.vert (Γ.flip y.1) = Γ.vert x.1
  | [], x, _ => List.isChain_singleton _
  | z :: l, x, h => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
    have ih := isChain_filter h2
    have h3 : z.1 = (K.next x).1 ∧ z.2.1 = (K.chord x).2.1 := by
      rw [← joinPoint_side (K.chord x)]
      change _ ∧ z.2.1 = (K.next x).2.1
      rcases h1 with rfl | ⟨d, top, i, j, h5, rfl⟩
      · exact ⟨rfl, rfl⟩
      · rw [h5]
        exact ⟨rfl, rfl⟩
    rcases hk : (K.chord x).2.1 with _ | _ <;> rw [hk] at h3
    · rw [List.filter_cons_of_pos (by simp [h3.2])]
      refine List.isChain_cons_cons.2 ⟨?_, ih⟩
      rw [h3.1, PlaquetteCurves.next, joinPoint_dart_of_mid hk, Γ.flip_flip, K.chord_vert]
    · rw [List.filter_cons_of_neg (by simp [h3.2])]
      refine ih.imp_head fun h => h.trans ?_
      rw [h3.1, PlaquetteCurves.next, joinPoint_dart_of_corner hk, K.chord_vert]

/-- **Strings can be laid along all paths on the lattice.** A path on the lattice is a sequence of
edges, each of which begins at the vertex where the one before it ends, with a choice for each edge
whether the path runs over or under it. A string can be laid along it exactly when it runs along no
edge twice and either is closed, ending on the edge on which it starts, or passes neither the vertex
behind its start nor the vertex beyond its end. -/
theorem StringPath.exists_edges_eq_iff (hΓ : Γ.IsTrivalent) :
    (∃ (Q : Type u) (K : PlaquetteCurves Γ Q) (C : StringPath K), C.edges = x :: (l ++ [y])) ↔
      (x :: (l ++ [y])).IsChain (fun z w => Γ.vert (Γ.flip w.1) = Γ.vert z.1) ∧
      ((x :: l).map fun z => Γ.edge z.1).Nodup ∧
      (y = x ∨ ∀ z ∈ x :: l, Γ.edge z.1 ≠ Γ.edge y.1 ∧ Γ.vert z.1 ≠ Γ.vert (Γ.flip x.1) ∧
        Γ.vert z.1 ≠ Γ.vert y.1) := by
  refine ⟨?_, fun ⟨h₁, h₂, h₃⟩ => exists_edges_eq hΓ h₁ h₂ h₃⟩
  rintro ⟨Q, K, C, hC⟩
  let f (p : Γ.SidePoint K.mid K.corner) : D × Bool := (p.1, p.2.2.1)
  obtain ⟨h1, h2⟩ := C.ends_mid
  have h3 : (C.inner ++ [C.stop]).filter (fun p => !p.2.1) =
      C.inner.filter (fun p => !p.2.1) ++ [C.stop] := by
    rw [List.filter_append, List.filter_cons_of_pos (by simp [h2]), List.filter_nil]
  have h4 (m) : (C.start :: m).filter (fun p => !p.2.1) = C.start :: m.filter fun p => !p.2.1 :=
    List.filter_cons_of_pos (by simp [h1])
  have h5 : C.edges = f C.start :: ((C.inner.filter fun p => !p.2.1).map f ++ [f C.stop]) := by
    rw [StringPath.edges, h4, h3, List.map_cons, List.map_append]
    rfl
  obtain ⟨rfl, h6⟩ := List.cons.inj (hC.symm.trans h5)
  obtain ⟨rfl, h7⟩ := List.append_inj' h6 rfl
  obtain rfl := List.singleton_inj.1 h7
  refine ⟨?_, ?_, ?_⟩
  · have h8 := isChain_filter C.isChain
    rw [h3] at h8
    rw [← List.map_singleton, ← List.map_append, ← List.map_cons, List.isChain_map]
    exact h8
  · have h8 := List.pairwise_filter (p := fun p => !p.2.1).2
      (C.once.imp fun h hp hq => h (by simpa using hp) (by simpa using hq))
    rw [h4] at h8
    rw [← List.map_cons, List.map_map]
    exact List.pairwise_map.2 h8
  · refine C.closed_or_open.imp (congrArg f) fun h z hz => ?_
    rw [← List.map_cons, ← h4] at hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    obtain ⟨hp, h8⟩ := List.mem_filter.1 hp
    obtain ⟨h9, h10⟩ := h p hp
    rw [C.source_eq, C.target_eq] at h10
    exact ⟨h9 (by simpa using h8), h10⟩

end FurtherNotions.BoundaryStrings
