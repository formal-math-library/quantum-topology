/-
Curves that close up the path of an open string.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.EmptyLeg
import Canon.Lemmas.FurtherTheorems.WalkerWang.LoopString

/-!
# Curves that close up the path of an open string

A closed curve is an open path with one more edge, which leads from the target of the path back to
its source. If this edge is empty, the string along the curve is fused into the lattice along the
path, and at both ends of the path the vertices get the states of the junctions of the string.

## Main definitions

* `FurtherNotions.BoundaryStrings.StringPath.IsClosedUpBy`: a curve closes up a path.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.exists_isClosedUpBy`: the curves that close up a path.
* `FurtherNotions.BoundaryStrings.StringPath.IsClosedUpBy.sum_transferMatrix`: the transfer matrix of
  the curve by that of the path.
-/

-- the matrices of the steps need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.PlaquetteCurves
  FurtherTheorems.WalkerWang

universe u

namespace FurtherNotions.BoundaryStrings.StringPath

section Path

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {Q : Type*} {K : PlaquetteCurves Γ Q} (C : StringPath K)
  {T : FusionTheory M} {B : T.Braiding} {b : {dir : E → D // Γ.IsBranching dir}} {s : M}

/-- The matrix of a visit on the junctions, between states `Y` and `Y'` of the vertices. -/
noncomputable abbrev junctionMatrix (K : PlaquetteCurves Γ Q) (B : T.Braiding)
    (b : {dir : E → D // Γ.IsBranching dir}) (s : M) (Y' Y : V → Σ a b c, T.V a b c)
    (x : Γ.SidePoint K.mid K.corner) : Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ :=
  Matrix.of fun k' k => K.visitMatrix T B b s x (Y' (Γ.vert x.1), k') (Y (Γ.vert x.1), k)

/-- An entry of the transfer matrix in terms of the visits. -/
theorem transferMatrix_apply_eq_map (Y' Y : V → Σ a b c, T.V a b c) (j' j : Σ a b c, T.V a b c) :
    C.transferMatrix T B b s (fun w => Y' w, j') (fun w => Y w, j) =
      (C.entries.map (junctionMatrix K B b s Y' Y)).reverse.prod j' j := by
  rw [transferMatrix_apply]
  refine congrArg (fun l : List (Matrix _ _ ℂ) => l.reverse.prod j' j)
    (List.ext_getElem (by simp [visitCount]) fun i h₁ h₂ => ?_)
  rw [List.getElem_ofFn, List.getElem_map]
  have h : i < C.visitCount := by simpa using h₁
  simp only [C.entryPoint_of_lt h]
  rfl

end Path

section Loop

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*} {L : PlaquetteCurves Γ P} {p : P} (C : StringPath L)

/-- The last point of a curve is followed by its start. -/
theorem next_of_loop_eq {l : List (Γ.SidePoint L.mid L.corner)} {y : Γ.SidePoint L.mid L.corner}
    (h : L.loop p = l ++ [y]) : L.next y = L.start p := by
  have hn := L.minimalPeriod_next_pos (L.start p)
  have hl := congrArg List.length h
  rw [PlaquetteCurves.loop, List.length_iterate, List.length_append, List.length_singleton] at hl
  have h' := congrArg (fun m => m[l.length]?) h
  rw [PlaquetteCurves.loop, List.getElem?_iterate _ _ _ _ (by omega), List.getElem?_concat_length]
    at h'
  rw [← Option.some.inj h', ← Function.iterate_succ_apply' L.next, Nat.succ_eq_add_one, ← hl,
    Function.iterate_minimalPeriod]

/-- The second point of a curve follows its start. -/
theorem next_start_of_loop_eq {l : List (Γ.SidePoint L.mid L.corner)}
    {x y : Γ.SidePoint L.mid L.corner} (h : L.loop p = x :: y :: l) : L.next x = y := by
  have hl := congrArg List.length h
  rw [PlaquetteCurves.loop, List.length_iterate] at hl
  have h₀ := congrArg (fun m => m[0]?) h
  have h₁ := congrArg (fun m => m[1]?) h
  rw [PlaquetteCurves.loop, List.getElem?_iterate _ _ _ _ (by simp [hl])] at h₀ h₁
  simp at h₀ h₁
  rw [← h₀, h₁]

/-- The curve of `p` closes up the path: after its first edge, which leads from the target to the
source along the branching, it runs along the path. At each end of the path the curve turns to the
next edge. The first edge of the path comes into the source as well, and the last one goes out of
the target. -/
structure IsClosedUpBy (C : StringPath L) (b : {dir : E → D // Γ.IsBranching dir}) (p : P) :
    Prop where
  loop_eq : L.loop p = L.start p :: C.start :: (C.inner ++ [C.stop])
  turn_source : (L.chord (L.start p)).1 = Γ.rot (L.start p).1
  turn_target : (L.chord C.stop).1 = Γ.rot C.stop.1
  branching_loop : b.1 (Γ.edge (L.start p).1) ≠ (L.start p).1
  branching_start : b.1 (Γ.edge C.start.1) = C.start.1
  branching_stop : b.1 (Γ.edge C.stop.1) = C.stop.1

variable {C} {b : {dir : E → D // Γ.IsBranching dir}}

/-- A curve that runs along no edge twice and passes no vertex twice closes up a path. -/
theorem exists_isClosedUpBy {x y : Γ.SidePoint L.mid L.corner}
    {l : List (Γ.SidePoint L.mid L.corner)} (hp : L.loop p = L.start p :: x :: (l ++ [y]))
    (hx : x.2.1 = false) (hy : y.2.1 = false)
    (he : (L.loop p).Pairwise fun x y =>
      x.2.1 = false → y.2.1 = false → Γ.edge x.1 ≠ Γ.edge y.1)
    (hv : (L.loop p).Pairwise fun x y =>
      x.2.1 = false → y.2.1 = false → Γ.vert x.1 ≠ Γ.vert y.1)
    (h₁ : (L.chord (L.start p)).1 = Γ.rot (L.start p).1) (h₂ : (L.chord y).1 = Γ.rot y.1)
    (o₁ : b.1 (Γ.edge (L.start p).1) ≠ (L.start p).1) (o₂ : b.1 (Γ.edge x.1) = x.1)
    (o₃ : b.1 (Γ.edge y.1) = y.1) :
    ∃ C : StringPath L, C.start = x ∧ C.stop = y ∧ C.IsClosedUpBy b p := by
  have hchain : (x :: (l ++ [y])).IsChain fun x y => y = L.next x ∨
      ∃ d top i j, L.next x = ⟨d, false, top, i⟩ ∧ y = ⟨d, false, top, j⟩ := by
    have h : (L.loop p).IsChain fun x y => y = L.next x := by
      refine List.isChain_iff_getElem.2 fun i hi => ?_
      simp only [PlaquetteCurves.loop, List.getElem_iterate, Function.iterate_succ_apply']
    rw [hp, List.isChain_cons_cons] at h
    exact h.2.imp fun _ _ => Or.inl
  rw [hp, List.pairwise_cons, ← List.cons_append, List.pairwise_append] at he hv
  have hmem : ∀ z ∈ x :: l, ∃ w ∈ x :: l, w.2.1 = false ∧ Γ.vert z.1 = Γ.vert w.1 := by
    intro z hz
    rw [(eq_visitPoints_append l x y hy hchain).2.1, List.mem_append, List.mem_flatMap] at hz
    rcases hz with hz | ⟨w, hw, hz⟩
    · exact ⟨x, List.mem_cons_self, hx, L.vert_of_mem_visitPoints hz⟩
    · exact ⟨w, List.mem_cons_of_mem _ (List.mem_filter.1 hw).1,
        by simpa using (List.mem_filter.1 hw).2, L.vert_of_mem_visitPoints hz⟩
  have hsource : Γ.vert (Γ.flip x.1) = Γ.vert (L.start p).1 := by
    have h : joinPoint (L.chord (L.start p)) = x := next_start_of_loop_eq hp
    rw [← h, joinPoint_dart_of_mid ((joinPoint_side _).symm.trans (h ▸ hx)), Γ.flip_flip,
      L.chord_vert]
  let C : StringPath L :=
    { start := x
      inner := l
      stop := y
      source := _
      target := _
      ends_mid := ⟨hx, hy⟩
      source_eq := rfl
      target_eq := rfl
      isChain := hchain
      once := he.2.1
      closed_or_open := Or.inr fun z hz => by
        obtain ⟨w, hw, hw0, hzw⟩ := hmem z hz
        refine ⟨fun h => he.2.2.2 z hz y (by simp) h hy, ?_, ?_⟩
        · rw [hzw, hsource]
          exact (hv.1 w (List.mem_append_left _ hw) (L.start_mid p) hw0).symm
        · rw [hzw]
          exact hv.2.2.2 w hw y (by simp) hw0 hy }
  exact ⟨C, rfl, rfl, hp, h₁, h₂, o₁, o₂, o₃⟩

namespace IsClosedUpBy

variable (h : C.IsClosedUpBy b p)
include h

/-- A path that a curve closes up is open. -/
theorem stop_ne_start : C.stop ≠ C.start := fun h' => by
  have hn := h.loop_eq ▸ L.nodup_loop p
  rw [List.nodup_cons, List.nodup_cons] at hn
  exact hn.2.1 (h' ▸ List.mem_append_right _ List.mem_cons_self)

/-- The curve comes into the source on its first edge and leaves it on that of the path. -/
theorem chord_start : (L.chord (L.start p)).2.1 = false ∧
    Γ.rot (L.start p).1 = Γ.flip C.start.1 := by
  have h' : joinPoint (L.chord (L.start p)) = C.start := next_start_of_loop_eq h.loop_eq
  have h₀ : (L.chord (L.start p)).2.1 = false := by
    rw [← joinPoint_side, h']
    exact C.ends_mid.1
  exact ⟨h₀, by rw [← h', joinPoint_dart_of_mid h₀, Γ.flip_flip, h.turn_source]⟩

/-- The curve comes into the target on the last edge of the path and leaves it on its first one. -/
theorem chord_stop : (L.chord C.stop).2.1 = false ∧
    Γ.rot C.stop.1 = Γ.flip (L.start p).1 := by
  have h' : joinPoint (L.chord C.stop) = L.start p :=
    next_of_loop_eq (l := L.start p :: C.start :: C.inner) (by rw [h.loop_eq]; rfl)
  have h₀ : (L.chord C.stop).2.1 = false := by
    rw [← joinPoint_side, h']
    exact L.start_mid p
  exact ⟨h₀, by rw [← h', joinPoint_dart_of_mid h₀, Γ.flip_flip, h.turn_target]⟩

/-- The first edge of the curve comes into the source. -/
theorem source_eq : C.source = Γ.vert (L.start p).1 := by
  rw [C.source_eq, ← h.chord_start.2, Γ.vert_rot_apply]

/-- The first edge of the curve comes from the target. -/
theorem target_eq : C.target = Γ.vert (Γ.flip (L.start p).1) := by
  rw [C.target_eq, ← h.chord_stop.2, Γ.vert_rot_apply]

/-- The source and the target are different. -/
theorem source_ne_target : C.source ≠ C.target := by
  intro h'
  have hC := C.closed_or_open.resolve_left h.stop_ne_start C.start List.mem_cons_self
  have hv : Γ.vert (Γ.flip (L.start p).1) = Γ.vert (L.start p).1 := by
    rw [← h.target_eq, ← h', h.source_eq]
  rcases L.trivalent.eq_or_eq_or_eq_of_vert_eq hv with h₃ | h₃ | h₃
  · exact Γ.flip_ne _ h₃
  · refine h.branching_loop ?_
    rw [h.chord_start.2] at h₃
    rw [Γ.flip.injective h₃, h.branching_start]
  · have h₄ : C.stop.1 = Γ.rot (L.start p).1 := Γ.rot.injective (by rw [← h₃, h.chord_stop.2])
    exact hC.1 C.ends_mid.1 (by rw [h₄, h.chord_start.2, Γ.edge_flip_apply])

/-- The path does not run along the first edge of the curve. -/
theorem edge_ne {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ C.start :: (C.inner ++ [C.stop])) :
    Γ.edge (L.start p).1 ≠ Γ.edge x.1 := by
  intro h'
  have hv : Γ.vert x.1 = C.source ∨ Γ.vert x.1 = C.target := by
    rw [h.source_eq, h.target_eq]
    exact ((Γ.edge_eq_iff _ _).1 h').imp (congrArg Γ.vert) (congrArg Γ.vert)
  rw [← List.cons_append, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · have hC := C.closed_or_open.resolve_left h.stop_ne_start x hx
    exact hv.elim hC.2.1 hC.2.2
  · rcases (Γ.edge_eq_iff _ _).1 h' with h₃ | h₃
    · exact h.source_ne_target (by rw [h.source_eq, ← h₃, C.target_eq])
    · exact L.trivalent.rot_ne _ (h.chord_stop.2.trans h₃.symm)

/-- The curve runs along no edge twice. -/
theorem pairwise_loop : (L.loop p).Pairwise fun x y =>
    x.2.1 = false → y.2.1 = false → Γ.edge x.1 ≠ Γ.edge y.1 := by
  rw [h.loop_eq, List.pairwise_cons]
  exact ⟨fun x hx _ _ => h.edge_ne hx, pairwise_edge_ne h.stop_ne_start⟩

/-- The visits of the curve are those of the path and one at each of its ends. -/
theorem entries_ofLoop : (ofLoop h.pairwise_loop).entries =
    L.start p :: (C.entries ++ [C.stop]) := by
  have h₁ : (ofLoop h.pairwise_loop).entries = (L.loop p).filter fun x => x.2.1 = false :=
    congrArg (List.filter _) (loop_eq_cons L p).symm
  have h₂ : [C.stop].filter (fun x => x.2.1 = false) = [C.stop] :=
    List.filter_cons_of_pos (by simp [C.ends_mid.2])
  rw [h₁, h.loop_eq, List.filter_cons_of_pos (by simp [L.start_mid]), ← List.cons_append,
    List.filter_append, h₂]
  rfl

/-- At the source the two first edges, of the curve and of the path, come in. -/
theorem rot_source : b.1 (Γ.edge (L.start p).1) = (L.start p).1 ↔
    b.1 (Γ.edge (Γ.rot (L.start p).1)) = Γ.rot (L.start p).1 := by
  refine iff_of_false h.branching_loop ?_
  rw [h.chord_start.2, Γ.edge_flip_apply, h.branching_start]
  exact (Γ.flip_ne _).symm

/-- At the target the last edge of the path and the first one of the curve go out. -/
theorem rot_target : b.1 (Γ.edge C.stop.1) = C.stop.1 ↔
    b.1 (Γ.edge (Γ.rot C.stop.1)) = Γ.rot C.stop.1 := by
  refine iff_of_true h.branching_stop ?_
  rw [h.chord_stop.2, Γ.edge_flip_apply, b.2.dir_edge_eq_flip h.branching_loop]

variable [DecidableEq V]

/-- The vertices of the curve are those of the path with its source and its target. -/
theorem mem_vertices_ofLoop {v : V} : v ∈ (ofLoop h.pairwise_loop).vertices ↔
    v = C.source ∨ v = C.target ∨ v ∈ C.vertices := by
  have h₁ : (ofLoop h.pairwise_loop).vertices = ((L.loop p).map fun x => Γ.vert x.1).toFinset :=
    congrArg (fun l => (l.map fun x => Γ.vert x.1).toFinset) (loop_eq_cons L p).symm
  rw [h₁, h.loop_eq, StringPath.vertices, h.source_eq, C.target_eq]
  simp only [List.map_cons, List.map_append, List.map_nil, List.mem_toFinset, List.mem_cons,
    List.mem_append, List.not_mem_nil, or_false]
  tauto

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

/-- **The transfer matrix of a curve that closes up a path across an empty edge.** The junctions at
the ends of the path become the states of the source and the target. -/
theorem sum_transferMatrix {s u u' : M} {Y' Y : V → Σ a b c, T.V a b c}
    (hs : Y C.source = ⟨T.one, u, u, T.unitR u⟩) (ht : Y C.target = ⟨T.one, u', u', T.unitR u'⟩) :
    ∑ ψ, (ofLoop h.pairwise_loop).transferMatrix T B b s (fun w => Y' w, ψ) (fun w => Y w, ψ) =
      if ((Y' C.source).1 = s ∧ (Y' C.source).2.2.1 = u) ∧
          (Y' C.target).1 = s ∧ (Y' C.target).2.2.1 = u' then
        ((Real.sqrt (T.qdim (Y' C.source).2.1 / (T.qdim s * T.qdim u)) : ℝ) : ℂ) *
          C.transferMatrix T B b s (fun w => Y' w, Y' C.target) (fun w => Y w, Y' C.source)
      else 0 := by
  have h₁ : ∀ k j, junctionMatrix L B b s Y' Y (L.start p) k j =
      if j = ⟨s, T.one, s, T.unitL s⟩ ∧ k = Y' C.source ∧ (Y' C.source).1 = s ∧
          (Y' C.source).2.2.1 = u then
        ((Real.sqrt (T.qdim (Y' C.source).2.1 / (T.qdim s * T.qdim u)) : ℝ) : ℂ) else 0 := by
    intro k j
    change L.visitMatrix T B b s _ (Y' (Γ.vert _), k) (Y (Γ.vert _), j) = _
    rw [← h.source_eq, hs]
    exact visitMatrix_incoming B (L.start_mid p) h.chord_start.1 h.turn_source h.branching_loop
      (mt h.rot_source.2 h.branching_loop) u _ k j
  have h₂ : ∀ k j, junctionMatrix L B b s Y' Y C.stop k j =
      if k = ⟨s, T.one, s, T.unitL s⟩ ∧ j = Y' C.target ∧ (Y' C.target).1 = s ∧
          (Y' C.target).2.2.1 = u' then 1 else 0 := by
    intro k j
    change L.visitMatrix T B b s _ (Y' (Γ.vert _), k) (Y (Γ.vert _), j) = _
    rw [← C.target_eq, ht]
    exact visitMatrix_outgoing B C.ends_mid.2 h.chord_stop.1 h.turn_target h.branching_stop
      (h.rot_target.1 h.branching_stop) u' _ k j
  simp only [transferMatrix_apply_eq_map, h.entries_ofLoop, List.map_cons, List.map_append,
    List.map_nil, List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
    List.cons_append, List.prod_cons, List.prod_append, List.prod_nil, mul_one]
  have e₁ : junctionMatrix L B b s Y' Y (L.start p) = Matrix.single (Y' C.source)
      ⟨s, T.one, s, T.unitL s⟩ (if (Y' C.source).1 = s ∧ (Y' C.source).2.2.1 = u then
        ((Real.sqrt (T.qdim (Y' C.source).2.1 / (T.qdim s * T.qdim u)) : ℝ) : ℂ) else 0) := by
    ext k j
    rw [h₁, Matrix.single_apply, ← ite_and]
    exact if_congr (by tauto) rfl rfl
  have e₂ : junctionMatrix L B b s Y' Y C.stop = Matrix.single ⟨s, T.one, s, T.unitL s⟩
      (Y' C.target) (if (Y' C.target).1 = s ∧ (Y' C.target).2.2.1 = u' then 1 else 0) := by
    ext k j
    rw [h₂, Matrix.single_apply, ← ite_and]
    exact if_congr (by tauto) rfl rfl
  simp only [e₁, e₂, ← mul_assoc, Matrix.single_mul_mul_single]
  refine (Matrix.trace_single_eq_same _ _).trans ?_
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, ← ite_and,
    mul_comm _ ((Real.sqrt _ : ℝ) : ℂ)]

end IsClosedUpBy

end Loop

end FurtherNotions.BoundaryStrings.StringPath
