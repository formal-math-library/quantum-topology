import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.CombinatorialMap.PlaquetteSystem
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Weight

/-!
# The visits of a plaquette curve and the matrix of a visit

The curve of a plaquette of an arbitrary cellulation comes to a vertex across the middle of an
edge, runs through the two hexagons of the vertex and leaves across the middle of an edge. Such a
piece is a visit. A curve may visit a vertex several times and may leave a vertex by the dart by
which it came: it then turns back on the middle of that edge.

During a visit the moving end of the string acts on the state of the vertex and its junction
alone, by slides, swings and twists.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.visitPoints`, `nextEntry`, `exitPoint`, `visitCount`,
  `entryPoint`: the visits of a curve in their order.
* `LatticeConjectures.PlaquetteCurves.localStep`, `visitMatrix`: the action of a visit.

## Main results

* `LatticeConjectures.PlaquetteCurves.loop_eq_flatMap`: a curve is the concatenation of its
  visits.
-/

open CombinatorialMapB

namespace LatticeConjectures.PlaquetteCurves

universe u

variable {D : Type u} [DecidableEq D] {V E F : Type*}

section Visits

variable [Finite D] {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)

/-- The passage to the next point of a curve is injective. -/
theorem next_injective_of_join : Function.Injective L.next := by
  intro x y h
  have h1 := congrArg joinPoint h
  simp only [next, joinPoint_joinPoint] at h1
  exact L.chord.injective h1

/-- The period of a point is positive. -/
theorem minimalPeriod_next_pos (x : Γ.SidePoint L.mid L.corner) :
    0 < Function.minimalPeriod L.next x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (L.next_injective_of_join.mem_periodicPts x)

/-- The points of a curve are the iterates of its start. -/
theorem mem_loop_iff_iterate {p : P} {x : Γ.SidePoint L.mid L.corner} :
    x ∈ L.loop p ↔ ∃ n, L.next^[n] (L.start p) = x := by
  simp only [loop, List.mem_iterate]
  constructor
  · rintro ⟨n, _, rfl⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨_, Nat.mod_lt n (L.minimalPeriod_next_pos _),
      (Function.iterate_mod_minimalPeriod_eq).symm⟩

/-- A curve is closed under passing to a later point. -/
theorem iterate_next_mem_loop {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (n : ℕ) : L.next^[n] x ∈ L.loop p := by
  obtain ⟨m, rfl⟩ := L.mem_loop_iff_iterate.1 hx
  exact L.mem_loop_iff_iterate.2 ⟨n + m, Function.iterate_add_apply _ _ _ _⟩

/-- The number of hexagons that the visit starting at `x` runs through. -/
noncomputable def visitLength (x : Γ.SidePoint L.mid L.corner) : ℕ :=
  sInf {r | 0 < r ∧ (L.next^[r] x).2.1 = false}

/-- The entry point of the next visit. -/
noncomputable def nextEntry (x : Γ.SidePoint L.mid L.corner) : Γ.SidePoint L.mid L.corner :=
  L.next^[L.visitLength x] x

/-- The point at which the visit that starts at `x` leaves its vertex. -/
noncomputable def exitPoint (x : Γ.SidePoint L.mid L.corner) : Γ.SidePoint L.mid L.corner :=
  L.chord (L.next^[L.visitLength x - 1] x)

/-- The points at which the visit that starts at `x` enters a hexagon. -/
noncomputable def visitPoints (x : Γ.SidePoint L.mid L.corner) :
    List (Γ.SidePoint L.mid L.corner) :=
  List.iterate L.next x (L.visitLength x)

/-- A visit has positive length and ends on the middle of an edge. -/
theorem visitLength_spec {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    0 < L.visitLength x ∧ (L.nextEntry x).2.1 = false :=
  Nat.sInf_mem (s := {r | 0 < r ∧ (L.next^[r] x).2.1 = false})
    ⟨_, L.minimalPeriod_next_pos x, by rw [Function.iterate_minimalPeriod]; exact hx⟩

/-- A visit meets no middle of an edge on its way. -/
theorem side_iterate_of_lt {x : Γ.SidePoint L.mid L.corner} {i : ℕ} (h0 : 0 < i)
    (h : i < L.visitLength x) : (L.next^[i] x).2.1 = true := by
  cases hc : (L.next^[i] x).2.1
  · exact absurd ⟨h0, hc⟩ (Nat.notMem_of_lt_sInf h)
  · rfl

/-- The next visit enters across the exit point. -/
theorem joinPoint_exitPoint {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    joinPoint (L.exitPoint x) = L.nextEntry x := by
  obtain ⟨h0, -⟩ := L.visitLength_spec hx
  obtain ⟨k, hk⟩ : ∃ k, L.visitLength x = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
  rw [nextEntry, exitPoint, hk, Function.iterate_succ_apply']
  rfl

/-- The exit point is on the middle of an edge. -/
theorem exitPoint_side {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    (L.exitPoint x).2.1 = false := by
  rw [← joinPoint_side, L.joinPoint_exitPoint hx]
  exact (L.visitLength_spec hx).2

/-- The next visit enters at the other end of the edge of the exit. -/
theorem nextEntry_dart {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    (L.nextEntry x).1 = Γ.flip (L.exitPoint x).1 := by
  rw [← L.joinPoint_exitPoint hx, joinPoint_dart_of_mid (L.exitPoint_side hx)]

/-- The exit and the next entry lie on one edge. -/
theorem edge_nextEntry {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    Γ.edge (L.nextEntry x).1 = Γ.edge (L.exitPoint x).1 := by
  rw [L.nextEntry_dart hx, Γ.edge_flip_apply]

/-- The points of a visit lie at one vertex. -/
theorem vert_iterate_of_lt {x : Γ.SidePoint L.mid L.corner} :
    ∀ {i : ℕ}, i < L.visitLength x → Γ.vert (L.next^[i] x).1 = Γ.vert x.1
  | 0, _ => rfl
  | i + 1, h => by
    have hc : (L.chord (L.next^[i] x)).2.1 = true := by
      rw [← joinPoint_side]
      have h1 := L.side_iterate_of_lt i.succ_pos h
      rwa [Function.iterate_succ_apply'] at h1
    rw [Function.iterate_succ_apply', next, joinPoint_dart_of_corner hc, L.chord_vert,
      vert_iterate_of_lt (i := i) (by omega)]

/-- The points of a visit lie at the vertex of its entry point. -/
theorem vert_of_mem_visitPoints {x y : Γ.SidePoint L.mid L.corner}
    (hy : y ∈ L.visitPoints x) : Γ.vert y.1 = Γ.vert x.1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iterate.1 hy
  exact L.vert_iterate_of_lt hi

/-- The exit point lies at the vertex of the visit. -/
theorem vert_exitPoint {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    Γ.vert (L.exitPoint x).1 = Γ.vert x.1 := by
  obtain ⟨h0, -⟩ := L.visitLength_spec hx
  rw [exitPoint, L.chord_vert, L.vert_iterate_of_lt (by omega)]

/-- The points between two middles of edges are those of the visits that start between them. -/
theorem exists_iterate_eq_flatMap_visitPoints :
    ∀ (n : ℕ) (x : Γ.SidePoint L.mid L.corner), x.2.1 = false → (L.next^[n] x).2.1 = false →
      ∃ m, L.nextEntry^[m] x = L.next^[n] x ∧
        List.iterate L.next x n = (List.iterate L.nextEntry x m).flatMap L.visitPoints := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨0, rfl, rfl⟩
    · have hle : L.visitLength x ≤ n := Nat.sInf_le ⟨hpos, hn⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      obtain ⟨h0, h1⟩ := L.visitLength_spec hx
      have he : L.next^[k] (L.nextEntry x) = L.next^[n] x := by
        rw [nextEntry, ← Function.iterate_add_apply, hk, add_comm]
      obtain ⟨m, hm, hl⟩ := ih k (by omega) (L.nextEntry x) h1 (by rw [he]; exact hn)
      refine ⟨m + 1, by rw [Function.iterate_succ_apply, hm, he], ?_⟩
      rw [List.iterate, List.flatMap_cons, hk, List.iterate_add]
      exact congrArg (L.visitPoints x ++ ·) hl

/-- The number of visits of a plaquette curve. -/
noncomputable def visitCount (p : P) : ℕ :=
  Function.minimalPeriod L.nextEntry (L.start p)

/-- The entry point of visit number `i` of a plaquette, counted from its start. -/
noncomputable def entryPoint (p : P) (i : ℕ) : Γ.SidePoint L.mid L.corner :=
  L.nextEntry^[i] (L.start p)

/-- After all its visits a curve is back at its start. -/
theorem entryPoint_visitCount (p : P) : L.entryPoint p (L.visitCount p) = L.start p :=
  Function.iterate_minimalPeriod

/-- The first visit starts at the start. -/
theorem entryPoint_zero (p : P) : L.entryPoint p 0 = L.start p :=
  rfl

/-- The entry point after visit number `i`. -/
theorem entryPoint_succ (p : P) (i : ℕ) :
    L.entryPoint p (i + 1) = L.nextEntry (L.entryPoint p i) :=
  Function.iterate_succ_apply' _ _ _

/-- The number of visits is positive, and a curve is the concatenation of its visits. -/
theorem visitCount_pos_and_loop_eq (p : P) : 0 < L.visitCount p ∧
    L.loop p = ((List.range (L.visitCount p)).map (L.entryPoint p)).flatMap L.visitPoints := by
  obtain ⟨m, hm, hl⟩ := L.exists_iterate_eq_flatMap_visitPoints
    (Function.minimalPeriod L.next (L.start p)) (L.start p) (L.start_mid p)
    (by rw [Function.iterate_minimalPeriod]; exact L.start_mid p)
  have hl' : L.loop p = (List.iterate L.nextEntry (L.start p) m).flatMap L.visitPoints := hl
  rw [Function.iterate_minimalPeriod] at hm
  have hm0 : 0 < m := by
    refine Nat.pos_of_ne_zero fun h => ?_
    have h' : L.start p ∈ L.loop p := L.mem_loop_iff_iterate.2 ⟨0, rfl⟩
    rw [hl', h] at h'
    simp at h'
  have hper : Function.IsPeriodicPt L.nextEntry m (L.start p) := hm
  have hpos := hper.minimalPeriod_pos hm0
  have hle := hper.minimalPeriod_le hm0
  suffices heq : L.visitCount p = m by
    refine ⟨heq ▸ hm0, ?_⟩
    rw [heq, hl']
    exact congrArg (List.flatMap L.visitPoints) (List.range_map_iterate _ _ _).symm
  by_contra hne
  have hlt : L.visitCount p < m := lt_of_le_of_ne hle hne
  have hnd := hl' ▸ L.nodup_loop p
  rw [List.nodup_flatMap] at hnd
  have hdis := List.pairwise_iff_getElem.1 hnd.2 0 (L.visitCount p) (by simpa using hm0)
    (by simpa using hlt) hpos
  simp only [List.getElem_iterate, visitCount, Function.iterate_minimalPeriod,
    Function.onFun] at hdis
  have hmem : L.start p ∈ L.visitPoints (L.start p) :=
    List.mem_iterate.2 ⟨0, (L.visitLength_spec (L.start_mid p)).1, rfl⟩
  exact hdis (by simpa using hmem) (by simpa using hmem)

/-- A curve has at least one visit. -/
theorem visitCount_pos (p : P) : 0 < L.visitCount p :=
  (L.visitCount_pos_and_loop_eq p).1

/-- A curve is the concatenation of its visits. -/
theorem loop_eq_flatMap (p : P) :
    L.loop p = ((List.range (L.visitCount p)).map (L.entryPoint p)).flatMap L.visitPoints :=
  (L.visitCount_pos_and_loop_eq p).2

/-- Entry points are on the curve. -/
theorem entryPoint_mem_loop (p : P) : ∀ i, L.entryPoint p i ∈ L.loop p
  | 0 => L.mem_loop_iff_iterate.2 ⟨0, rfl⟩
  | i + 1 => by
    rw [entryPoint, Function.iterate_succ_apply']
    exact L.iterate_next_mem_loop (entryPoint_mem_loop p i) _

/-- Entry points are on middles of edges. -/
theorem entryPoint_side (p : P) : ∀ i, (L.entryPoint p i).2.1 = false
  | 0 => L.start_mid p
  | i + 1 => by
    rw [entryPoint, Function.iterate_succ_apply']
    exact (L.visitLength_spec (entryPoint_side p i)).2

/-- The entry points of one round are distinct. -/
theorem entryPoint_injOn (p : P) {i j : ℕ} (hi : i < L.visitCount p) (hj : j < L.visitCount p)
    (h : L.entryPoint p i = L.entryPoint p j) : i = j :=
  (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).1 h

/-- An entry point of one round is the start only for the first visit. -/
theorem entryPoint_eq_start_iff (p : P) {i : ℕ} (hi : i < L.visitCount p) :
    L.entryPoint p i = L.start p ↔ i = 0 :=
  ⟨fun h => L.entryPoint_injOn p hi (L.visitCount_pos p) h, fun h => h ▸ rfl⟩

/-- Every point of a curve belongs to one of its visits. -/
theorem exists_mem_visitPoints {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p) :
    ∃ i < L.visitCount p, x ∈ L.visitPoints (L.entryPoint p i) := by
  rw [L.loop_eq_flatMap] at hx
  simpa using hx

/-- Every point of a curve on the middle of an edge is an entry point. -/
theorem exists_entryPoint_eq {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) : ∃ i < L.visitCount p, L.entryPoint p i = x := by
  obtain ⟨i, hi, hxi⟩ := L.exists_mem_visitPoints hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iterate.1 hxi
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact ⟨i, hi, rfl⟩
  · rw [L.side_iterate_of_lt hj0 hj] at hx0
    simp at hx0

/-- The exit of a visit is on an edge of the curve. -/
theorem exitPoint_edge_mem {p : P} {i : ℕ} :
    ∃ x ∈ L.loop p, x.2.1 = false ∧ Γ.edge x.1 = Γ.edge (L.exitPoint (L.entryPoint p i)).1 :=
  ⟨L.entryPoint p (i + 1), L.entryPoint_mem_loop p _, L.entryPoint_side p _, by
    rw [entryPoint_succ, L.edge_nextEntry (L.entryPoint_side p i)]⟩

end Visits

section Matrices

variable {M : Type u} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)
  (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

/-- The steps of the end during the visit that starts at `x`, without the passage of the waiting
junction that may come before it. -/
noncomputable def visitSteps (x : Γ.SidePoint L.mid L.corner) : List (LoopStep D) :=
  (L.visitPoints x).flatMap fun y => L.chordSteps b y (L.chord y)

/-- The matrix of one step on the state of its vertex and the moving junction: a turn multiplies
by its twist, and the passage of the waiting junction, which is no step of a visit, is left
out. -/
noncomputable def localStep (s : M) :
    LoopStep D → Matrix ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ
  | Sum.inl (Sum.inl d) => T.slideMatrix Γ b s d
  | Sum.inl (Sum.inr (d, top, back)) => Matrix.of fun X' X =>
      if X'.1 = X.1 then T.crossMatrix B Γ b s d top back X'.2 X.2 else 0
  | Sum.inr (Sum.inl top) =>
      (if top then star (T.topologicalSpin B s) else T.topologicalSpin B s) • 1
  | Sum.inr (Sum.inr _) => 1

/-- The matrix of the visit that starts at `x` on the state of its vertex and the moving
junction: the product of its steps, the first one on the right. -/
noncomputable def visitMatrix (s : M) (x : Γ.SidePoint L.mid L.corner) :
    Matrix ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ :=
  (((L.visitSteps b x).map (localStep (Γ := Γ) T B b s)).reverse).prod

variable {L b}

omit [DecidableEq V] in
/-- A step of a chord is a slide at its vertex, a swing or a turn. -/
theorem vert_of_mem_chordSteps {x y : Γ.SidePoint L.mid L.corner} {σ : LoopStep D}
    (h : σ ∈ L.chordSteps b x y) :
    (∀ d, σ = Sum.inl (Sum.inl d) → Γ.vert d = Γ.vert x.1) ∧
      ∀ q, σ ≠ Sum.inr (Sum.inr q) := by
  have key : (∃ d, σ = Sum.inl (Sum.inl d) ∧ Γ.vert d = Γ.vert x.1) ∨
      (∃ q, σ = Sum.inl (Sum.inr q)) ∨ ∃ top, σ = Sum.inr (Sum.inl top) := by
    unfold chordSteps at h
    by_cases h1 : legsPassed x y = 0 ∧ x.2.1 = false ∧ y.2.1 = false
    · rw [if_pos h1] at h
      split_ifs at h
      · simp at h
      · exact Or.inr (Or.inr ⟨_, List.mem_singleton.1 h⟩)
    · rw [if_neg h1] at h
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons] at h
      rcases h with h | ⟨j, -, h | h⟩
      · split_ifs at h
        · exact Or.inr (Or.inl ⟨_, List.mem_singleton.1 h⟩)
        · simp at h
      · exact Or.inl ⟨_, h, Γ.vert_rot_pow_apply _ _⟩
      · split_ifs at h
        · exact Or.inr (Or.inl ⟨_, List.mem_singleton.1 h⟩)
        · simp at h
        · exact Or.inr (Or.inl ⟨_, List.mem_singleton.1 h⟩)
  rcases key with ⟨d, rfl, hd⟩ | ⟨q, rfl⟩ | ⟨top, rfl⟩
  · exact ⟨fun d' e => Sum.inl.inj (Sum.inl.inj e) ▸ hd, fun q => by simp⟩
  all_goals exact ⟨fun d' e => by simp at e, fun q => by simp⟩

/-- The vertices of a plaquette are the vertices of its visits. -/
theorem mem_plaquetteVertices_iff_exists_entryPoint {p : P} {v : V} :
    v ∈ L.plaquetteVertices p ↔ ∃ i < L.visitCount p, Γ.vert (L.entryPoint p i).1 = v := by
  simp only [plaquetteVertices, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi, hxi⟩ := L.exists_mem_visitPoints hx
    exact ⟨i, hi, (L.vert_of_mem_visitPoints hxi).symm⟩
  · rintro ⟨i, _, rfl⟩
    exact ⟨_, L.entryPoint_mem_loop p i, rfl⟩

/-- The vertex of a visit is a vertex of the plaquette. -/
theorem vert_entryPoint_mem (p : P) (i : Fin (L.visitCount p)) :
    Γ.vert (L.entryPoint p i).1 ∈ L.plaquetteVertices p :=
  L.mem_plaquetteVertices_iff_exists_entryPoint.2 ⟨i, i.isLt, rfl⟩

omit [DecidableEq V] in
/-- A step of a visit is a slide at its vertex, a swing or a turn. -/
theorem vert_of_mem_visitSteps {x : Γ.SidePoint L.mid L.corner} {σ : LoopStep D}
    (h : σ ∈ L.visitSteps b x) :
    (∀ d, σ = Sum.inl (Sum.inl d) → Γ.vert d = Γ.vert x.1) ∧
      ∀ q, σ ≠ Sum.inr (Sum.inr q) := by
  obtain ⟨y, hy, hσ⟩ := List.mem_flatMap.1 h
  obtain ⟨h1, h2⟩ := vert_of_mem_chordSteps hσ
  exact ⟨fun d hd => (h1 d hd).trans (L.vert_of_mem_visitPoints hy), h2⟩

end Matrices

end LatticeConjectures.PlaquetteCurves
