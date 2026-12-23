/-
The visits of a loop at a splitting vertex.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingChord
import Canon.Lemmas.FusionTheory.WalkerWang.VisitMatrix

/-!
# The visit of a loop at a splitting vertex as a walk

Let `r` be the root of a vertex and an edge coming in, so that the vertex splits. Seen with the
root below, `Γ.rot r` is the second leg and the dart after it the first. The points of the two
hexagons of the vertex become stops, and a visit of a loop becomes a sequence of chords. In the
coordinates of trees its matrix is the transpose of the matrix of the walk along these chords.

## Main results

* `FusionTheory.exists_visit`: the chords of a visit.
* `FusionTheory.visitMatrix_treePair`, `FusionTheory.visitMatrix_eq_matrix`: the matrix of a
  visit is that of its walk.
* `FusionTheory.exists_treePair_of_visitMatrix_ne_zero`: it has no other entries.
* `FusionTheory.eq_of_stopOf_eq`, `FusionTheory.stopOf_rank_noncrossing`: the points of a sheet
  have different ranks and two of its chords do not interleave.
-/

open CombinatorialMapB

universe u

namespace FusionTheory

open SplittingVertex

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D]
  (Γ : CombinatorialMapB D V E F)

/-! ### Legs and darts -/

/-- The leg of a dart at the vertex of `r`, which is the root. -/
def legOf (r d : D) : Leg := if d = r then .root else if d = Γ.rot r then .snd else .fst

/-- The dart of a leg of the vertex with root `r`. -/
def dartOf (r : D) : Leg → D
  | .root => r
  | .snd => Γ.rot r
  | .fst => Γ.rot (Γ.rot r)

/-- The stop of a side point at the vertex with root `r`. -/
def stopOf (r : D) {mid : E → Bool → ℕ} {corner : D → ℕ} (y : Γ.SidePoint mid corner) :
    Stop :=
  ⟨legOf Γ r y.1, y.2.1, y.2.2.2⟩

/-- A position as a dart and the side of the end, seen from the vertex. -/
def seenPos (r : D) (P : Pos) : D × Bool :=
  (dartOf Γ r P.1, if P.1 = .root then !P.2 else P.2)

/-- A step as a step at the vertex with root `r`. -/
def localOf (r : D) : Step → D ⊕ (D × Bool × Bool)
  | .slide l => .inl (dartOf Γ r l)
  | .swing l o back => .inr (dartOf Γ r l, o, back)

/-- The state and the junction of a tree. -/
def treePair {T : FusionTheory M} {s u a b : M} {P : Pos} (t : Tree T s P u a b) :
    (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) :=
  (t.state, t.junction)

/-- The state and the junction determine a tree with given outer labels. -/
theorem treePair_injective {T : FusionTheory M} {s u a b : M} {P : Pos} :
    Function.Injective (treePair : Tree T s P u a b → _) := by
  rcases P with ⟨(_ | _ | _), (_ | _)⟩ <;> rintro ⟨d, j, i⟩ ⟨d', j', i'⟩ h
  all_goals
    obtain rfl : d = d' := by
      first
      | exact congrArg (fun X => X.1.2.2.1) h
      | exact congrArg (fun X => X.1.1) h
      | exact congrArg (fun X => X.1.2.1) h
    simp [treePair, Tree.state, Tree.junction] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

variable {Γ} {r : D} (hΓ : Γ.IsTrivalent)
include hΓ

omit [DecidableEq D] in
/-- Rotating the dart of a leg gives the dart of the next leg. -/
theorem rot_dartOf (r : D) (l : Leg) : Γ.rot (dartOf Γ r l) = dartOf Γ r l.next := by
  cases l
  · rfl
  · exact hΓ.rot_rot_rot r
  · rfl

omit [DecidableEq D] in
/-- Rotating the dart of a leg several times gives the dart of the leg that many steps on. -/
theorem rot_pow_dartOf (r : D) (l : Leg) (j : ℕ) :
    (Γ.rot ^ j) (dartOf Γ r l) = dartOf Γ r (Leg.next^[j] l) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply', rot_dartOf hΓ]

omit [DecidableEq D] in
/-- Different legs have different darts. -/
theorem dartOf_injective (r : D) : Function.Injective (dartOf Γ r) := by
  have h1 := hΓ.rot_ne r
  have h2 := hΓ.rot_rot_ne r
  have h3 := hΓ.rot_rot_ne_rot r
  rintro (_ | _ | _) (_ | _ | _) h <;>
    first
    | rfl
    | exact absurd h h1
    | exact absurd h h2
    | exact absurd h h3
    | exact absurd h.symm h1
    | exact absurd h.symm h2
    | exact absurd h.symm h3

omit [DecidableEq D] in
/-- Every dart at the vertex of the root is the dart of some leg. -/
theorem exists_dartOf_eq {d : D} (hd : Γ.vert d = Γ.vert r) : ∃ l, dartOf Γ r l = d := by
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd with rfl | rfl | rfl
  exacts [⟨.root, rfl⟩, ⟨.snd, rfl⟩, ⟨.fst, rfl⟩]

/-- The leg of the dart of a leg is that leg. -/
theorem legOf_dartOf (r : D) (l : Leg) : legOf Γ r (dartOf Γ r l) = l := by
  have h1 := hΓ.rot_ne r
  have h2 := hΓ.rot_rot_ne r
  have h3 := hΓ.rot_rot_ne_rot r
  cases l
  · exact if_pos rfl
  · exact (if_neg h2).trans (if_neg h3)
  · exact (if_neg h1).trans (if_pos rfl)

/-- The dart of the leg of a dart at the vertex is that dart. -/
theorem dartOf_legOf {d : D} (hd : Γ.vert d = Γ.vert r) : dartOf Γ r (legOf Γ r d) = d := by
  obtain ⟨l, rfl⟩ := exists_dartOf_eq hΓ hd
  rw [legOf_dartOf hΓ]

/-- Two darts at the vertex with the same leg are equal. -/
theorem legOf_inj {d d' : D} (hd : Γ.vert d = Γ.vert r) (hd' : Γ.vert d' = Γ.vert r)
    (h : legOf Γ r d = legOf Γ r d') : d = d' := by
  rw [← dartOf_legOf hΓ hd, h, dartOf_legOf hΓ hd']

variable {b : {dir : E → D // Γ.IsBranching dir}}
  (hr : Γ.IsRoot b.1 r) (hin : b.1 (Γ.edge r) ≠ r)
include hr hin

omit hΓ in
/-- At a splitting vertex the legs are outgoing. -/
theorem dir_dartOf_iff (l : Leg) :
    b.1 (Γ.edge (dartOf Γ r l)) = dartOf Γ r l ↔ l ≠ .root := by
  obtain ⟨hA, hB⟩ := hr
  cases l <;> simp [dartOf, hin] <;> simp_all

omit [DecidableEq D] hin in
/-- The dart of a leg is the root exactly for the root leg. -/
theorem isRoot_dartOf_iff (l : Leg) : Γ.IsRoot b.1 (dartOf Γ r l) ↔ l = .root := by
  refine ⟨fun h => dartOf_injective hΓ r (b.2.isRoot_unique hΓ ?_ h hr), fun h => h ▸ hr⟩
  cases l <;> simp [dartOf, Γ.vert_rot_apply]

/-- The label of a state on the dart of a leg is the label of that leg in the state. -/
theorem stateLabel_dartOf {T : FusionTheory M} (x : Σ a b c, T.V a b c) (l : Leg) :
    stateLabel Γ b.1 x (dartOf Γ r l) =
      match l with
        | .root => x.2.2.1
        | .fst => x.1
        | .snd => x.2.1 := by
  simp only [stateLabel, rot_dartOf hΓ, isRoot_dartOf_iff hΓ hr,
    dir_dartOf_iff hr hin]
  cases l <;> simp [Leg.next]

variable {T : FusionTheory M} {s : M}

/-- A tree fits at its position and shows its outer labels. -/
theorem fits_treePair {u a c : M} {P : Pos} (t : Tree T s P u a c) :
    T.Fits Γ b s (seenPos Γ r P) (treePair t) ∧
      ∀ l, T.frameLabel Γ b (seenPos Γ r P) (treePair t) (dartOf Γ r l) =
        match l with
          | .root => u
          | .fst => a
          | .snd => c := by
  rcases P with ⟨(_ | _ | _), (_ | _)⟩ <;>
  · refine ⟨?_, fun l => ?_⟩
    · simp [Fits, seenPos, treePair, stringLabel, innerLabel, stateLabel_dartOf hΓ hr hin,
        dir_dartOf_iff hr hin, Tree.state, Tree.junction]
    · cases l <;> simp [frameLabel, seenPos, treePair, outerLabel,
        (dartOf_injective hΓ r).eq_iff, stateLabel_dartOf hΓ hr hin,
        dir_dartOf_iff hr hin, Tree.state, Tree.junction]

/-- A state and junction that fit at a position are a tree with the labels that they show. -/
theorem exists_treePair_eq {P : Pos} {X : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)}
    (h : T.Fits Γ b s (seenPos Γ r P) X) {u a c : M}
    (hu : T.frameLabel Γ b (seenPos Γ r P) X (dartOf Γ r .root) = u)
    (ha : T.frameLabel Γ b (seenPos Γ r P) X (dartOf Γ r .fst) = a)
    (hc : T.frameLabel Γ b (seenPos Γ r P) X (dartOf Γ r .snd) = c) :
    ∃ t : Tree T s P u a c, treePair t = X := by
  obtain ⟨⟨x₁, x₂, x₃, ψ⟩, ⟨j₁, j₂, j₃, χ⟩⟩ := X
  rcases P with ⟨(_ | _ | _), (_ | _)⟩ <;>
  · simp [Fits, seenPos, stringLabel, innerLabel, stateLabel_dartOf hΓ hr hin,
      dir_dartOf_iff hr hin] at h
    simp [frameLabel, seenPos, outerLabel, (dartOf_injective hΓ r).eq_iff,
      stateLabel_dartOf hΓ hr hin, dir_dartOf_iff hr hin] at hu ha hc
    obtain ⟨rfl, rfl⟩ := h
    subst hu ha hc
    exact ⟨⟨_, χ, ψ⟩, rfl⟩

variable (B : T.Braiding)

/-- The matrix of a step in trees. -/
theorem localStep_treePair (st : Step) {u a c : M} (t : Tree T s st.src u a c)
    (t' : Tree T s st.tgt u a c) :
    T.localStep B Γ b s (localOf Γ r st) (treePair t') (treePair t) =
      st.coeff B s u a c t t' := by
  rcases st with ⟨(_ | _ | _)⟩ | ⟨(_ | _ | _), o, back⟩ <;>
    obtain ⟨d, j, i⟩ := t <;> obtain ⟨d', j', i'⟩ := t'
  all_goals
    simp only [localOf, localStep, Matrix.of_apply, slideMatrix, crossMatrix, rot_dartOf hΓ,
      isRoot_dartOf_iff hΓ hr, dir_dartOf_iff hr hin, Leg.next, reduceCtorEq,
      if_true, if_false, not_true, not_false_eq_true, ne_eq]
    dsimp only [treePair, Tree.state, Tree.junction, Step.coeff, Step.src, Step.tgt]
    simp only [Matrix.sum_apply]
  · rw [Fintype.sum_eq_single a, Fintype.sum_eq_single c, Fintype.sum_eq_single u,
      Fintype.sum_eq_single (⟨d, i, j⟩ : Σ e, T.V a c e × T.V e s u),
      Fintype.sum_eq_single (⟨d', i', j'⟩ : Σ e, T.V a e u × T.V c s e)]
    · simp
    all_goals
      intro z hz
      repeat refine Finset.sum_eq_zero fun _ _ => ?_
      rw [Matrix.single_apply, if_neg]
      rintro ⟨e1, e2⟩
      simp only [Prod.mk.injEq, Sigma.mk.injEq] at e1 e2
      aesop
  · rw [Fintype.sum_eq_single a, Fintype.sum_eq_single c, Fintype.sum_eq_single u,
      Fintype.sum_eq_single (⟨d, j, i⟩ : Σ e, T.V s a e × T.V e c u),
      Fintype.sum_eq_single (⟨d', j', i'⟩ : Σ e, T.V s e u × T.V a c e)]
    · simp
    all_goals
      intro z hz
      repeat refine Finset.sum_eq_zero fun _ _ => ?_
      rw [Matrix.single_apply, if_neg]
      rintro ⟨e1, e2⟩
      simp only [Prod.mk.injEq, Sigma.mk.injEq] at e1 e2
      aesop
  · rw [Fintype.sum_eq_single a, Fintype.sum_eq_single c, Fintype.sum_eq_single u,
      Fintype.sum_eq_single (⟨d', j', i'⟩ : Σ e, T.V a s e × T.V e c u),
      Fintype.sum_eq_single (⟨d, i, j⟩ : Σ e, T.V a e u × T.V s c e)]
    · simp
    all_goals
      intro z hz
      repeat refine Finset.sum_eq_zero fun _ _ => ?_
      rw [Matrix.single_apply, if_neg]
      rintro ⟨e1, e2⟩
      simp only [Prod.mk.injEq, Sigma.mk.injEq] at e1 e2
      aesop
  · split
    next h =>
      cases h
      rw [Fintype.sum_eq_single d, Fintype.sum_eq_single u, Fintype.sum_eq_single j,
        Fintype.sum_eq_single j']
      · unfold pushCoeff
        rw [Fintype.sum_eq_single j' fun z hz => if_neg fun e => hz (by cases e; rfl)]
        refine Eq.trans ?_ (congrArg _ (if_pos rfl).symm)
        cases o <;> cases back <;>
          simp [Step.phase, turnPhase, Braiding.exchangeMatrix, Braiding.clockwise, mul_comm]
      all_goals
        intro z hz
        repeat refine Finset.sum_eq_zero fun _ _ => ?_
        rw [Matrix.single_apply, if_neg]
        rintro ⟨e1, e2⟩
        aesop
    next h =>
      exact (mul_eq_zero_of_right _ <|
        Finset.sum_eq_zero fun z _ => if_neg fun e => h (by cases e; rfl)).symm
  · split
    next h =>
      cases h
      rw [Fintype.sum_eq_single a, Fintype.sum_eq_single d, Fintype.sum_eq_single j,
        Fintype.sum_eq_single j']
      · unfold pushCoeff
        rw [Fintype.sum_eq_single j' fun z hz => if_neg fun e => hz (by cases e; rfl)]
        refine Eq.trans ?_ (if_pos rfl).symm
        cases o <;> simp [Braiding.exchangeMatrix, Braiding.clockwise]
      all_goals
        intro z hz
        repeat refine Finset.sum_eq_zero fun _ _ => ?_
        rw [Matrix.single_apply, if_neg]
        rintro ⟨e1, e2⟩
        aesop
    next h =>
      exact (Finset.sum_eq_zero fun z _ => if_neg fun e => h (by cases e; rfl)).symm
  · split
    next h =>
      cases h
      rw [Fintype.sum_eq_single c, Fintype.sum_eq_single d, Fintype.sum_eq_single j,
        Fintype.sum_eq_single j']
      · unfold pushCoeff
        rw [Fintype.sum_eq_single j' fun z hz => if_neg fun e => hz (by cases e; rfl)]
        refine Eq.trans ?_ (if_pos rfl).symm
        cases o <;> simp [Braiding.exchangeMatrix, Braiding.clockwise]
      all_goals
        intro z hz
        repeat refine Finset.sum_eq_zero fun _ _ => ?_
        rw [Matrix.single_apply, if_neg]
        rintro ⟨e1, e2⟩
        aesop
    next h =>
      exact (Finset.sum_eq_zero fun z _ => if_neg fun e => h (by cases e; rfl)).symm

omit [DecidableEq D] hr hin in
/-- A step fits both ends. -/
theorem isWalk_localOf (st : Step) :
    IsWalk Γ (seenPos Γ r st.src) (seenPos Γ r st.tgt) [localOf Γ r st] := by
  rcases st with ⟨(_ | _ | _)⟩ | ⟨(_ | _ | _), o, back⟩ <;>
    simp [IsWalk, seenPos, localOf, Step.src, Step.tgt, rot_dartOf hΓ, Leg.next]

/-- The matrix of the steps of a walk in trees is that of the walk, the first step on the
right. -/
theorem prod_localStep_treePair {u a c : M} : ∀ {P Q : Pos} (w : Walk P Q)
    (t : Tree T s P u a c) (t' : Tree T s Q u a c),
    (((w.steps.map (localOf Γ r)).map (T.localStep B Γ b s)).reverse).prod
      (treePair t') (treePair t) = w.coeff B s u a c t t'
  | _, _, .nil P, t, t' => by
    simp [Walk.steps, Walk.coeff, Matrix.one_apply, treePair_injective.eq_iff, eq_comm]
  | _, _, .cons st w, t, t' => by
    simp only [Walk.steps, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton, Matrix.mul_apply, Walk.coeff]
    symm
    refine Fintype.sum_of_injective treePair treePair_injective _ _ (fun Y hY => ?_)
      fun t₁ => by
        rw [prod_localStep_treePair w t₁ t', localStep_treePair hΓ hr hin B, mul_comm]
    by_contra hne
    have hz :
        (([localOf Γ r st].map (T.localStep B Γ b s)).reverse).prod Y (treePair t) ≠ 0 := by
      simpa using right_ne_zero_of_mul hne
    obtain ⟨g1, -, g3⟩ := fits_of_prod_ne_zero hΓ (isWalk_localOf hΓ st) hz
    obtain ⟨f1, f2⟩ := fits_treePair hΓ hr hin t
    have hv : ∀ l l', Γ.vert (dartOf Γ r l) = Γ.vert (dartOf Γ r l') := fun l l' => by
      cases l <;> cases l' <;> simp [dartOf, Γ.vert_rot_apply]
    exact hY (exists_treePair_eq hΓ hr hin (g1.1 f1) ((g3 _ (hv _ _)).trans (f2 .root))
      ((g3 _ (hv _ _)).trans (f2 .fst)) ((g3 _ (hv _ _)).trans (f2 .snd)))

/-! ### The chords of a visit -/

variable {P : Type*} (L : Γ.PlaquetteSystem P)

/-- The position seen at the stop of a side point is the dart and side of that point. -/
theorem seenPos_stopOf {y : Γ.SidePoint L.mid L.corner} (hy : Γ.vert y.1 = Γ.vert r) :
    seenPos Γ r (stopOf Γ r y).pos = (y.1, endSide Γ b L y) := by
  obtain ⟨d, k, o, i⟩ := y
  obtain ⟨l, rfl⟩ := exists_dartOf_eq hΓ hy
  cases l <;> cases k <;>
    simp [stopOf, legOf_dartOf hΓ, Stop.pos, seenPos, endSide, dir_dartOf_iff hr hin]

omit hr hin in
/-- The legs passed between two stops are those passed between their side points. -/
theorem legsPassed_stopOf {y z : Γ.SidePoint L.mid L.corner} (hy : Γ.vert y.1 = Γ.vert r)
    (hz : Γ.vert z.1 = Γ.vert r) :
    (stopOf Γ r y).legsPassed (stopOf Γ r z) = legsPassed y z := by
  obtain ⟨d, k, o, i⟩ := y
  obtain ⟨d', k', o', i'⟩ := z
  obtain ⟨l, rfl⟩ := exists_dartOf_eq hΓ hy
  obtain ⟨l', rfl⟩ := exists_dartOf_eq hΓ hz
  simp [Stop.legsPassed, legsPassed, stopOf, legOf_dartOf hΓ, rot_dartOf hΓ,
    (dartOf_injective hΓ r).eq_iff]

/-- The steps of a chord at the vertex. -/
theorem map_localOf_steps {y : Γ.SidePoint L.mid L.corner} (hy : Γ.vert y.1 = Γ.vert r)
    (c : Chord) (ho : c.over = y.2.2.1) (hsrc : c.src = stopOf Γ r y)
    (htgt : c.tgt = stopOf Γ r (L.chord y)) :
    c.steps.map (localOf Γ r) = chordSteps Γ b L y (L.chord y) := by
  have hz : Γ.vert (L.chord y).1 = Γ.vert r := (L.chord_vert y).trans hy
  simp only [Chord.steps, chordSteps, ho, hsrc, htgt, legsPassed_stopOf hΓ L hy hz,
    List.map_append, List.map_flatMap]
  generalize legsPassed y (L.chord y) = k
  obtain ⟨l, hl⟩ := exists_dartOf_eq hΓ hy
  obtain ⟨l', hl'⟩ := exists_dartOf_eq hΓ hz
  simp only [stopOf, ← hl, ← hl', legOf_dartOf hΓ, dir_dartOf_iff hr hin,
    rot_pow_dartOf hΓ, ne_eq, not_not]
  congr 1
  · split_ifs <;> simp_all [localOf]
  · congr 1
    funext j
    split_ifs <;> simp_all [localOf]

omit hr hin hΓ in
/-- The stop of a point on a corner is that of its other side. -/
theorem stopOf_joinPoint (r : D) :
    ∀ {y : Γ.SidePoint L.mid L.corner}, y.2.1 = true →
      stopOf Γ r (joinPoint y) = stopOf Γ r y
  | ⟨_, true, _, _⟩, _ => rfl
  | ⟨_, false, _, _⟩, h => by simp at h

omit hr hin in
/-- The chords from a point through corners. -/
theorem exists_visit_of_corners : ∀ (n : ℕ) (y : Γ.SidePoint L.mid L.corner),
    Γ.vert y.1 = Γ.vert r →
    (∀ i < n, (L.chord (L.next^[i] y)).2.1 = true) →
    (y.2.1 = true ∨ (n = 0 → (L.chord y).1 ≠ y.1)) →
    ∃ v : Visit (stopOf Γ r y) (stopOf Γ r (L.chord (L.next^[n] y))),
      v.chords.map (fun c => (c.over, c.src, c.tgt)) = (List.iterate L.next y (n + 1)).map
        fun z => (z.2.2.1, stopOf Γ r z, stopOf Γ r (L.chord z))
  | 0, y, hy, _, hs => by
    have ha : (stopOf Γ r y).leg = (stopOf Γ r (L.chord y)).leg →
        ((stopOf Γ r y).corner || (stopOf Γ r (L.chord y)).corner) = true := fun h => by
      have hd := legOf_inj hΓ hy ((L.chord_vert y).trans hy) h
      rcases hs with hs | hs
      · simp [stopOf, hs]
      · exact absurd hd.symm (hs rfl)
    exact ⟨.cons ⟨y.2.2.1, _, _, ha⟩ (.nil _), rfl⟩
  | n + 1, y, hy, hc, _ => by
    have h0 : (L.chord y).2.1 = true := hc 0 n.succ_pos
    have hn : (L.next y).2.1 = true := (joinPoint_side _).trans h0
    have hvn : Γ.vert (L.next y).1 = Γ.vert r := by
      rw [PlaquetteSystem.next, joinPoint_dart_of_corner h0, L.chord_vert, hy]
    obtain ⟨v, hv⟩ := exists_visit_of_corners n (L.next y) hvn
      (fun i hi => by rw [← Function.iterate_succ_apply]; exact hc (i + 1) (by omega))
      (Or.inl hn)
    have ha : (stopOf Γ r y).leg = (stopOf Γ r (L.chord y)).leg →
        ((stopOf Γ r y).corner || (stopOf Γ r (L.chord y)).corner) = true := fun _ => by
      simp [stopOf, h0]
    have he : stopOf Γ r (L.next y) = stopOf Γ r (L.chord y) := stopOf_joinPoint L r h0
    simp only [← Function.iterate_succ_apply] at v hv
    generalize stopOf Γ r (L.next y) = z at v hv he
    subst he
    exact ⟨.cons ⟨y.2.2.1, _, _, ha⟩ v, by
      simp only [Visit.chords, List.map_cons]
      rw [hv]
      rfl⟩

variable {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p) (hx0 : x.2.1 = false)
  (hxv : Γ.vert x.1 = Γ.vert r)
include hx hx0 hxv

omit hr hin in
/-- A visit is a sequence of chords. -/
theorem exists_visit : ∃ v : Visit (stopOf Γ r x) (stopOf Γ r (L.exitPoint x)),
    v.chords.map (fun c => (c.over, c.src, c.tgt)) = (L.visitPoints x).map
      fun z => (z.2.2.1, stopOf Γ r z, stopOf Γ r (L.chord z)) := by
  obtain ⟨h0, -⟩ := L.visitLength_spec hx0
  have hne := L.dart_ne_exitPoint_dart hx hx hx0 hx0
  obtain ⟨v, hv⟩ := exists_visit_of_corners hΓ L (L.visitLength x - 1) x hxv
    (fun i hi => by
      have h := L.side_iterate_of_lt (x := x) i.succ_pos (by omega)
      rwa [Function.iterate_succ_apply', PlaquetteSystem.next, joinPoint_side] at h)
    (Or.inr fun h1 h2 => hne (by rw [PlaquetteSystem.exitPoint, h1]; exact h2.symm))
  refine ⟨v, ?_⟩
  rw [Nat.sub_add_cancel h0] at hv
  exact hv

variable {v : Visit (stopOf Γ r x) (stopOf Γ r (L.exitPoint x))}
  (hv : v.chords.map (fun c => (c.over, c.src, c.tgt)) = (L.visitPoints x).map
    fun z => (z.2.2.1, stopOf Γ r z, stopOf Γ r (L.chord z)))
include hv

omit hx in
/-- The steps of a visit are those of its chords. -/
theorem map_localOf_visit : v.walk.steps.map (localOf Γ r) = visitSteps Γ b L x := by
  rw [Visit.steps_walk, List.map_flatMap, visitSteps]
  obtain ⟨h0, -⟩ := L.visitLength_spec hx0
  have hvert : ∀ y ∈ L.visitPoints x, Γ.vert y.1 = Γ.vert r :=
    fun y hy => (L.vert_of_mem_visitPoints hy).trans hxv
  generalize L.visitPoints x = l at hv hvert
  generalize v.chords = cs at hv
  induction cs generalizing l with
  | nil =>
    obtain rfl : l = [] := by simpa using hv.symm
    rfl
  | cons c cs ih =>
    rcases l with _ | ⟨y, l⟩
    · simp at hv
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hv
    obtain ⟨⟨ho, hs, ht⟩, hv⟩ := hv
    rw [List.flatMap_cons, List.flatMap_cons,
      map_localOf_steps hΓ hr hin L (hvert y List.mem_cons_self) c ho hs ht,
      ih l (fun z hz => hvert z (List.mem_cons_of_mem _ hz)) hv]

omit hx in
/-- In trees the matrix of a visit at a splitting vertex is the transpose of the matrix of the
walk along its chords. -/
theorem visitMatrix_treePair {u a c : M} (t : Tree T s (stopOf Γ r x).pos u a c)
    (t' : Tree T s (stopOf Γ r (L.exitPoint x)).pos u a c) :
    T.visitMatrix B Γ b L s x (treePair t') (treePair t) =
      v.walk.coeff B s u a c t t' := by
  rw [visitMatrix, ← map_localOf_visit hΓ hr hin L hx0 hxv hv,
    prod_localStep_treePair hΓ hr hin B]

omit hv in
/-- A non-zero entry of the matrix of a visit is between trees with the same outer labels. -/
theorem exists_treePair_of_visitMatrix_ne_zero
    {X X' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)}
    (h : T.visitMatrix B Γ b L s x X' X ≠ 0) :
    ∃ (u a c : M) (t : Tree T s (stopOf Γ r x).pos u a c)
      (t' : Tree T s (stopOf Γ r (L.exitPoint x)).pos u a c),
      treePair t = X ∧ treePair t' = X' := by
  obtain ⟨g1, g2, g3⟩ := fits_of_prod_ne_zero hΓ (visitSteps_isWalk L hΓ hx hx0) h
  have hz : Γ.vert (L.exitPoint x).1 = Γ.vert r := (L.vert_exitPoint hx0).trans hxv
  have f := g2 (L.dart_ne_exitPoint_dart hx hx hx0 hx0)
  have f' := g1.1 f
  have e : ∀ {y : Γ.SidePoint L.mid L.corner}, Γ.vert y.1 = Γ.vert r → y.2.1 = false →
      seenPos Γ r (stopOf Γ r y).pos = (y.1, decide (b.1 (Γ.edge y.1) = y.1)) := by
    intro y hy hy0
    rw [seenPos_stopOf hΓ hr hin L hy, endSide, hy0, Bool.false_or]
  rw [← e hxv hx0] at f g3
  rw [← e hz (L.exitPoint_side hx0)] at f' g3
  have hl : ∀ l, Γ.vert (dartOf Γ r l) =
      Γ.vert (seenPos Γ r (stopOf Γ r x).pos).1 := fun l => by
    rw [e hxv hx0]
    cases l <;> simp [dartOf, Γ.vert_rot_apply, hxv]
  obtain ⟨t, ht⟩ := exists_treePair_eq hΓ hr hin f rfl rfl rfl
  obtain ⟨t', ht'⟩ := exists_treePair_eq hΓ hr hin f' (g3 _ (hl .root)) (g3 _ (hl .fst))
    (g3 _ (hl .snd))
  exact ⟨_, _, _, t, t', ht, ht'⟩

/-- The matrix of a visit at a splitting vertex is the matrix of its walk on all states and
junctions. -/
theorem visitMatrix_eq_matrix : T.visitMatrix B Γ b L s x = v.walk.matrix B s := by
  ext X' X
  rw [Walk.matrix, Matrix.of_apply]
  by_cases h : ∃ (u a c : M) (t : Tree T s (stopOf Γ r x).pos u a c)
      (t' : Tree T s (stopOf Γ r (L.exitPoint x)).pos u a c), treePair t = X ∧ treePair t' = X'
  · obtain ⟨u, a, c, t, t', rfl, rfl⟩ := h
    have hl : ∀ (u' a' c' : M) (t₁ : Tree T s (stopOf Γ r x).pos u' a' c'),
        treePair t₁ = treePair t → u' = u ∧ a' = a ∧ c' = c := fun u' a' c' t₁ e => by
      obtain ⟨-, f₁⟩ := fits_treePair hΓ hr hin t₁
      obtain ⟨-, f⟩ := fits_treePair hΓ hr hin t
      rw [e] at f₁
      exact ⟨(f₁ .root).symm.trans (f .root), (f₁ .fst).symm.trans (f .fst),
        (f₁ .snd).symm.trans (f .snd)⟩
    rw [Fintype.sum_eq_single u, Fintype.sum_eq_single a, Fintype.sum_eq_single c,
      Fintype.sum_eq_single t, Fintype.sum_eq_single t']
    · exact (visitMatrix_treePair hΓ hr hin B L hx0 hxv hv t t').trans (if_pos ⟨rfl, rfl⟩).symm
    · exact fun z hz => if_neg fun e => hz (treePair_injective e.1)
    · exact fun z hz => Finset.sum_eq_zero fun _ _ => if_neg fun e => hz (treePair_injective e.2)
    all_goals
      intro z hz
      repeat refine Finset.sum_eq_zero fun _ _ => ?_
      refine if_neg fun e => hz ?_
      obtain ⟨h1, h2, h3⟩ := hl _ _ _ _ e.2
      assumption
  · have h0 : T.visitMatrix B Γ b L s x X' X = 0 := by
      by_contra hne
      exact h (exists_treePair_of_visitMatrix_ne_zero hΓ hr hin B L hx hx0 hxv hne)
    rw [h0]
    refine (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun t _ =>
        Finset.sum_eq_zero fun t' _ => if_neg fun e => h ⟨u, a, c, t, t', e.2, e.1⟩).symm

/-! ### Ranks in one sheet -/

omit hr hin hx hx0 hxv hv in
/-- Points of one sheet at the vertex with the same stop are equal. -/
theorem eq_of_stopOf_eq {y z : Γ.SidePoint L.mid L.corner} (hy : Γ.vert y.1 = Γ.vert r)
    (hz : Γ.vert z.1 = Γ.vert r) (ho : y.2.2.1 = z.2.2.1)
    (h : stopOf Γ r y = stopOf Γ r z) : y = z := by
  obtain ⟨d, k, o, i⟩ := y
  obtain ⟨d', k', o', i'⟩ := z
  simp only [stopOf, Stop.mk.injEq] at h
  obtain ⟨hd, rfl, hi⟩ := h
  obtain rfl := legOf_inj hΓ hy hz hd
  obtain rfl := ho
  obtain rfl := Fin.ext hi
  rfl

omit hr hin hx hx0 hxv hv in
/-- The cyclic order from a point is the order of the ranks, the cut moved. -/
theorem arcPosition_lt_iff {y z w : Γ.SidePoint L.mid L.corner} (hy : Γ.vert y.1 = Γ.vert r)
    (hz : Γ.vert z.1 = Γ.vert r) (hw : Γ.vert w.1 = Γ.vert r) :
    arcPosition y z < arcPosition y w ↔
      ((stopOf Γ r y).rank ≤ (stopOf Γ r z).rank ∧
        (stopOf Γ r z).rank < (stopOf Γ r w).rank) ∨
      ((stopOf Γ r z).rank < (stopOf Γ r w).rank ∧
        (stopOf Γ r w).rank < (stopOf Γ r y).rank) ∨
      ((stopOf Γ r w).rank < (stopOf Γ r y).rank ∧
        (stopOf Γ r y).rank ≤ (stopOf Γ r z).rank) := by
  have key : ∀ A C : Stop, 2 * A.legsPassed C + C.corner.toNat + A.side =
      (if A.rank ≤ C.rank then C.side else C.side + 6) + A.corner.toNat := by
    rintro ⟨(_ | _ | _), (_ | _), i⟩ ⟨(_ | _ | _), (_ | _), j⟩ <;>
      simp [Stop.legsPassed, Stop.rank, Stop.side, Leg.next, Prod.Lex.toLex_le_toLex,
        Prod.Lex.toLex_lt_toLex] <;> split_ifs <;> omega
  have h1 := key (stopOf Γ r y) (stopOf Γ r z)
  have h2 := key (stopOf Γ r y) (stopOf Γ r w)
  rw [legsPassed_stopOf hΓ L hy hz] at h1
  rw [legsPassed_stopOf hΓ L hy hw] at h2
  unfold arcPosition
  have hs : ∀ S : Stop, S.side ≤ 5 := fun ⟨l, k, _⟩ => by
    cases l <;> cases k <;> simp [Stop.side]
  have := hs (stopOf Γ r y)
  have := hs (stopOf Γ r z)
  have := hs (stopOf Γ r w)
  have ec : ∀ v : Γ.SidePoint L.mid L.corner,
      (stopOf Γ r v).corner = v.2.1 ∧ (stopOf Γ r v).index = v.2.2.2 := fun _ => ⟨rfl, rfl⟩
  simp only [Stop.rank, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex, (ec _).1, (ec _).2]
    at h1 h2 ⊢
  generalize (stopOf Γ r y).side = a at *
  generalize (stopOf Γ r z).side = c at *
  generalize (stopOf Γ r w).side = e at *
  generalize legsPassed y z = m at *
  generalize legsPassed y w = m' at *
  generalize (y.2.2.2 : ℕ) = i at *
  generalize (z.2.2.2 : ℕ) = i' at *
  generalize (w.2.2.2 : ℕ) = i'' at *
  generalize y.2.1 = k at *
  generalize z.2.1 = k' at *
  generalize w.2.1 = k'' at *
  cases k <;> cases k' <;> cases k'' <;>
    simp only [Bool.toNat, cond_true, cond_false, Bool.lt_iff, reduceCtorEq, and_self, and_true,
      true_and, false_and, and_false, or_false, false_or] at h1 h2 ⊢ <;>
    split_ifs at h1 h2 <;> omega

omit hr hin hx hx0 hxv hv in
/-- Two chords of one sheet do not interleave: if one end of the second lies between the ends of
the first, so does the other. -/
theorem stopOf_rank_noncrossing {y z : Γ.SidePoint L.mid L.corner}
    (hy : Γ.vert y.1 = Γ.vert r) (hz : Γ.vert z.1 = Γ.vert r) (ho : z.2.2.1 = y.2.2.1)
    (h1 : z ≠ y) (h2 : z ≠ L.chord y) :
    ((stopOf Γ r y).rank < (stopOf Γ r z).rank ↔
        (stopOf Γ r z).rank < (stopOf Γ r (L.chord y)).rank) ↔
      ((stopOf Γ r y).rank < (stopOf Γ r (L.chord z)).rank ↔
        (stopOf Γ r (L.chord z)).rank < (stopOf Γ r (L.chord y)).rank) := by
  have hy' : Γ.vert (L.chord y).1 = Γ.vert r := (L.chord_vert y).trans hy
  have hz' : Γ.vert (L.chord z).1 = Γ.vert r := (L.chord_vert z).trans hz
  have ne : ∀ {v w : Γ.SidePoint L.mid L.corner}, Γ.vert v.1 = Γ.vert r →
      Γ.vert w.1 = Γ.vert r → v.2.2.1 = w.2.2.1 → v ≠ w →
      (stopOf Γ r v).rank ≠ (stopOf Γ r w).rank :=
    fun hv hw ho hne e => hne (eq_of_stopOf_eq hΓ L hv hw ho (Stop.rank_injective e))
  have h1' : L.chord z ≠ y := fun e => h2 (by rw [← e, L.chord_chord])
  have h2' : L.chord z ≠ L.chord y := fun e => h1 (L.chord.injective e)
  have hoy : (L.chord y).2.2.1 = y.2.2.1 := L.chord_sheet y
  have hoz : (L.chord z).2.2.1 = y.2.2.1 := (L.chord_sheet z).trans ho
  have e1 := ne hz hy ho h1
  have e2 := ne hz hy' (ho.trans hoy.symm) h2
  have e3 := ne hz' hy hoz h1'
  have e4 := ne hz' hy' (hoz.trans hoy.symm) h2'
  have e5 := ne hy hy' hoy.symm (L.chord_ne y).symm
  have n1 := L.noncrossing y z (hz.trans hy.symm) ho h1
  have n2 := L.noncrossing y (L.chord z) (hz'.trans hy.symm) hoz h1'
  rw [L.chord_chord] at n2
  rw [arcPosition_lt_iff hΓ L hy hz hy', arcPosition_lt_iff hΓ L hy hz' hy'] at n1
  rw [arcPosition_lt_iff hΓ L hy hz hy', arcPosition_lt_iff hΓ L hy hz' hy'] at n2
  generalize (stopOf Γ r y).rank = Y at *
  generalize (stopOf Γ r z).rank = Z at *
  generalize (stopOf Γ r (L.chord y)).rank = Y' at *
  generalize (stopOf Γ r (L.chord z)).rank = Z' at *
  have t1 : Y < Z → Z < Y' → Y < Y' := lt_trans
  have t2 : Y < Z' → Z' < Y' → Y < Y' := lt_trans
  have t3 : ¬ Y < Z → ¬ Z < Y' → ¬ Y < Y' := fun a c h =>
    a (h.trans_le (not_lt.1 c))
  have t4 : ¬ Y < Z' → ¬ Z' < Y' → ¬ Y < Y' := fun a c h =>
    a (h.trans_le (not_lt.1 c))
  have l1 : Y ≤ Z ↔ Y < Z := ⟨fun h => h.lt_of_ne e1.symm, le_of_lt⟩
  have l3 : Y ≤ Z' ↔ Y < Z' := ⟨fun h => h.lt_of_ne e3.symm, le_of_lt⟩
  have l5 : Y' < Y ↔ ¬ Y < Y' := ⟨fun h => h.asymm, fun h => (not_lt.1 h).lt_of_ne e5.symm⟩
  simp only [l1, l3, l5] at n1 n2
  revert n1 n2 t1 t2 t3 t4
  generalize (Y < Z) = p₁
  generalize (Z < Y') = p₂
  generalize (Y < Z') = p₃
  generalize (Z' < Y') = p₄
  generalize (Y < Y') = p₅
  clear * -
  intros
  by_cases p₁ <;> by_cases p₂ <;> by_cases p₃ <;> by_cases p₄ <;> by_cases p₅ <;> simp_all

end FusionTheory
