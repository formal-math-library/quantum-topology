/-
Tracked Reidemeister moves and the Lee homology of planar diagram codes: isomorphisms that
intertwine the changes of labels.
-/
import Canon.Lemmas.Lee.MoveEquivariant
import Canon.Lemmas.Lee.OrientedTriangle
import Canon.Lemmas.Lee.Pattern
import Canon.Lemmas.LinkPoly.TriangleComponents

/-!
# Lee homology under tracked Reidemeister moves

The identifications of filtered Lee homology under Reidemeister moves that are compatible with
the changes of the labels of the circles (`Canon.Lemmas.Lee.MoveEquivariant`), as isomorphisms
of Lee homologies that intertwine the operators `KhovanovB.leeFlipH` along a map of arcs.  Each of
them carries a canonical class to a combination of canonical classes, and the colours of the
arcs off the move are kept along every nonzero coordinate
(`KhovanovB.colour_eq_of_intertwines`); so a canonical class whose image has a nonzero coordinate
on the oriented state is itself on the oriented state.

* `KhovanovB.exists_linearEquiv_of_filteredEquivOver`,
  `KhovanovB.exists_intertwines_of_filteredEquivOver`: from the filtered complexes to the
  homologies.
* `KhovanovB.exists_intertwines_of_isoTracking`: tracked relabellings.
* `KhovanovB.exists_intertwines_of_erasedArc`: a labelled code with crossings erased.
* `KhovanovB.exists_bigon_representatives`: the strands that close up when a face with two sides
  is removed are components.
* `KhovanovB.exists_intertwines_of_isTrackedMove_curl`,
  `KhovanovB.exists_intertwines_of_isTrackedMove_bigon`,
  `KhovanovB.exists_intertwines_of_isTrackedMove_triangle`: the three tracked Reidemeister moves.
* `KhovanovB.exists_intertwines_of_isTrackedMove`: a tracked Reidemeister move of any form.
-/

namespace KhovanovB

open FilteredComplex Diagram Diagram.PD

variable {D D' : PD}

/-- An identification of the filtered Lee homologies of two oriented planar codes that is
compatible with the changes of labels, as an isomorphism of Lee homologies: it is filtered both
ways and intertwines the change of the label of the circle through the arc `α i` with the change
of the label of the circle through the arc `β i`. -/
theorem exists_linearEquiv_of_filteredEquivOver (o : D.Orientation) (o' : D'.Orientation)
    (h : D.IsPlanar) (h' : D'.IsPlanar) {κ : Type*} {α : κ → D.Edge} {β : κ → D'.Edge}
    (hΦ : FilteredEquivOver (leeDifferential D) (qFiltration D o) (fun i => leeFlip (α i))
      (leeDifferential D') (qFiltration D' o') (fun i => leeFlip (β i))) :
    ∃ Φ : LeeHomology D ≃ₗ[ℚ] LeeHomology D',
      (∀ n v, v ∈ leeFiltration D o n ↔ Φ v ∈ leeFiltration D' o' n) ∧
      ∀ i v, Φ (leeFlipH h (α i) v) = leeFlipH h' (β i) (Φ v) := by
  obtain ⟨hT, hT', Φ, h1, h2⟩ := hΦ
  exact ⟨Φ, h1, h2⟩

/-- The same with a map of arcs: an identification of the filtered Lee homologies of two
oriented planar codes that is compatible with the changes of labels along `α` and `β` gives an
isomorphism of Lee homologies, filtered both ways, and a map `φ` of arcs such that the
isomorphism intertwines the change of the label of the circle through `α i` with that of the
circle through `β i`, and the change of the label of the circle through an arc `z` in the range
of `α` with the change of the label of the circle through `φ z`, where `φ z` is `β i` for some
`i` with `α i = z`. -/
theorem exists_intertwines_of_filteredEquivOver (o : D.Orientation) (o' : D'.Orientation)
    (h : D.IsPlanar) (h' : D'.IsPlanar) {κ : Type*} {α : κ → D.Edge} {β : κ → D'.Edge}
    (hΦ : FilteredEquivOver (leeDifferential D) (qFiltration D o) (fun i => leeFlip (α i))
      (leeDifferential D') (qFiltration D' o') (fun i => leeFlip (β i)))
    (junk : D.Edge → D'.Edge) :
    ∃ (Φ : LeeHomology D ≃ₗ[ℚ] LeeHomology D') (φ : D.Edge → D'.Edge),
      (∀ n v, v ∈ leeFiltration D o n ↔ Φ v ∈ leeFiltration D' o' n) ∧
      (∀ i v, Φ (leeFlipH h (α i) v) = leeFlipH h' (β i) (Φ v)) ∧
      (∀ z ∈ Set.range α, ∀ v, Φ (leeFlipH h z v) = leeFlipH h' (φ z) (Φ v)) ∧
      ∀ z ∈ Set.range α, ∃ i, α i = z ∧ φ z = β i := by
  classical
  obtain ⟨Φ, h1, h2⟩ := exists_linearEquiv_of_filteredEquivOver o o' h h' hΦ
  refine ⟨Φ, fun z => if hz : ∃ i, α i = z then β hz.choose else junk z, h1, h2, ?_, ?_⟩
  · rintro z ⟨i, hi⟩ v
    have hz : ∃ i, α i = z := ⟨i, hi⟩
    have key := h2 hz.choose v
    rw [hz.choose_spec] at key
    simpa only [dif_pos hz] using key
  · rintro z ⟨i, hi⟩
    have hz : ∃ i, α i = z := ⟨i, hi⟩
    exact ⟨hz.choose, hz.choose_spec, dif_pos hz⟩

variable {ι : Type*} {X Y : LabelledCode ι}

/-- The arcs of a diagram are the arcs at its darts and its components without crossings. -/
theorem arc_surjective (D : PD) : Function.Surjective (arc D) := by
  rintro (q | l)
  · induction q using Quotient.ind with
    | _ d => exact ⟨Sum.inl d, rfl⟩
  · exact ⟨Sum.inr l, rfl⟩

/-- A dart or a component without crossings whose arc is the arc at the dart `d` is a dart of
the component of `d`. -/
theorem exists_of_arc_eq_edgeOf (D : PD) {i : D.Dart ⊕ Fin D.loops} {d : D.Dart}
    (h : arc D i = D.edgeOf d) : ∃ d', i = Sum.inl d' ∧ D.componentOf d' = D.componentOf d := by
  rcases i with d' | l
  · refine ⟨d', rfl, ?_⟩
    rcases (ReidemeisterII.edgeOf_eq_edgeOf_iff _ _).1 h with rfl | rfl
    · rfl
    · exact (D.componentOf_edge d').symm
  · exact absurd h Sum.inr_ne_inl

/-- **Lee homology of a labelled code with crossings erased.**  Let the labelled planar code `X` be
the labelled planar code `Y` with some crossings erased, the relabelling `f`, `r` carrying the
directions and the labels of the darts, and let the filtered Lee homologies of the two codes be
identified compatibly with the changes of labels at corresponding arcs.  Then some isomorphism of
Lee homologies is filtered both ways and intertwines the change of the label of every arc `z` of `X`
with that of an arc `φ z` of `Y`; and every dart of `X` has an arc `z` on its component for which
`φ z` lies on the component of `Y` with the same label.  Moreover, if the image of the canonical
class of an alternating enhanced state `x` of `X` has a nonzero coordinate at an alternating
enhanced state of `Y` whose state is the oriented state, then the state of `x` is the oriented
state. -/
theorem exists_intertwines_of_erasedArc (hX : X.code.IsPlanar) (hY : Y.code.IsPlanar)
    {f : X.code.Crossing → Y.code.Crossing} {r : X.code.Crossing → ZMod 4}
    (htrack : ∀ x i, Y.track (f x, i + r x) = X.track (x, i))
    (u : Fin X.code.loops → Y.code.Dart)
    (hΦ : FilteredEquivOver (leeDifferential Y.code) (qFiltration Y.code Y.orient)
      (fun i => leeFlip (erasedArc f r u i)) (leeDifferential X.code)
      (qFiltration X.code X.orient) (fun i => leeFlip (arc X.code i))) :
    ∃ (Φ : LeeHomology X.code ≃ₗ[ℚ] LeeHomology Y.code) (φ : X.code.Edge → Y.code.Edge)
      (S : Set X.code.Edge),
      (∀ n v, v ∈ leeFiltration X.code X.orient n ↔ Φ v ∈ leeFiltration Y.code Y.orient n) ∧
      (∀ z ∈ S, ∀ v, Φ (leeFlipH hX z v) = leeFlipH hY (φ z) (Φ v)) ∧
      (∀ d : X.code.Dart, ∃ z ∈ S, X.code.edgeComponent z = X.code.componentOf d ∧
        Y.label (Y.code.edgeComponent (φ z)) = X.label (X.code.componentOf d)) ∧
      (∀ l : Fin X.code.loops, Sum.inr l ∈ S) ∧
      ∀ (x : {x : EnhancedState X.code // x.IsAlternating})
        (y : {y : EnhancedState Y.code // y.IsAlternating}),
        leeCoordEquiv hY (Φ (leeCanonical hX x)) y ≠ 0 →
        y.1.state = Y.code.orientedState Y.orient → x.1.state = X.code.orientedState X.orient := by
  obtain ⟨Φ, φ, h1, h0, h2, h3⟩ := exists_intertwines_of_filteredEquivOver X.orient Y.orient hX
    hY hΦ.symm (fun z => erasedArc f r u (Function.surjInv (arc_surjective X.code) z))
  refine ⟨Φ, φ, Set.univ, h1, fun z _ => h2 z (arc_surjective X.code z), fun d => ?_,
    fun l => Set.mem_univ _, fun x y hxy hyo => ?_⟩
  · refine ⟨X.code.edgeOf d, Set.mem_univ _, rfl, ?_⟩
    obtain ⟨i, hi, hφ⟩ := h3 (X.code.edgeOf d) (arc_surjective X.code _)
    obtain ⟨d', rfl, hd'⟩ := exists_of_arc_eq_edgeOf X.code hi
    rw [hφ, ← hd']
    exact congrArg Prod.snd (htrack d'.1 d'.2)
  · -- the colours and the directions at every crossing of `X` are those at its image in `Y`
    have hcol : ∀ d : X.code.Dart, y.1.colour (Y.code.edgeOf (relabelDart f r d)) =
        x.1.colour (X.code.edgeOf d) := fun d =>
      colour_eq_of_intertwines hX hY Φ.toLinearMap (h0 (Sum.inl d)) hxy
    have hout : ∀ d : X.code.Dart, Y.orient.out (relabelDart f r d) = X.orient.out d := fun d =>
      congrArg Prod.fst (htrack d.1 d.2)
    have hrot : ∀ d : X.code.Dart, Y.code.rot (relabelDart f r d) =
        relabelDart f r (X.code.rot d) := fun d => Prod.ext rfl (add_right_comm _ _ _)
    refine x.2.state_eq_orientedState_of_colour y.2 hyo fun k =>
      ⟨(k, 0), relabelDart f r (k, 0), false, rfl, ?_, ?_, hout _, ?_⟩
    · rw [hcol, Bool.false_bne]
    · rw [hrot, hcol, Bool.false_bne]
    · rw [hrot, hout]

/-- **Lee homology under a tracked relabelling.**  If the labelled planar codes `X` and `Y` differ
by a relabelling that carries directions and labels, then some isomorphism of the Lee homologies is
filtered both ways and intertwines the change of the label of every arc `z` of `X` with that of an
arc `φ z` of `Y`; and for every dart of `X` the image of its arc lies on the component of `Y` with
the same label.  Moreover, if the image of the canonical class of an alternating enhanced state `x`
of `X` has a nonzero coordinate at an alternating enhanced state of `Y` whose state is the oriented
state, then the state of `x` is the oriented state. -/
theorem exists_intertwines_of_isoTracking (hX : X.code.IsPlanar) (hY : Y.code.IsPlanar)
    (h : IsoTracking X Y) :
    ∃ (Φ : LeeHomology X.code ≃ₗ[ℚ] LeeHomology Y.code) (φ : X.code.Edge → Y.code.Edge)
      (S : Set X.code.Edge),
      (∀ n v, v ∈ leeFiltration X.code X.orient n ↔ Φ v ∈ leeFiltration Y.code Y.orient n) ∧
      (∀ z ∈ S, ∀ v, Φ (leeFlipH hX z v) = leeFlipH hY (φ z) (Φ v)) ∧
      (∀ d : X.code.Dart, ∃ z ∈ S, X.code.edgeComponent z = X.code.componentOf d ∧
        Y.label (Y.code.edgeComponent (φ z)) = X.label (X.code.componentOf d)) ∧
      (∀ l : Fin X.code.loops, Sum.inr l ∈ S) ∧
      ∀ (x : {x : EnhancedState X.code // x.IsAlternating})
        (y : {y : EnhancedState Y.code // y.IsAlternating}),
        leeCoordEquiv hY (Φ (leeCanonical hX x)) y ≠ 0 →
        y.1.state = Y.code.orientedState Y.orient → x.1.state = X.code.orientedState X.orient := by
  obtain ⟨hl, e, r, hedge, hover, htrack⟩ := h
  have hiso : X.code.IsIsoVia Y.code e r := ⟨hl, hedge, hover⟩
  have hΦ := (filteredEquivOver_of_isIsoVia (X := ⟨X.code, X.orient⟩) (Y := ⟨Y.code, Y.orient⟩)
    hX hY hiso fun c i => congrArg Prod.fst (htrack c i)).symm
  obtain ⟨Φ, h1, h2⟩ := exists_linearEquiv_of_filteredEquivOver X.orient Y.orient hX hY hΦ
  refine ⟨Φ, hiso.edgeMap, Set.univ, h1, fun z _ => h2 z, fun d => ?_, fun l => Set.mem_univ _,
    fun x y hxy hyo => ?_⟩
  · refine ⟨X.code.edgeOf d, Set.mem_univ _, rfl, ?_⟩
    rw [hiso.edgeMap_edgeOf]
    exact congrArg Prod.snd (htrack d.1 d.2)
  · have hcol : ∀ d : X.code.Dart, y.1.colour (Y.code.edgeOf (hiso.dartEquiv d)) =
        x.1.colour (X.code.edgeOf d) := fun d => by
      have key := colour_eq_of_intertwines hX hY Φ.toLinearMap (h2 (X.code.edgeOf d)) hxy
      rwa [hiso.edgeMap_edgeOf] at key
    have hout : ∀ d : X.code.Dart, Y.orient.out (hiso.dartEquiv d) = X.orient.out d := fun d =>
      congrArg Prod.fst (htrack d.1 d.2)
    refine x.2.state_eq_orientedState_of_colour y.2 hyo fun k =>
      ⟨(k, 0), hiso.dartEquiv (k, 0), false, rfl, ?_, ?_, hout _, ?_⟩
    · rw [hcol, Bool.false_bne]
    · rw [hiso.rot_dartEquiv, hcol, Bool.false_bne]
    · rw [hiso.rot_dartEquiv, hout]

/-- **The strands that close up when a face with two sides is removed.**  Let `D` be the
diagram `D'` with the two crossings of a face with two sides at the darts `a`, `b` erased.  Then
the new components without crossings of `D` can be matched with components of `D'` that meet no
other crossing: there are darts `u l` of `D'`, none of them one of the four ends of the two
sides of the face, such that every dart of the component through `u l` lies at one of the two
crossings, different `l` giving different components. -/
theorem exists_bigon_representatives {D D' : PD} {a b : D'.Dart} (hne : a.1 ≠ b.1)
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    (h : D'.ErasesVia [a.1, b.1] D f r) :
    ∃ u : Fin D.loops → D'.Dart,
      (∀ l : Fin D.loops, D'.loops ≤ l.val →
        u l ≠ a ∧ u l ≠ D'.rot a ∧ u l ≠ b ∧ u l ≠ D'.rot b) ∧
      (∀ l : Fin D.loops, D'.loops ≤ l.val → ∀ w : D'.Dart,
        D'.componentOf w = D'.componentOf (u l) → w.1 = a.1 ∨ w.1 = b.1) ∧
      ∀ l l' : Fin D.loops, D'.loops ≤ l.val → D'.loops ≤ l'.val →
        D'.componentOf (u l) = D'.componentOf (u l') → l = l' := by
  classical
  have hcs : ([a.1, b.1] : List D'.Crossing).Nodup := by simp [hne]
  obtain ⟨rep, hcl, hinj⟩ := h.exists_component_representatives hcs
  have hloops : D.loops = D'.loops + D'.closedStrands [a.1, b.1] := h.1
  -- move the representatives off the sides of the face
  have hoff : ∀ x : D'.Dart, ∃ y : D'.Dart, D'.componentOf y = D'.componentOf x ∧
      y ≠ a ∧ y ≠ D'.rot a ∧ y ≠ b ∧ y ≠ D'.rot b := by
    have h4 : ∀ j : ZMod 4, j + 2 ≠ j ∧ j + 2 ≠ j + 1 ∧ j + 1 + 2 ≠ j ∧ j + 1 + 2 ≠ j + 1 := by
      decide
    have hfst : ∀ {p q : D'.Dart}, p = q → p.1 = q.1 := fun e => congrArg Prod.fst e
    have hsnd : ∀ {p q : D'.Dart}, p = q → p.2 = q.2 := fun e => congrArg Prod.snd e
    intro x
    by_cases hx : x = a ∨ x = D'.rot a ∨ x = b ∨ x = D'.rot b
    · refine ⟨D'.opp x, D'.componentOf_opp x, ?_⟩
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨fun e => (h4 x.2).1 (hsnd e), fun e => (h4 x.2).2.1 (hsnd e),
          fun e => absurd (hfst e) hne, fun e => absurd (hfst e) hne⟩
      · exact ⟨fun e => (h4 a.2).2.2.1 (hsnd e), fun e => (h4 a.2).2.2.2 (hsnd e),
          fun e => absurd (hfst e) hne, fun e => absurd (hfst e) hne⟩
      · exact ⟨fun e => absurd (hfst e).symm hne, fun e => absurd (hfst e).symm hne,
          fun e => (h4 x.2).1 (hsnd e), fun e => (h4 x.2).2.1 (hsnd e)⟩
      · exact ⟨fun e => absurd (hfst e).symm hne, fun e => absurd (hfst e).symm hne,
          fun e => (h4 b.2).2.2.1 (hsnd e), fun e => (h4 b.2).2.2.2 (hsnd e)⟩
    · exact ⟨x, rfl, fun e => hx (Or.inl e), fun e => hx (Or.inr (Or.inl e)),
        fun e => hx (Or.inr (Or.inr (Or.inl e))), fun e => hx (Or.inr (Or.inr (Or.inr e)))⟩
  choose v hv hv' using fun i => hoff (rep i)
  have hidx : ∀ l : Fin D.loops, D'.loops ≤ l.val →
      l.val - D'.loops < D'.closedStrands [a.1, b.1] := fun l hl => by
    have := l.isLt
    omega
  refine ⟨fun l => if hl : D'.loops ≤ l.val then v ⟨l.val - D'.loops, hidx l hl⟩ else a,
    fun l hl => ?_, fun l hl w hw => ?_, fun l l' hl hl' hll => ?_⟩
  · simp only [dif_pos hl]
    exact hv' _
  · simp only [dif_pos hl, hv] at hw
    rw [eq_comm, componentOf_eq_iff_linked] at hw
    have := hcl _ w hw
    simpa using this
  · simp only [dif_pos hl, dif_pos hl', hv] at hll
    rw [componentOf_eq_iff_linked] at hll
    have := congrArg Fin.val (hinj _ _ hll)
    apply Fin.ext
    simp only at this
    omega

/-- **Lee homology under a tracked first Reidemeister move.**  If the labelled planar code `Y` is
the labelled planar code `X` with a curl added, the relabelling carrying directions and labels, then
some isomorphism of the Lee homologies is filtered both ways and intertwines the change of the label
of every arc `z` of `X` with that of an arc `φ z` of `Y`; and every dart of `X` has an arc `z` on
its component for which `φ z` lies on the component of `Y` with the same label.  Moreover, if the
image of the canonical class of an alternating enhanced state `x` of `X` has a nonzero coordinate at
an alternating enhanced state of `Y` whose state is the oriented state, then the state of `x` is the
oriented state. -/
theorem exists_intertwines_of_isTrackedMove_curl (hX : X.code.IsPlanar) (hY : Y.code.IsPlanar)
    {p : Bool × Bool} (h : IsTrackedMove (.inl p) X Y) :
    ∃ (Φ : LeeHomology X.code ≃ₗ[ℚ] LeeHomology Y.code) (φ : X.code.Edge → Y.code.Edge)
      (S : Set X.code.Edge),
      (∀ n v, v ∈ leeFiltration X.code X.orient n ↔ Φ v ∈ leeFiltration Y.code Y.orient n) ∧
      (∀ z ∈ S, ∀ v, Φ (leeFlipH hX z v) = leeFlipH hY (φ z) (Φ v)) ∧
      (∀ d : X.code.Dart, ∃ z ∈ S, X.code.edgeComponent z = X.code.componentOf d ∧
        Y.label (Y.code.edgeComponent (φ z)) = X.label (X.code.componentOf d)) ∧
      (∀ l : Fin X.code.loops, Sum.inr l ∈ S) ∧
      ∀ (x : {x : EnhancedState X.code // x.IsAlternating})
        (y : {y : EnhancedState Y.code // y.IsAlternating}),
        leeCoordEquiv hY (Φ (leeCanonical hX x)) y ≠ 0 →
        y.1.state = Y.code.orientedState Y.orient → x.1.state = X.code.orientedState X.orient := by
  obtain ⟨d, hd, -, -, f, r, hE, htrack⟩ := h
  exact exists_intertwines_of_erasedArc hX hY htrack (fun _ => Y.code.opp d)
    (filteredEquivOver_of_curl (X := ⟨X.code, X.orient⟩) (Y := ⟨Y.code, Y.orient⟩) hX hY hd hE
      fun x i => congrArg Prod.fst (htrack x i))

/-- **Lee homology under a tracked second Reidemeister move.**  If the labelled planar code `Y` is
the labelled planar code `X` with one strand pushed over another, the relabelling carrying
directions and labels, then some isomorphism of the Lee homologies is filtered both ways and
intertwines the change of the label of every arc `z` of `X` with that of an arc `φ z` of `Y`; and
every dart of `X` has an arc `z` on its component for which `φ z` lies on the component of `Y` with
the same label.  Moreover, if the image of the canonical class of an alternating enhanced state `x`
of `X` has a nonzero coordinate at an alternating enhanced state of `Y` whose state is the oriented
state, then the state of `x` is the oriented state. -/
theorem exists_intertwines_of_isTrackedMove_bigon (hX : X.code.IsPlanar) (hY : Y.code.IsPlanar)
    {p : Bool × Bool} (h : IsTrackedMove (.inr (.inl p)) X Y) :
    ∃ (Φ : LeeHomology X.code ≃ₗ[ℚ] LeeHomology Y.code) (φ : X.code.Edge → Y.code.Edge)
      (S : Set X.code.Edge),
      (∀ n v, v ∈ leeFiltration X.code X.orient n ↔ Φ v ∈ leeFiltration Y.code Y.orient n) ∧
      (∀ z ∈ S, ∀ v, Φ (leeFlipH hX z v) = leeFlipH hY (φ z) (Φ v)) ∧
      (∀ d : X.code.Dart, ∃ z ∈ S, X.code.edgeComponent z = X.code.componentOf d ∧
        Y.label (Y.code.edgeComponent (φ z)) = X.label (X.code.componentOf d)) ∧
      (∀ l : Fin X.code.loops, Sum.inr l ∈ S) ∧
      ∀ (x : {x : EnhancedState X.code // x.IsAlternating})
        (y : {y : EnhancedState Y.code // y.IsAlternating}),
        leeCoordEquiv hY (Φ (leeCanonical hX x)) y ≠ 0 →
        y.1.state = Y.code.orientedState Y.orient → x.1.state = X.code.orientedState X.orient := by
  obtain ⟨a, b, hne, hab, hba, hoa, hob, -, -, f, r, hE, htrack⟩ := h
  obtain ⟨u, hu, hcl, hinj⟩ := exists_bigon_representatives hne hE
  exact exists_intertwines_of_erasedArc hX hY htrack u
    (filteredEquivOver_of_bigon (X := ⟨X.code, X.orient⟩) (Y := ⟨Y.code, Y.orient⟩) hX hY hne
      hab hba (by rw [hoa, hob]; decide) hE (fun x i => congrArg Prod.fst (htrack x i)) u hu hcl
      hinj)

/-- The dart across the crossing from a dart on a side of a triangle is not on a side of the
triangle. -/
theorem _root_.KhovanovR3.not_isInner_opp {D : PD} {a b c : D.Dart}
    (h : KhovanovR3.IsTriangle D a b c) {d : D.Dart} (hd : KhovanovR3.IsInner a b c d) :
    ¬ KhovanovR3.IsInner a b c (D.opp d) := by
  obtain ⟨u, hu, rfl⟩ := hd
  have hopp : D.opp (KhovanovR3.chart a b c u) = KhovanovR3.chart a b c (u.1, u.2 + 2) :=
    Prod.ext rfl (add_assoc _ _ _)
  rw [hopp, KhovanovR3.isInner_chart_iff h]
  obtain ⟨x, i⟩ := u
  have key : ∀ j : ZMod 4, (decide (j = 0) || decide (j = 1)) = true →
      ¬ (decide (j + 2 = 0) || decide (j + 2 = 1)) = true := by decide
  exact key i hu

/-- Lee homology under a relabelling of a labelled planar code with its arcs carried along by
the exchange of passages at a triangle whose three sides do not alternate: the conclusion of
`KhovanovB.exists_intertwines_of_isTrackedMove_triangle`. -/
theorem exists_intertwines_of_conjEdge_trianglePerm (hX : X.code.IsPlanar)
    (hY : Y.code.IsPlanar) {a b c : X.code.Dart} (hT : KhovanovR3.IsTriangle X.code a b c)
    (hov : ¬ (X.code.isOver a = X.code.isOver b ∧ X.code.isOver b = X.code.isOver c))
    (hpos : (Finset.univ.filter fun c => Y.code.sign Y.orient c = 1).card =
      (Finset.univ.filter fun c => X.code.sign X.orient c = 1).card)
    (hneg : (Finset.univ.filter fun c => Y.code.sign Y.orient c = -1).card =
      (Finset.univ.filter fun c => X.code.sign X.orient c = -1).card)
    {ρ : Equiv.Perm X.code.Dart} (hρ : ρ = X.code.trianglePerm a b c)
    (hiso : IsoCarryingTo (X.code.conjEdge ρ) Y.code X.track Y.track) :
    ∃ (Φ : LeeHomology X.code ≃ₗ[ℚ] LeeHomology Y.code) (φ : X.code.Edge → Y.code.Edge)
      (S : Set X.code.Edge),
      (∀ n v, v ∈ leeFiltration X.code X.orient n ↔ Φ v ∈ leeFiltration Y.code Y.orient n) ∧
      (∀ z ∈ S, ∀ v, Φ (leeFlipH hX z v) = leeFlipH hY (φ z) (Φ v)) ∧
      (∀ d : X.code.Dart, ∃ z ∈ S, X.code.edgeComponent z = X.code.componentOf d ∧
        Y.label (Y.code.edgeComponent (φ z)) = X.label (X.code.componentOf d)) ∧
      (∀ l : Fin X.code.loops, Sum.inr l ∈ S) ∧
      ∀ (x : {x : EnhancedState X.code // x.IsAlternating})
        (y : {y : EnhancedState Y.code // y.IsAlternating}),
        leeCoordEquiv hY (Φ (leeCanonical hX x)) y ≠ 0 →
        y.1.state = Y.code.orientedState Y.orient → x.1.state = X.code.orientedState X.orient := by
  obtain ⟨hl, e, r, hedge, hover, htrack⟩ := hiso
  have hiso : (X.code.conjEdge ρ).IsIsoVia Y.code e r := ⟨hl, hedge, hover⟩
  have hF := KhovanovR3.isFlipVia_of_conjEdge hT hρ hiso
  have hΦ : FilteredEquivOver (leeDifferential X.code) (qFiltration X.code X.orient)
      (fun y : KhovanovR3.Outer X.code a b c => leeFlip (KhovanovR3.outerEdge X.code a b c y))
      (leeDifferential Y.code) (qFiltration Y.code Y.orient)
      (fun y => leeFlip (KhovanovR3.flipOuterEdge (D := X.code) (a := a) (b := b) (c := c)
        hiso.dartEquiv hl y)) :=
    filteredEquivOver_of_isFlipVia (X := ⟨X.code, X.orient⟩) (Y := ⟨Y.code, Y.orient⟩)
      hX hY hT hF hl hov hpos hneg
  obtain ⟨Φ, φ, h1, h0, h2, h3⟩ := exists_intertwines_of_filteredEquivOver X.orient Y.orient hX
    hY hΦ (Sum.elim (fun q => Y.code.edgeOf (hiso.dartEquiv (Quotient.out q)))
      fun l => Sum.inr (Fin.cast hl l))
  refine ⟨Φ, φ, Set.range (KhovanovR3.outerEdge X.code a b c), h1, h2, fun d => ?_,
    fun l => ⟨Sum.inr l, rfl⟩, fun x y hxy hyo =>
      state_eq_orientedState_of_triangle hT hρ hiso
        (fun k i => congrArg Prod.fst (htrack k i)) x.2 y.2 hyo fun d hd => by
          have key := colour_eq_of_intertwines hX hY Φ.toLinearMap (h0 (Sum.inl ⟨d, hd⟩)) hxy
          have hρd : ρ d = X.code.trianglePerm a b c d := by rw [hρ]
          rw [hρd]
          exact key⟩
  obtain ⟨d', hd', hcomp⟩ : ∃ d', ¬ KhovanovR3.IsInner a b c d' ∧
      X.code.componentOf d' = X.code.componentOf d := by
    by_cases hd : KhovanovR3.IsInner a b c d
    · exact ⟨X.code.opp d, KhovanovR3.not_isInner_opp hT hd, X.code.componentOf_opp d⟩
    · exact ⟨d, hd, rfl⟩
  have hz : X.code.edgeOf d' ∈ Set.range (KhovanovR3.outerEdge X.code a b c) :=
    ⟨Sum.inl ⟨d', hd'⟩, rfl⟩
  refine ⟨X.code.edgeOf d', hz, hcomp, ?_⟩
  obtain ⟨i, hi, hφ⟩ := h3 _ hz
  rw [hφ, ← hcomp]
  rcases i with ⟨d'', hd''⟩ | l
  · have hc : X.code.componentOf d'' = X.code.componentOf d' := by
      rcases (ReidemeisterII.edgeOf_eq_edgeOf_iff _ _).1 hi with rfl | rfl
      · rfl
      · exact (X.code.componentOf_edge d'').symm
    rw [← hc, ← LinkPoly.KauffmanDescent.componentOf_trianglePerm hT.ne_ab hT.ne_bc hT.ne_ac
      hT.edge_a hT.edge_b hT.edge_c d'']
    change Y.label (Y.code.componentOf (hiso.dartEquiv (X.code.trianglePerm a b c d''))) = _
    rw [← hρ]
    exact congrArg Prod.snd (htrack (ρ d'').1 (ρ d'').2)
  · exact absurd hi Sum.inr_ne_inl

/-- **Lee homology under a tracked third Reidemeister move.**  If the labelled planar code `Y` is
the labelled planar code `X` with a strand moved across a triangle, the relabelling carrying
directions and labels, then some isomorphism of the Lee homologies is filtered both ways and
intertwines the change of the label of every arc `z` of `X` off the sides of the triangle with that
of an arc `φ z` of `Y`; and every dart of `X` has such an arc `z` on its component for which `φ z`
lies on the component of `Y` with the same label.  Moreover, if the image of the canonical class of
an alternating enhanced state `x` of `X` has a nonzero coordinate at an alternating enhanced state
of `Y` whose state is the oriented state, then the state of `x` is the oriented state. -/
theorem exists_intertwines_of_isTrackedMove_triangle (hX : X.code.IsPlanar)
    (hY : Y.code.IsPlanar) {p : Bool × Bool × Bool} (h : IsTrackedMove (.inr (.inr p)) X Y) :
    ∃ (Φ : LeeHomology X.code ≃ₗ[ℚ] LeeHomology Y.code) (φ : X.code.Edge → Y.code.Edge)
      (S : Set X.code.Edge),
      (∀ n v, v ∈ leeFiltration X.code X.orient n ↔ Φ v ∈ leeFiltration Y.code Y.orient n) ∧
      (∀ z ∈ S, ∀ v, Φ (leeFlipH hX z v) = leeFlipH hY (φ z) (Φ v)) ∧
      (∀ d : X.code.Dart, ∃ z ∈ S, X.code.edgeComponent z = X.code.componentOf d ∧
        Y.label (Y.code.edgeComponent (φ z)) = X.label (X.code.componentOf d)) ∧
      (∀ l : Fin X.code.loops, Sum.inr l ∈ S) ∧
      ∀ (x : {x : EnhancedState X.code // x.IsAlternating})
        (y : {y : EnhancedState Y.code // y.IsAlternating}),
        leeCoordEquiv hY (Φ (leeCanonical hX x)) y ≠ 0 →
        y.1.state = Y.code.orientedState Y.orient → x.1.state = X.code.orientedState X.orient := by
  have hor := h.isOrientedMove
  have hpos := card_filter_sign_eq_of_isOrientedMove_triangle hor 1
  have hneg := card_filter_sign_eq_of_isOrientedMove_triangle hor (-1)
  obtain ⟨tm, tb, mb⟩ := p
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, hoa, hoc, -, -, -, hiso⟩ := h
  have hov : ¬ (X.code.isOver a = X.code.isOver b ∧ X.code.isOver b = X.code.isOver c) := by
    rintro ⟨e1, e2⟩
    rw [← e1, hoa, hoc] at e2
    exact Bool.noConfusion e2
  exact exists_intertwines_of_conjEdge_trianglePerm hX hY ⟨hab, hbc, hac, h₁, h₂, h₃⟩ hov hpos
    hneg rfl hiso

/-- **Lee homology under a tracked Reidemeister move.**  Let the labelled planar code `Y` be
obtained from the labelled planar code `X` by adding a curl, by pushing one strand over another, or
by moving a strand across a triangle, the relabelling that witnesses the move carrying the
directions and the labels of the darts.  Then some isomorphism of the Lee homologies is filtered
both ways and intertwines, for every arc `z` in a set `S` of arcs of `X`, the change of the label of
`z` with the change of the label of an arc `φ z` of `Y`; the set `S` contains every component
without crossings and, for every dart of `X`, an arc `z` of its component for which `φ z` lies on
the component of `Y` with the same label.  Moreover, if the image of the canonical class of an
alternating enhanced state `x` of `X` has a nonzero coordinate at an alternating enhanced state of
`Y` whose state is the oriented state, then the state of `x` is the oriented state. -/
theorem exists_intertwines_of_isTrackedMove (hX : X.code.IsPlanar) (hY : Y.code.IsPlanar)
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} (h : IsTrackedMove τ X Y) :
    ∃ (Φ : LeeHomology X.code ≃ₗ[ℚ] LeeHomology Y.code) (φ : X.code.Edge → Y.code.Edge)
      (S : Set X.code.Edge),
      (∀ n v, v ∈ leeFiltration X.code X.orient n ↔ Φ v ∈ leeFiltration Y.code Y.orient n) ∧
      (∀ z ∈ S, ∀ v, Φ (leeFlipH hX z v) = leeFlipH hY (φ z) (Φ v)) ∧
      (∀ d : X.code.Dart, ∃ z ∈ S, X.code.edgeComponent z = X.code.componentOf d ∧
        Y.label (Y.code.edgeComponent (φ z)) = X.label (X.code.componentOf d)) ∧
      (∀ l : Fin X.code.loops, Sum.inr l ∈ S) ∧
      ∀ (x : {x : EnhancedState X.code // x.IsAlternating})
        (y : {y : EnhancedState Y.code // y.IsAlternating}),
        leeCoordEquiv hY (Φ (leeCanonical hX x)) y ≠ 0 →
        y.1.state = Y.code.orientedState Y.orient → x.1.state = X.code.orientedState X.orient := by
  rcases τ with p | p | p
  · exact exists_intertwines_of_isTrackedMove_curl hX hY h
  · exact exists_intertwines_of_isTrackedMove_bigon hX hY h
  · exact exists_intertwines_of_isTrackedMove_triangle hX hY h

end KhovanovB
