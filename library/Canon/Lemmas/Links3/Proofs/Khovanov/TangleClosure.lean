/-
A tangle code closed up by kinked arcs, with the kinks pulled straight.
-/
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.Erase
import Canon.Lemmas.Diagram.StraightenedPath
import Canon.Lemmas.Khovanov.ArcAlgebra.ArcCube
import Canon.Lemmas.Links3.Khovanov.ClosedCircles

/-!
# Closing a tangle code up with and without kinks

The proof closes a tangle diagram up by a crossingless pairing of its end points and puts a kink on
every closing arc.  For the pairing given by two crossingless matchings these kinks are curls, and
the diagram that is left when they are pulled straight is the closure `W(c) D a`.
-/

open TangleB TemperleyLiebB KhovanovArc

namespace Published3.Links.TangleClosure

/-! ### Following joined pairs -/

section Join

variable {W : Type*} [DecidableEq W]

/-- A step along a pairing `σ` after a jump from one point of a pair of the list `L` to the
other. -/
def Jump (L : List (W × W)) (σ : W → W) (u v : W) : Prop :=
  ∃ z, ((u, z) ∈ L ∨ (z, u) ∈ L) ∧ σ z = v

/-- After some pairs of points of a pairing have been joined, the partner of any other point is
reached along the old pairing with jumps at the joined pairs. -/
theorem reflTransGen_jump (L : List (W × W)) : ∀ (σ : W → W) (n : ℕ) (D : Set W), Joinable D L →
    ∀ w, w ∉ pairPoints L →
      Relation.ReflTransGen (Jump L σ) (σ w) ((L.foldl joinStep (σ, n)).1 w) := by
  induction L with
  | nil => exact fun σ n D _ w _ => .refl
  | cons y L ih =>
    intro σ n D hL w hw
    obtain ⟨h1, h2, h3, h4⟩ := hL
    have base : ∀ z, z ≠ y.1 → z ≠ y.2 →
        Relation.ReflTransGen (Jump (y :: L) σ) (σ z) (splice σ y.1 y.2 z) := by
      intro z hz hz'
      unfold splice
      rw [if_neg (by tauto)]
      split_ifs with e e'
      · exact .single ⟨y.2, .inl (by rw [e]; exact List.mem_cons_self), rfl⟩
      · exact .single ⟨y.1, .inr (by rw [e']; exact List.mem_cons_self), rfl⟩
      · exact .refl
    obtain ⟨hw1, hw2, hw3⟩ := notMem_pairPoints_cons hw
    refine (base w hw1 hw2).trans ?_
    refine Relation.reflTransGen_closed (fun u v h => ?_) _ _
      (ih (splice σ y.1 y.2) (if σ y.1 = y.2 then n + 1 else n) _ h4 w hw3)
    obtain ⟨z, hz, rfl⟩ := h
    have hzL : z ∈ pairPoints L := by
      rcases hz with hz | hz
      · exact ⟨_, hz, .inr rfl⟩
      · exact ⟨_, hz, .inl rfl⟩
    have hzD := notMem_of_joinable L _ h4 z hzL
    simp only [Set.mem_insert_iff, not_or] at hzD
    exact .head ⟨z, hz.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _), rfl⟩
      (base z hzD.1 hzD.2.1)

end Join

/-! ### The arcs of the closed diagram -/

section Stack

variable {a b c : ℕ} (D₂ : PD b c) (D₁ : PD a b)

/-- The partner of an end of the stacked code is reached along the arcs of the two codes with jumps
across the middle line. -/
theorem stackEdge_reached (x : (D₂.stack D₁).Dart) :
    Relation.ReflTransGen (Jump ((List.finRange b).map fun j =>
        ((Sum.inl (Sum.inr (Sum.inr j)), Sum.inr (Sum.inr (Sum.inl j))) :
          (D₁.Dart ⊕ D₂.Dart) × (D₁.Dart ⊕ D₂.Dart))) (Sum.map D₁.edge D₂.edge))
      (Sum.map D₁.edge D₂.edge (PD.stackIncl D₂ D₁ x))
      (PD.stackIncl D₂ D₁ ((D₂.stack D₁).edge x)) := by
  have h := reflTransGen_jump _ (Sum.map D₁.edge D₂.edge) (D₂.loops + D₁.loops) ∅
    (PD.joinable_middle D₂ D₁ _ (List.nodup_finRange _) ∅ fun _ _ => ⟨id, id⟩)
    (PD.stackIncl D₂ D₁ x) (by rw [PD.pairPoints_middle]; exact PD.stackIncl_notMem D₂ D₁ x)
  exact (PD.stackIncl_stackEdge D₂ D₁ x).symm ▸ h

end Stack

variable {m n : ℕ} (D : PD (2 * n) (2 * m)) (a : Matching n) (c : Matching m)

/-- A step along the arcs of `D` after a passage along a closing arc. -/
def Closing (κ : Fin (2 * n) ⊕ Fin (2 * m) → Fin (2 * n) ⊕ Fin (2 * m)) (u v : D.Dart) : Prop :=
  ∃ p, u = Sum.inr p ∧ v = D.edge (Sum.inr (κ p))

open ClosedCircles

/-- A dart of `D` with the matching `a` below, as a dart of `D`. -/
def lower (x : (D.stack (cup a)).Dart) : D.Dart :=
  Sum.map id (Sum.map (fun i : Fin 0 => i.elim0) id) x

/-- Its place in the two codes. -/
theorem stackIncl_cup (x : (D.stack (cup a)).Dart) :
    PD.stackIncl D (cup a) x = Sum.inr (lower D a x) := by
  rcases x with ⟨k, i⟩ | i | j
  · exact PD.stackIncl_castAdd D (cup a) k i
  · exact i.elim0
  · rfl

/-- The partner of an end of `D` with the matching `a` below is reached in `D` along closing
arcs. -/
theorem cup_reached (x : (D.stack (cup a)).Dart) :
    Relation.ReflTransGen (Closing D (boundaryPairing a c)) (D.edge (lower D a x))
      (lower D a ((D.stack (cup a)).edge x)) := by
  have h := stackEdge_reached D (cup a) x
  rw [stackIncl_cup, stackIncl_cup, Sum.map_inr] at h
  have key : ∀ w, Relation.ReflTransGen (Jump ((List.finRange (2 * n)).map fun j =>
      ((Sum.inl (Sum.inr (Sum.inr j)), Sum.inr (Sum.inr (Sum.inl j))) :
        ((cup a).Dart ⊕ D.Dart) × ((cup a).Dart ⊕ D.Dart)))
      (Sum.map (cup a).edge D.edge)) (Sum.inr (D.edge (lower D a x))) w →
      (∃ u, w = Sum.inr u ∧ Relation.ReflTransGen (Closing D (boundaryPairing a c))
        (D.edge (lower D a x)) u) ∨
      ∃ i, w = Sum.inl (Sum.inr (Sum.inr (a.partner i))) ∧
        Relation.ReflTransGen (Closing D (boundaryPairing a c)) (D.edge (lower D a x))
          (Sum.inr (Sum.inl i)) := by
    intro w hw
    induction hw with
    | refl => exact .inl ⟨_, rfl, .refl⟩
    | @tail w w' _ h ih =>
      obtain ⟨z, hz, rfl⟩ := h
      simp only [List.mem_map, Prod.mk.injEq] at hz
      rcases ih with ⟨u, rfl, hu⟩ | ⟨i, rfl, hi⟩
      · rcases hz with ⟨j, -, h, -⟩ | ⟨j, -, rfl, h⟩
        · simp at h
        · obtain rfl := Sum.inr_injective h
          exact .inr ⟨j, congrArg Sum.inl (cup_edge a j), hu⟩
      · rcases hz with ⟨j, -, h, rfl⟩ | ⟨j, -, -, h⟩
        · obtain rfl : j = a.partner i := by simpa using h
          exact .inl ⟨_, rfl, hi.tail ⟨_, rfl, rfl⟩⟩
        · simp at h
  rcases key _ h with ⟨u, hu, h⟩ | ⟨i, hi, -⟩
  · rwa [Sum.inr_injective hu]
  · simp at hi

/-- The crossings of the closed diagram are those of `D`. -/
def crossing : Fin (closeUp D a c).numCrossings → Fin D.numCrossings :=
  Fin.cast (Nat.zero_add _)

/-- The place of an end of the closed diagram in the two codes. -/
theorem stackIncl_cap (x : (closeUp D a c).Dart) :
    PD.stackIncl (cap c) (D.stack (cup a)) (Sum.inl x) =
      Sum.inl (Sum.inl (crossing D a c x.1, x.2)) := by
  have h := PD.stackIncl_natAdd (cap c) (D.stack (cup a)) (crossing D a c x.1) x.2
  have e : x = (Fin.natAdd (cap c).numCrossings (crossing D a c x.1), x.2) :=
    Prod.ext (Fin.ext (Nat.zero_add _).symm) rfl
  exact (congrArg (fun x => PD.stackIncl (cap c) (D.stack (cup a)) (Sum.inl x))
    e).trans h

/-- The partner of an end of the closed diagram is reached in `D` along closing arcs. -/
theorem closeUp_reached (x : (closeUp D a c).Dart) :
    Relation.ReflTransGen (Closing D (boundaryPairing a c))
      (D.edge (Sum.inl (crossing D a c x.1, x.2)))
      (Sum.inl (crossing D a c ((closeUp D a c).edge x).1, ((closeUp D a c).edge x).2)) := by
  let x₀ : (D.stack (cup a)).Dart := Sum.inl (crossing D a c x.1, x.2)
  have e : PD.stackIncl (cap c) (D.stack (cup a))
      (((cap c).stack (D.stack (cup a))).edge (Sum.inl x)) =
        Sum.inl (Sum.inl (crossing D a c ((closeUp D a c).edge x).1, ((closeUp D a c).edge x).2)) :=
    (congrArg (PD.stackIncl (cap c) (D.stack (cup a)))
      (RawPD.inl_toLinkCode_edge ((cap c).stack (D.stack (cup a))).toRaw
        (PD.isPlanar_toRaw _) x).symm).trans (stackIncl_cap D a c _)
  have h := (congrArg₂ (Relation.ReflTransGen _) (congrArg
    (Sum.map (D.stack (cup a)).edge (cap c).edge) (stackIncl_cap D a c x)) e).mp
      (stackEdge_reached (cap c) (D.stack (cup a)) (Sum.inl x))
  have key : ∀ w, Relation.ReflTransGen (Jump ((List.finRange (2 * m)).map fun j =>
      ((Sum.inl (Sum.inr (Sum.inr j)), Sum.inr (Sum.inr (Sum.inl j))) :
        ((D.stack (cup a)).Dart ⊕ (cap c).Dart) ×
          ((D.stack (cup a)).Dart ⊕ (cap c).Dart)))
      (Sum.map (D.stack (cup a)).edge (cap c).edge))
        (Sum.inl ((D.stack (cup a)).edge x₀)) w →
      (∃ u, w = Sum.inl u ∧ Relation.ReflTransGen (Closing D (boundaryPairing a c))
        (D.edge (lower D a x₀)) (lower D a u)) ∨
      ∃ j, w = Sum.inr (Sum.inr (Sum.inl (c.partner j))) ∧
        Relation.ReflTransGen (Closing D (boundaryPairing a c)) (D.edge (lower D a x₀))
          (Sum.inr (Sum.inr j)) := by
    intro w hw
    induction hw with
    | refl => exact .inl ⟨_, rfl, cup_reached D a c x₀⟩
    | @tail w w' _ h ih =>
      obtain ⟨z, hz, rfl⟩ := h
      simp only [List.mem_map, Prod.mk.injEq] at hz
      rcases ih with ⟨u, rfl, hu⟩ | ⟨j, rfl, hj⟩
      · rcases hz with ⟨j, -, h, rfl⟩ | ⟨j, -, -, h⟩
        · obtain rfl := Sum.inl_injective h
          exact .inr ⟨j, congrArg Sum.inr (cap_edge c j), hu⟩
        · simp at h
      · rcases hz with ⟨i, -, h, -⟩ | ⟨i, -, rfl, h⟩
        · simp at h
        · obtain rfl : i = c.partner j := by simpa using h
          exact .inl ⟨_, rfl, (hj.tail ⟨_, rfl, rfl⟩).trans
            (cup_reached D a c (Sum.inr (Sum.inr (c.partner j))))⟩
  rcases key _ h with ⟨u, hu, h⟩ | ⟨j, hj, -⟩
  · obtain rfl := Sum.inl_injective hu
    exact h
  · simp at hj

/-! ### Pulling the kinks straight -/

/-- The diagram `D` closed up by two matchings, with a kink on each closing arc. -/
noncomputable abbrev kinked : Diagram.PD :=
  D.toRaw.closeWith (isDiagram_boundaryPairing a c) D.isPlanar_toRaw

/-- The kinks. -/
def kinks : List (kinked D a c).Crossing :=
  (List.finRange (RawPD.capCount (boundaryPairing a c))).map (Fin.natAdd D.numCrossings)

/-- The kinks are different. -/
theorem nodup_kinks : (kinks D a c).Nodup :=
  (List.nodup_finRange _).map (Fin.natAdd_injective _ _)

/-- The crossings besides the kinks are those of `D`. -/
theorem mem_kinks {k : (kinked D a c).Crossing} :
    k ∈ kinks D a c ↔ ∀ i : Fin D.numCrossings, Fin.castAdd _ i ≠ k := by
  induction k using Fin.addCases with
  | left i =>
    refine ⟨fun h => ?_, fun h => absurd rfl (h i)⟩
    obtain ⟨j, -, h⟩ := List.mem_map.1 h
    have h' : D.numCrossings + j.1 = i.1 := congrArg Fin.val h
    have hi : i.1 < D.numCrossings := i.2
    omega
  | right j =>
    refine ⟨fun _ i h => ?_, fun _ => List.mem_map.2 ⟨j, List.mem_finRange _, rfl⟩⟩
    have h' : i.1 = D.numCrossings + j.1 := congrArg Fin.val h
    omega

/-- The place of a dart of `D` in the diagram with kinks. -/
noncomputable def place (d : D.Dart) : (kinked D a c).Dart :=
  D.toRaw.closedDart (isDiagram_boundaryPairing a c) (Sum.inl d)

/-- The arcs of `D` in the diagram with kinks. -/
theorem edge_place (d : D.Dart) :
    (kinked D a c).edge (place D a c d) = place D a c (D.edge d) :=
  D.toRaw.closedEdge_closedDart (isDiagram_boundaryPairing a c) (Sum.inl d)

/-- The loop at a kink. -/
theorem edge_kink (j : Fin (RawPD.capCount (boundaryPairing a c))) (s : Bool) :
    (kinked D a c).edge (Fin.natAdd D.numCrossings j, bif s then 3 else 2) =
      (Fin.natAdd D.numCrossings j, bif s then 2 else 3) :=
  (D.toRaw.closedEdge_closedDart (isDiagram_boundaryPairing a c) (Sum.inr (j, s))).trans
    (by cases s <;> rfl)

/-- Passing straight through a kink leads from an end point to its partner. -/
theorem exits_place {u v : D.Dart} (h : Relation.ReflTransGen (Closing D (boundaryPairing a c)) u v)
    {x : Fin D.numCrossings × ZMod 4} (hv : v = Sum.inl x) :
    (kinked D a c).Exits (kinks D a c) (place D a c u) (place D a c v) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    subst hv
    exact .done fun h => (mem_kinks D a c).1 h x.1 rfl
  | head h _ ih =>
    obtain ⟨p, rfl, rfl⟩ := h
    obtain ⟨⟨j, s⟩, rfl⟩ := (RawPD.capEnd_bijective (isDiagram_boundaryPairing a c)).2 p
    have hmem : Fin.natAdd D.numCrossings j ∈ kinks D a c :=
      List.mem_map.2 ⟨j, List.mem_finRange _, rfl⟩
    have hplace : ∀ s, place D a c (Sum.inr (RawPD.capEnd (boundaryPairing a c) (j, s))) =
        (Fin.natAdd D.numCrossings j, bif s then 1 else 0) := fun s =>
      (RawPD.closedDart_inl_inr (isDiagram_boundaryPairing a c) D.toRaw _).trans
        (by rw [RawPD.capSlot_capEnd]; rfl)
    have e1 : (kinked D a c).edge ((kinked D a c).opp
        (place D a c (Sum.inr (RawPD.capEnd (boundaryPairing a c) (j, s))))) =
          (Fin.natAdd D.numCrossings j, bif s then 2 else 3) := by
      refine (congrArg (fun d => (kinked D a c).edge ((kinked D a c).opp d)) (hplace s)).trans ?_
      cases s
      · exact edge_kink D a c j false
      · exact edge_kink D a c j true
    have e2 : (kinked D a c).edge ((kinked D a c).opp
        (Fin.natAdd D.numCrossings j, bif s then 2 else 3)) =
          place D a c (D.edge (Sum.inr (RawPD.capEnd (boundaryPairing a c) (j, !s)))) := by
      refine Eq.trans ?_ (edge_place D a c _)
      refine congrArg (kinked D a c).edge (Eq.trans ?_ (hplace (!s)).symm)
      cases s <;> rfl
    rw [RawPD.apply_capEnd (isDiagram_boundaryPairing a c)] at ih
    refine .step ((congrArg (fun d : (kinked D a c).Dart => d.1 ∈ kinks D a c) (hplace s)).mpr hmem)
      ?_
    rw [e1]
    refine .step hmem ?_
    exact (congrArg (fun d => (kinked D a c).Exits (kinks D a c) d (place D a c v)) e2).mpr ih

/-- The crossings of the closed diagram in the diagram with kinks. -/
def old (x : (closeUp D a c).Crossing) : (kinked D a c).Crossing :=
  Fin.castAdd _ (crossing D a c x)

/-- The arcs of the closed diagram are the arcs with the kinks pulled straight. -/
theorem straightened_old (x : (closeUp D a c).Crossing) (i : ZMod 4) :
    (kinked D a c).straightened (kinks D a c) (old D a c x, i) =
      (old D a c ((closeUp D a c).edge (x, i)).1, ((closeUp D a c).edge (x, i)).2) := by
  refine Diagram.PD.straightened_eq_of_exits (nodup_kinks D a c)
    (fun h => (mem_kinks D a c).1 h _ rfl) ?_
  have h := exits_place D a c (closeUp_reached D a c (x, i)) rfl
  rw [← edge_place] at h
  exact h

/-- The strands in front are the same. -/
theorem isOver_old (x : (closeUp D a c).Crossing) (i : ZMod 4) :
    (kinked D a c).isOver (old D a c x, i) = (closeUp D a c).isOver (x, i) := by
  have h : (Fin.addCases D.oddOver (fun _ => false) (old D a c x) : Bool) =
      PD.stackOddOver (cap c) (D.stack (cup a)) x := by
    refine (Fin.addCases_left (crossing D a c x)).trans ?_
    have e : x = Fin.natAdd (cap c).numCrossings (crossing D a c x) :=
      Fin.ext (Nat.zero_add _).symm
    refine Eq.trans ?_ (congrArg (PD.stackOddOver (cap c) (D.stack (cup a))) e).symm
    refine Eq.trans ?_ (Fin.append_right _ _ _).symm
    exact (Fin.append_left D.oddOver (cup a).oddOver (crossing D a c x)).symm
  exact congrArg (fun v => decide (i = 1 ∨ i = 3) == v) h

/-- The circles of a state, with the kinks smoothed to plain arcs. -/
theorem numCircles_closeUp (s : D.State) :
    (closeUp D a c).numCircles (closedState D s a c) =
      (kinked D a c).numCircles (D.toRaw.closedState (boundaryPairing a c) s) := by
  obtain ⟨e⟩ := nonempty_circle_equiv D s a c
  rw [← Diagram.PD.card_circle, ← Diagram.PD.card_circle]
  refine Fintype.card_congr (e.symm.trans (Equiv.ofBijective
    (Quotient.lift (D.toRaw.closedCircle (isDiagram_boundaryPairing a c) D.isPlanar_toRaw s)
      fun x y h => (mk_eq_iff_closedCircle D s a c x y).1 (Quotient.sound h)) ⟨?_, fun C => ?_⟩))
  · rintro ⟨x⟩ ⟨y⟩ h
    exact (mk_eq_iff_closedCircle D s a c x y).2 h
  · obtain ⟨x, rfl⟩ := RawPD.closedCircle_surjective _ D.toRaw D.isPlanar_toRaw s C
    exact ⟨Quotient.mk _ x, rfl⟩

/-- The crossings of the closed diagram keep their names. -/
theorem old_injective : Function.Injective (old D a c) :=
  (Fin.castAdd_injective _ _).comp (Fin.cast_injective _)

/-- The kinks are the crossings that do not belong to the closed diagram. -/
theorem mem_kinks_iff_old (k : (kinked D a c).Crossing) :
    k ∈ kinks D a c ↔ ∀ x, old D a c x ≠ k := by
  rw [mem_kinks]
  refine ⟨fun h x => h _, fun h i => ?_⟩
  exact h (Fin.cast (Nat.zero_add _).symm i)

/-- Two smoothings have the same closed curves if each joins only ends on one curve of the
other. -/
theorem circleSetoid_le {H : Type*} {α τ τ' : H → H}
    (h : ∀ x, StateCircles.circleSetoid α τ x (τ' x)) :
    StateCircles.circleSetoid α τ' ≤ StateCircles.circleSetoid α τ := by
  refine Setoid.eqvGen_le ?_
  rintro x y (rfl | rfl)
  · exact Relation.EqvGen.rel _ _ (.inl rfl)
  · exact h x

/-- Smoothing the kinks to plain arcs and pulling them straight gives the same closed curves. -/
theorem numCircles_passThrough (s : D.State) :
    StateCircles.numCircles (kinked D a c).edge ((kinked D a c).passThrough (kinks D a c)
        ((kinked D a c).smooth (D.toRaw.closedState (boundaryPairing a c) s))) =
      StateCircles.numCircles (kinked D a c).edge
        ((kinked D a c).smooth (D.toRaw.closedState (boundaryPairing a c) s)) := by
  set t := D.toRaw.closedState (boundaryPairing a c) s with ht
  -- the smoothing at a kink
  have hsm : ∀ (j : Fin (RawPD.capCount (boundaryPairing a c))) (i : ZMod 4),
      (kinked D a c).smooth t (Fin.natAdd D.numCrossings j, i) =
        (Fin.natAdd D.numCrossings j, if i = 1 ∨ i = 3 then i + 1 else i - 1) := by
    intro j i
    have h1 : (kinked D a c).isOver (Fin.natAdd D.numCrossings j, i) =
        (decide (i = 1 ∨ i = 3) == false) :=
      congrArg (fun v => decide (i = 1 ∨ i = 3) == v)
        (Fin.addCases_right (motive := fun _ => Bool) (left := D.oddOver)
          (right := fun _ => false) j)
    have h2 : t (Fin.natAdd D.numCrossings j) = false :=
      Fin.addCases_right (motive := fun _ => Bool) (left := s) (right := fun _ => false) j
    unfold Diagram.PD.smooth
    rw [h1]
    refine (congrArg (fun v => if (decide (i = 1 ∨ i = 3) == false) = v then _ else _) h2).trans ?_
    by_cases hi : i = 1 ∨ i = 3 <;> simp only [hi, decide_true, decide_false] <;> rfl
  have hle : ∀ {τ τ' : (kinked D a c).Dart → (kinked D a c).Dart},
      (∀ x, StateCircles.circleSetoid (kinked D a c).edge τ x (τ' x)) →
      (∀ x, StateCircles.circleSetoid (kinked D a c).edge τ' x (τ x)) →
      StateCircles.numCircles (kinked D a c).edge τ' =
        StateCircles.numCircles (kinked D a c).edge τ :=
    fun h h' => congrArg (fun S => Nat.card (Quotient S)) (le_antisymm (circleSetoid_le h)
      (circleSetoid_le h'))
  -- the four ends at a kink lie on one curve
  have key : ∀ {τ : (kinked D a c).Dart → (kinked D a c).Dart}
      (j : Fin (RawPD.capCount (boundaryPairing a c))),
      (∀ i : ZMod 4, i = 0 ∨ i = 1 → ∃ i', (i' = 2 ∨ i' = 3) ∧
        τ (Fin.natAdd D.numCrossings j, i) = (Fin.natAdd D.numCrossings j, i')) →
      ∀ i i', StateCircles.circleSetoid (kinked D a c).edge τ (Fin.natAdd D.numCrossings j, i)
        (Fin.natAdd D.numCrossings j, i') := by
    intro τ j h
    have h23 : StateCircles.circleSetoid (kinked D a c).edge τ (Fin.natAdd D.numCrossings j, 2)
        (Fin.natAdd D.numCrossings j, 3) :=
      Relation.EqvGen.rel _ _ (.inl (edge_kink D a c j false).symm)
    have h2 : ∀ i, StateCircles.circleSetoid (kinked D a c).edge τ
        (Fin.natAdd D.numCrossings j, i) (Fin.natAdd D.numCrossings j, 2) := by
      intro i
      have hfour : i = 2 ∨ i = 3 ∨ i = 0 ∨ i = 1 := by
        revert i
        decide
      rcases hfour with rfl | rfl | hi
      · exact Setoid.refl' _ _
      · exact Setoid.symm' _ h23
      · obtain ⟨i', rfl | rfl, he⟩ := h i hi
        · exact Relation.EqvGen.rel _ _ (.inr he.symm)
        · exact Setoid.trans' _ (Relation.EqvGen.rel _ _ (.inr he.symm)) (Setoid.symm' _ h23)
    exact fun i i' => Setoid.trans' _ (h2 i) (Setoid.symm' _ (h2 i'))
  have hmem : ∀ x : (kinked D a c).Dart, x.1 ∈ kinks D a c →
      ∃ j i, x = (Fin.natAdd D.numCrossings j, i) := by
    rintro ⟨k, i⟩ hk
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hk
    exact ⟨j, i, rfl⟩
  have hkink : ∀ j : Fin (RawPD.capCount (boundaryPairing a c)),
      Fin.natAdd D.numCrossings j ∈ kinks D a c := fun j =>
    List.mem_map.2 ⟨j, List.mem_finRange _, rfl⟩
  refine hle (fun x => ?_) fun x => ?_
  · by_cases hx : x.1 ∈ kinks D a c
    · rw [(kinked D a c).passThrough_of_mem _ hx]
      obtain ⟨j, i, rfl⟩ := hmem x hx
      refine key j (fun i hi => ⟨_, ?_, hsm j i⟩) i (i + 2)
      rcases hi with rfl | rfl <;> decide
    · rw [(kinked D a c).passThrough_of_notMem _ hx]
      exact Relation.EqvGen.rel _ _ (.inr rfl)
  · by_cases hx : x.1 ∈ kinks D a c
    · obtain ⟨j, i, rfl⟩ := hmem x hx
      refine (congrArg (StateCircles.circleSetoid (kinked D a c).edge _ _) (hsm j i)).mpr ?_
      refine key j (fun i hi =>
        ⟨i + 2, ?_, (kinked D a c).passThrough_of_mem _ (hkink j)⟩) i _
      rcases hi with rfl | rfl <;> decide
    · refine Relation.EqvGen.rel _ _ (.inr ?_)
      exact ((kinked D a c).passThrough_of_notMem _ hx).symm

/-- The components without crossings are those that close up when the kinks are pulled straight. -/
theorem loops_closeUp :
    (closeUp D a c).loops = (kinked D a c).loops + (kinked D a c).closedStrands (kinks D a c) := by
  let s : D.State := fun _ => false
  obtain ⟨t, ht'⟩ : ∃ t, t = D.toRaw.closedState (boundaryPairing a c) s := ⟨_, rfl⟩
  have ht : closedState D s a c = fun x => t (old D a c x) := by
    funext x
    subst ht'
    refine Eq.trans ?_ (Fin.addCases_left (motive := fun _ => Bool) (left := s)
      (right := fun _ => false) (crossing D a c x)).symm
    have e : x = Fin.natAdd (cap c).numCrossings (crossing D a c x) :=
      Fin.ext (Nat.zero_add _).symm
    exact (congrArg (closedState D s a c) e).trans ((Fin.append_right _ _ _).trans
      (Fin.append_left s _ (crossing D a c x)))
  have h1 := Diagram.PD.numCircles_straightened_eq (nodup_kinks D a c) (old D a c) (fun _ => 0)
    (old_injective D a c) (mem_kinks_iff_old D a c)
    (fun x i => by simpa using straightened_old D a c x i)
    (fun x i => by simpa using isOver_old D a c x i) t
  have h2 := (kinked D a c).numCircles_straightened (kinks D a c)
    ((kinked D a c).passThrough (kinks D a c) ((kinked D a c).smooth t))
    ((kinked D a c).passThrough_passThrough _ _)
    fun k hk i => (kinked D a c).passThrough_of_mem _ hk
  have h3 := numCircles_closeUp D a c s
  rw [Diagram.PD.numCircles_eq, Diagram.PD.numCircles_eq, ht, ← numCircles_passThrough, ← ht'] at h3
  omega

/-- Every crossing that the proof puts on a closing arc is a curl, and when these curls are pulled
straight the closed diagram `W(c) D a` is left. -/
theorem closeWith_erases_closeUp :
    (∀ k ∈ kinks D a c, (D.toRaw.closeWith (isDiagram_boundaryPairing a c) D.isPlanar_toRaw).edge
      (k, 2) = (k, 3)) ∧
    (D.toRaw.closeWith (isDiagram_boundaryPairing a c) D.isPlanar_toRaw).Erases (kinks D a c)
      (closeUp D a c) := by
  refine ⟨fun k hk => ?_, old D a c, fun _ => 0, loops_closeUp D a c, old_injective D a c,
    mem_kinks_iff_old D a c, fun x i => by simpa using straightened_old D a c x i,
    fun x i => by simpa using isOver_old D a c x i⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hk
  exact edge_kink D a c j false

end Published3.Links.TangleClosure
