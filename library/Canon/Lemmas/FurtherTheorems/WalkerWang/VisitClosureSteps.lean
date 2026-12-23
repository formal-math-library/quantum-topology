/-
The steps of visits that are closed up at their vertex.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.VisitMatrix
import Canon.Lemmas.FurtherTheorems.WalkerWang.VisitClosure

/-!
# The action of closed up visits

A visit and the visit by which its closure starts have the same steps, so a string acts alike on
them.

## Main results

* `FurtherTheorems.WalkerWang.visitMatrix_closure`: a closed up visit acts as the visit.
-/

-- the matrices of the steps need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherTheorems.WalkerWang

open CombinatorialMapB FusionTheory LatticeConjectures HigherFusion.WalkerWang

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {b : {dir : E → D // Γ.IsBranching dir}} {Q : Type*}
  {K : PlaquetteCurves Γ Q} (T : FusionTheory M) (B : T.Braiding) (s : M)

/-- The darts of a vertex in the copy of the graph. -/
theorem doubled_rot_pow (hΓ : Γ.IsTrivalent) (d : D) :
    ∀ j : ℕ, ((doubled b ∅ hΓ).rot ^ j) (d, false) = ((Γ.rot ^ j) d, false)
  | 0 => rfl
  | j + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply, doubled_rot_pow hΓ d j, pow_succ', Equiv.Perm.mul_apply]
    rfl

/-- The steps along a chord that is no turn act as those along its copy. -/
theorem map_localStep_chordSteps {P : Type*} (L : (doubled b ∅ K.trivalent).PlaquetteSystem P)
    {y z : Γ.SidePoint K.mid K.corner} {y' z' : (doubled b ∅ K.trivalent).SidePoint L.mid L.corner}
    (hy : y'.1 = (y.1, false)) (hyc : y'.2.1 = y.2.1) (hyt : y'.2.2.1 = y.2.2.1)
    (hz : z'.1 = (z.1, false)) (hzc : z'.2.1 = z.2.1) (hl : legsPassed y' z' = legsPassed y z)
    (h : ¬(legsPassed y z = 0 ∧ y.2.1 = false ∧ z.2.1 = false)) :
    (FusionTheory.chordSteps (doubled b ∅ K.trivalent) (doubledBranching b ∅ K.trivalent) L
        y' z').map (T.localStep B (doubled b ∅ K.trivalent) (doubledBranching b ∅ K.trivalent) s) =
      (K.chordSteps b y z).map (PlaquetteCurves.localStep (Γ := Γ) T B b s) := by
  have ho : ∀ d, (doubledBranching b ∅ K.trivalent).1
      ((doubled b ∅ K.trivalent).edge (d, false)) = (d, false) ↔ b.1 (Γ.edge d) = d :=
    fun d => (doubleDir_doubleEdge_eq_iff d false).trans (by simp [Xor])
  have h₁ : ∀ d, T.localStep B (doubled b ∅ K.trivalent) (doubledBranching b ∅ K.trivalent) s
      (Sum.inl (d, false)) = PlaquetteCurves.localStep (Γ := Γ) T B b s (Sum.inl (Sum.inl d)) :=
    fun d => slideMatrix_front T K.trivalent s d
  have h₂ : ∀ d top back, T.localStep B (doubled b ∅ K.trivalent)
      (doubledBranching b ∅ K.trivalent) s (Sum.inr ((d, false), top, back)) =
        PlaquetteCurves.localStep (Γ := Γ) T B b s (Sum.inl (Sum.inr (d, top, back))) :=
    fun d top back => by
      simp only [FusionTheory.localStep, PlaquetteCurves.localStep, crossMatrix_front]
  rw [FusionTheory.chordSteps, PlaquetteCurves.chordSteps, if_neg h]
  simp only [hy, hyc, hyt, hz, hzc, hl, ho, ne_eq, doubled_rot_pow, List.map_append,
    List.map_flatMap, List.map_cons, apply_ite (List.map _), List.map_nil, h₁, h₂]

section Closure

variable {I : Type*} {x : I → Γ.SidePoint K.mid K.corner} [Fintype (ClosurePoint x)]
  (hx : ∀ i, (x i).2.1 = false) (hz : ∀ i, (K.exitPoint (x i)).1 ≠ (x i).1)
  (hd : ∀ i j y, OnVisit (x i) y → OnVisit (x j) y → i = j)

/-- The dart, the kind of side and the sheet of a point of a closed up visit. -/
theorem point_closure (y : ClosurePoint x) (h : y.1.2 = false) :
    ((closure b hx hz hd).point y).1 = (y.1.1.1, false) ∧
      ((closure b hx hz hd).point y).2.1 = y.1.1.2.1 ∧
      ((closure b hx hz hd).point y).2.2.1 = y.1.1.2.2.1 := by
  refine ⟨?_, rfl, rfl⟩
  change (bif y.1.2 then mirrorDart y.1.1 else y.1.1.1, y.1.2) = _
  rw [h, cond_false]

/-- A chord of a closed up visit passes the same legs. -/
theorem legsPassed_closure {y z : ClosurePoint x} (hy : y.1.2 = false) (hz' : z.1.2 = false)
    (h : z.1.1.2.2.1 = y.1.1.2.2.1) :
    legsPassed ((closure b hx hz hd).point y) ((closure b hx hz hd).point z) =
      legsPassed y.1.1 z.1.1 := by
  obtain ⟨⟨y, _⟩, hy'⟩ := y
  obtain ⟨⟨z, _⟩, hz''⟩ := z
  subst hy hz'
  rw [OrderedSystem.legsPassed_point (S := closure b hx hz hd) h]
  exact congrArg (fun p => (ofLex p).1) (doubled_arc_front b K.trivalent y z)

/-- A closed up visit starts with the points of the visit. -/
theorem exists_iterate_start (i : I) {k : ℕ} (hk : k < K.visitLength (x i)) :
    ∃ y : ClosurePoint x, y.1 = (K.next^[k] (x i), false) ∧
      (closure b hx hz hd).numbered.next^[k] ((closure b hx hz hd).numbered.start i) =
        (closure b hx hz hd).point y :=
  ⟨_, (iterate_join_chord hx _ k).trans (iterate_closureNext_front hk),
    OrderedSystem.iterate_point _ k⟩

/-- A closed up visit runs through as many hexagons of the vertex as the visit. -/
theorem visitLength_closure (i : I) : (closure b hx hz hd).numbered.visitLength
    ((closure b hx hz hd).numbered.start i) = K.visitLength (x i) := by
  obtain ⟨h0, hs⟩ :=
    (closure b hx hz hd).numbered.visitLength_spec ((closure b hx hz hd).numbered.start_mid i)
  have h0' := (K.visitLength_spec (hx i)).1
  refine le_antisymm (Nat.sInf_le ⟨h0', ?_⟩) (not_lt.1 fun h => ?_)
  · obtain ⟨k, hk⟩ : ∃ k, K.visitLength (x i) = k + 1 := ⟨K.visitLength (x i) - 1, by omega⟩
    obtain ⟨y, hy, he⟩ := exists_iterate_start (b := b) hx hz hd i (k := k) (by omega)
    have h := K.exitPoint_side (hx i)
    rw [PlaquetteCurves.exitPoint, hk, Nat.add_sub_cancel] at h
    rw [hk, Function.iterate_succ_apply', he]
    change (joinPoint ((closure b hx hz hd).numberedChord _)).2.1 = false
    rw [joinPoint_side, OrderedSystem.numberedChord_point]
    exact (congrArg (fun y => (K.chord y.1).2.1) hy).trans h
  · obtain ⟨y, hy, he⟩ := exists_iterate_start (b := b) hx hz hd i h
    rw [PlaquetteSystem.nextEntry, he] at hs
    rw [show ((closure b hx hz hd).point y).2.1 = y.1.1.2.1 from rfl, hy,
      K.side_iterate_of_lt h0 h] at hs
    exact Bool.noConfusion hs

/-- The exit of a closed up visit. -/
theorem exists_exitPoint_start (i : I) : ∃ y : ClosurePoint x, y.1 = (K.exitPoint (x i), false) ∧
    (closure b hx hz hd).numbered.exitPoint ((closure b hx hz hd).numbered.start i) =
      (closure b hx hz hd).point y := by
  have h0 := (K.visitLength_spec (hx i)).1
  obtain ⟨y, hy, he⟩ := exists_iterate_start (b := b) hx hz hd i
    (k := K.visitLength (x i) - 1) (by omega)
  refine ⟨y.chord, Prod.ext (congrArg (fun y : Γ.SidePoint K.mid K.corner × Bool => K.chord y.1) hy)
    (congrArg Prod.snd hy :), ?_⟩
  rw [PlaquetteSystem.exitPoint, visitLength_closure, he]
  exact OrderedSystem.numberedChord_point y

/-- **A closed up visit acts as the visit.** -/
theorem visitMatrix_closure (i : I) :
    T.visitMatrix B (doubled b ∅ K.trivalent) (doubledBranching b ∅ K.trivalent)
        (closure b hx hz hd).numbered s ((closure b hx hz hd).numbered.start i) =
      K.visitMatrix T B b s (x i) := by
  rw [FusionTheory.visitMatrix, PlaquetteCurves.visitMatrix]
  congr 2
  rw [visitSteps, PlaquetteCurves.visitSteps, PlaquetteSystem.visitPoints,
    PlaquetteCurves.visitPoints, visitLength_closure, List.map_flatMap, List.map_flatMap,
    ← List.range_map_iterate, ← List.range_map_iterate, List.flatMap_map, List.flatMap_map]
  refine List.flatMap_congr fun k hk => ?_
  have hk := List.mem_range.1 hk
  obtain ⟨y, hy, he⟩ := exists_iterate_start (b := b) hx hz hd i hk
  have hy1 : y.1.1 = K.next^[k] (x i) := congrArg Prod.fst hy
  have hy2 : y.1.2 = false := congrArg Prod.snd hy
  obtain ⟨h1, h2, h3⟩ := point_closure (b := b) hx hz hd y hy2
  obtain ⟨h1', h2', -⟩ := point_closure (b := b) hx hz hd y.chord hy2
  have hl := legsPassed_closure (b := b) hx hz hd hy2 (z := y.chord) hy2 (K.chord_sheet _)
  rw [he, show (closure b hx hz hd).numbered.chord ((closure b hx hz hd).point y) =
    (closure b hx hz hd).point y.chord from OrderedSystem.numberedChord_point y, ← hy1]
  refine map_localStep_chordSteps T B s _ h1 h2 h3 h1' h2' hl fun ⟨hl0, ha, hc⟩ => hz i ?_
  rw [hy1] at hl0 ha hc
  obtain rfl : k = 0 := by
    by_contra h0
    rw [K.side_iterate_of_lt (Nat.pos_of_ne_zero h0) hk] at ha
    exact Bool.noConfusion ha
  have hn : K.visitLength (x i) = 1 := by
    by_contra hn
    rw [chord_corner (by omega)] at hc
    exact Bool.noConfusion hc
  rw [PlaquetteCurves.exitPoint, hn]
  by_contra hne
  have hne' : (K.next^[0] (x i)).1 ≠ (K.chord (K.next^[0] (x i))).1 := fun h => hne h.symm
  rw [legsPassed, if_neg hne'] at hl0
  split_ifs at hl0

end Closure

end FurtherTheorems.WalkerWang
