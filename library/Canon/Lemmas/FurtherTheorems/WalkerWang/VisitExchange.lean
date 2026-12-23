/-
Exchanges of two strings that visit a vertex.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.EndExchange
import Canon.Lemmas.FurtherTheorems.WalkerWang.VisitClosureSteps

/-!
# Two strings that visit a vertex

Two strings along different visits of plaquette curves at one vertex exchange there by the exchanges
on the edges that both pass. The curves may be long and irregular: the visits are closed up at the
vertex, where the result on closed strings applies.

## Main definitions

* `FurtherTheorems.WalkerWang.passBond`: the junctions at the darts of a vertex that a string passes.

## Main results

* `FurtherTheorems.WalkerWang.labels_of_visitMatrix_ne_zero`: the labels that a visit changes.
* `FurtherTheorems.WalkerWang.sum_visitMatrix_mul_eq_visitExchange`: the exchange at a vertex.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherTheorems.WalkerWang

open CombinatorialMapB FusionTheory LatticeConjectures HigherFusion.WalkerWang

universe u

/-- The junctions at the darts of a vertex that a string passes: `j` at the dart `a` by which it
comes in, `j'` at the dart `z` by which it goes out. -/
def passBond {D J : Type*} [DecidableEq D] (a z : D) (j' j : J) (d : D) : Option J :=
  if d = a then some j else if d = z then some j' else none

/-- The junctions of a string are at the darts by which it comes in and goes out. -/
theorem dart_eq_of_isSome_passBond {D J : Type*} [DecidableEq D] {a z d : D} {j' j : J}
    (h : (passBond a z j' j d).isSome) : d = a ∨ d = z := by
  by_contra hne
  rw [not_or] at hne
  simp [passBond, hne.1, hne.2] at h

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {Q : Type*} {K : PlaquetteCurves Γ Q}

/-- If two visits run along one chord, the first runs along the chord where the second comes in. -/
theorem OnVisit.start_of_common {x x' y : Γ.SidePoint K.mid K.corner} (hx : x.2.1 = false)
    (h : OnVisit x y) (h' : OnVisit x' y) : OnVisit x x' := by
  obtain ⟨k, hk, h'⟩ := h'
  have hy : OnVisit x (K.next^[k] x') := by
    rcases h' with h' | h'
    · exact h'.symm ▸ h
    · exact h'.symm ▸ h.chord
  clear h h'
  induction k with
  | zero => exact hy
  | succ k ih =>
    refine ih (by omega) ?_
    have h1 := hy.join hx (K.side_iterate_of_lt k.succ_pos hk)
    rw [Function.iterate_succ_apply', PlaquetteCurves.next, joinPoint_joinPoint] at h1
    have h2 := h1.chord
    rwa [K.chord_chord] at h2

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {b : {dir : E → D // Γ.IsBranching dir}}

/-! ### Strings in the copy of the graph -/

section Front

variable [DecidableEq V] (hΓ : Γ.IsTrivalent)

/-- The copy of a dart leaves its vertex when the dart does. -/
theorem doubledBranching_front_iff (d : D) :
    (doubledBranching b ∅ hΓ).1 ((doubled b ∅ hΓ).edge (d, false)) = (d, false) ↔
      b.1 (Γ.edge d) = d :=
  (doubleDir_doubleEdge_eq_iff d false).trans (by simp [Xor])

/-- A string has the same sense in the copy. -/
theorem runsAlong_front (entry : Bool) (d : D) :
    runsAlong (doubled b ∅ hΓ) (doubledBranching b ∅ hΓ) entry (d, false) =
      runsAlong Γ b entry d := by
  rw [runsAlong, runsAlong, decide_eq_decide.2 (doubledBranching_front_iff hΓ d)]

/-- The labels of a state in the copy. -/
theorem stateLabel_front (y : Σ a b c, T.V a b c) (d : D) :
    stateLabel (doubled b ∅ hΓ) (doubledBranching b ∅ hΓ).1 y (d, false) =
      stateLabel Γ b.1 y d := by
  simp only [stateLabel, show (doubled b ∅ hΓ).rot (d, false) = (Γ.rot d, false) from rfl,
    doubled_isRoot_iff, doubledBranching_front_iff]

end Front

/-! ### Junctions and exchanges of closed up visits -/

section Closure

variable [DecidableEq V] (B : T.Braiding) {I : Type*} {x : I → Γ.SidePoint K.mid K.corner}
  [Fintype (ClosurePoint x)] (hx : ∀ i, (x i).2.1 = false)
  (hz : ∀ i, (K.exitPoint (x i)).1 ≠ (x i).1)
  (hd : ∀ i j y, OnVisit (x i) y → OnVisit (x j) y → i = j)

/-- The dart by which a closed up visit goes out. -/
theorem dart_exitPoint_start (i : I) :
    ((closure b hx hz hd).numbered.exitPoint ((closure b hx hz hd).numbered.start i)).1 =
      ((K.exitPoint (x i)).1, false) := by
  obtain ⟨y, hy, he⟩ := exists_exitPoint_start (b := b) hx hz hd i
  rw [he]
  refine (point_closure (b := b) hx hz hd y (congrArg Prod.snd hy)).1.trans ?_
  rw [show y.1.1 = K.exitPoint (x i) from congrArg Prod.fst hy]

/-- The junctions of a closed up visit. -/
theorem visitBond_closure (i : I) (j' j : Σ a b c, T.V a b c) (d : D) :
    T.visitBond (doubled b ∅ K.trivalent) (closure b hx hz hd).numbered
        ((closure b hx hz hd).numbered.start i) j' j (d, false) =
      passBond (x i).1 (K.exitPoint (x i)).1 j' j d := by
  rw [visitBond, dart_exitPoint_start,
    show ((closure b hx hz hd).numbered.start i).1 = ((x i).1, false) from rfl, passBond]
  simp only [Prod.mk.injEq, and_true]

/-- The darts by which a closed up visit comes in and goes out. -/
theorem dart_closure {i : I} {d : D} (h : d = (x i).1 ∨ d = (K.exitPoint (x i)).1) :
    (d, false) = ((closure b hx hz hd).numbered.start i).1 ∨
      (d, false) =
        ((closure b hx hz hd).numbered.exitPoint ((closure b hx hz hd).numbered.start i)).1 := by
  refine h.imp (fun h => ?_) fun h => ?_
  · rw [h]
    rfl
  · rw [dart_exitPoint_start, h]

/-- Two points of closed up visits exchange as the points of the visits. -/
theorem pointExchange_closure (s t : M) (entry entry' : Bool) {y y' : ClosurePoint x}
    (hy : y.1.2 = false) (hy' : y'.1.2 = false) (hc : y.1.1.2.1 = y'.1.1.2.1)
    (h : y.1.1.1 = y'.1.1.1) :
    pointExchange B (doubledBranching b ∅ K.trivalent) s t entry entry'
        ((closure b hx hz hd).point y) ((closure b hx hz hd).point y') =
      pointExchange B b s t entry entry' y.1.1 y'.1.1 := by
  have ha : runsAlong (doubled b ∅ K.trivalent) (doubledBranching b ∅ K.trivalent) entry
      ((closure b hx hz hd).point y).1 = runsAlong Γ b entry y.1.1.1 := by
    rw [(point_closure (b := b) hx hz hd y hy).1, runsAlong_front]
  have h3 : ∀ y, ((closure b hx hz hd).point y).2.2.1 = y.1.1.2.2.1 := fun _ => rfl
  simp only [pointExchange, ha, h3]
  congr 1
  by_cases ht : y.1.1.2.2.1 = y'.1.1.2.2.1
  · congr 2
    rw [decide_eq_decide]
    obtain ⟨⟨y, _⟩, _⟩ := y
    obtain ⟨⟨y', _⟩, _⟩ := y'
    subst hy hy'
    have hs : (closure b hx hz hd).side ⟨(y, false), by assumption⟩ =
      (closure b hx hz hd).side ⟨(y', false), by assumption⟩ :=
        Prod.ext (Prod.ext h rfl) (Prod.ext hc ht)
    refine (OrderedSystem.index_lt_index_iff hs).trans ?_
    exact Nat.cast_lt (α := ℤ)
  · exact exchangeSense_of_ne _ _ _ ht

/-- Two closed up visits exchange as the visits. -/
theorem visitExchange_closure (s t : M) {i i' : I} {d : D}
    (h : d = (x i).1 ∨ d = (K.exitPoint (x i)).1) (h' : d = (x i').1 ∨ d = (K.exitPoint (x i')).1) :
    visitExchange B (doubledBranching b ∅ K.trivalent) s t
        ((closure b hx hz hd).numbered.start i)
        ((closure b hx hz hd).numbered.exitPoint ((closure b hx hz hd).numbered.start i))
        ((closure b hx hz hd).numbered.start i')
        ((closure b hx hz hd).numbered.exitPoint ((closure b hx hz hd).numbered.start i'))
        (d, false) =
      visitExchange B b s t (x i) (K.exitPoint (x i)) (x i') (K.exitPoint (x i')) d := by
  have key : ∀ i, d = (x i).1 ∨ d = (K.exitPoint (x i)).1 → ∃ y : ClosurePoint x, y.1.2 = false ∧
      y.1.1.1 = d ∧ y.1.1.2.1 = false ∧
      y.1.1 = (if d = (x i).1 then x i else K.exitPoint (x i)) ∧
      (if (d, false) = ((closure b hx hz hd).numbered.start i).1 then
        (closure b hx hz hd).numbered.start i else
        (closure b hx hz hd).numbered.exitPoint ((closure b hx hz hd).numbered.start i)) =
          (closure b hx hz hd).point y := by
    intro i hi
    have h₁ : ((closure b hx hz hd).numbered.start i).1 = ((x i).1, false) := rfl
    by_cases hdx : d = (x i).1
    · exact ⟨(closure b hx hz hd).start i, rfl, hdx.symm, hx i, (if_pos hdx).symm,
        (if_pos (by rw [h₁, hdx])).trans rfl⟩
    · obtain ⟨y, hy, he⟩ := exists_exitPoint_start (b := b) hx hz hd i
      have hy1 : y.1.1 = K.exitPoint (x i) := congrArg Prod.fst hy
      refine ⟨y, congrArg Prod.snd hy, ?_, ?_, hy1.trans (if_neg hdx).symm,
        (if_neg (by rw [h₁]; simpa using hdx)).trans he⟩
      · rw [hy1, hi.resolve_left hdx]
      · rw [hy1, K.exitPoint_side (hx i)]
  obtain ⟨y, hy, hyd, hyc, hyx, he⟩ := key i h
  obtain ⟨y', hy', hyd', hyc', hyx', he'⟩ := key i' h'
  have h₁ : ∀ i, decide ((d, false) = ((closure b hx hz hd).numbered.start i).1) =
      decide (d = (x i).1) := fun i => decide_eq_decide.2 (by
    rw [show ((closure b hx hz hd).numbered.start i).1 = ((x i).1, false) from rfl]
    simp)
  rw [visitExchange, visitExchange, he, he', h₁, h₁]
  refine (pointExchange_closure B hx hz hd s t _ _ hy hy' (hyc.trans hyc'.symm)
    (hyd.trans hyd'.symm)).trans ?_
  rw [hyx, hyx']

end Closure

/-! ### The visits -/

/-- The labels at a dart with a junction in a non-zero entry of the matrix of a visit. -/
theorem labels_of_visitMatrix_ne_zero [DecidableEq V] {B : T.Braiding}
    {x : Γ.SidePoint K.mid K.corner} (hx : x.2.1 = false) (hz : (K.exitPoint x).1 ≠ x.1) {s : M}
    {y' y j' j : Σ a b c, T.V a b c} (h : K.visitMatrix T B b s x (y', j') (y, j) ≠ 0) {d : D}
    {k : Σ a b c, T.V a b c} (hk : passBond x.1 (K.exitPoint x).1 j' j d = some k) :
    k.1 = s ∧ stateLabel Γ b.1 y d = junctionOld (runsAlong Γ b (decide (d = x.1)) d) k ∧
      stateLabel Γ b.1 y' d = junctionNew (runsAlong Γ b (decide (d = x.1)) d) k := by
  have hx' : ∀ _ : Unit, x.2.1 = false := fun _ => hx
  have hz' : ∀ _ : Unit, (K.exitPoint x).1 ≠ x.1 := fun _ => hz
  have : Fintype (ClosurePoint fun _ : Unit => x) := Fintype.ofFinite _
  rw [← visitMatrix_closure (b := b) T B s hx' hz' (fun _ _ _ _ _ => rfl) ()] at h
  obtain ⟨⟨h1, h2, h3⟩, h1', h3', h2'⟩ := FusionTheory.labels_of_visitMatrix_ne_zero
    (doubled_isTrivalent K.trivalent) (PlaquetteSystem.start_mem_loop _ _)
    (PlaquetteSystem.start_mid _ _) h
  have hs : ((closure b hx' hz' fun _ _ _ _ _ => rfl).numbered.start ()).1 = (x.1, false) := rfl
  simp only [entryAlong, exitAlong, dart_exitPoint_start, hs, doubledBranching_front_iff,
    stateLabel_front] at h2 h3 h2' h3'
  rw [passBond] at hk
  split_ifs at hk with hda hdz <;> obtain rfl := Option.some.inj hk
  · subst hda
    exact ⟨h1, by simpa [runsAlong] using h2, by simpa [runsAlong] using h3⟩
  · subst hdz
    exact ⟨h1', by simpa [runsAlong, hz] using h2', by simpa [runsAlong, hz] using h3'⟩

variable [DecidableEq E]

omit [DecidableEq D] in
/-- The exchange at a slot depends on the graph only where both strings are. -/
theorem exchangeSlot_eq_exchangeSlot {D' : Type u} {V' E' F' : Type*} [Fintype D'] [DecidableEq E']
    {Γ' : CombinatorialMapB D' V' E' F'} {S : Finset E} {S' : Finset E'}
    {X : D → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ}
    {X' : D' → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ} {d : D} {d' : D'}
    {y : Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)}
    (h : y.1.isSome → y.2.isSome → Γ.edge d ∈ S ∧ Γ'.edge d' ∈ S' ∧ X d = X' d')
    (z : Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    exchangeSlot Γ S X d y z = exchangeSlot Γ' S' X' d' y z := by
  rcases y with ⟨_ | k, _ | j⟩
  case some.some =>
    obtain ⟨h1, h2, h3⟩ := h rfl rfl
    rcases z with ⟨_ | _, _ | _⟩ <;> simp [exchangeSlot, h1, h2, h3]
  all_goals rfl

/-- The edges of a visit are edges of its curve. -/
theorem edge_mem_loopEdges_of_visit {P : Type*} {L : Γ.PlaquetteSystem P} {p : P}
    {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) {d : D}
    (h : d = x.1 ∨ d = (L.exitPoint x).1) : Γ.edge d ∈ loopEdges Γ L p := by
  rcases h with rfl | rfl
  · exact edge_mem_loopEdges hx hx0
  · rw [← L.edge_nextEntry hx0]
    exact edge_mem_loopEdges (L.nextEntry_mem_loop hx) (L.visitLength_spec hx0).2

variable [DecidableEq V]

/-- **Two strings that visit a vertex exchange there**, by the exchanges on the edges that both
pass. The visits, which start at `x` and `x'`, do not turn back, and they are not the same visit run
through in one or the other direction. -/
theorem sum_visitMatrix_mul_eq_visitExchange [Fintype V] [Fintype E] (B : T.Braiding) (s t : M)
    {x x' : Γ.SidePoint K.mid K.corner} (hx0 : x.2.1 = false) (hx'0 : x'.2.1 = false)
    (hv : Γ.vert x'.1 = Γ.vert x.1) (hz : (K.exitPoint x).1 ≠ x.1)
    (hz' : (K.exitPoint x').1 ≠ x'.1) (hne : x' ≠ x) (hne' : x' ≠ K.exitPoint x)
    (y'' y j' j k' k : Σ a b c, T.V a b c) :
    ∑ y', K.visitMatrix T B b s x (y'', j') (y', j) *
        K.visitMatrix T B b t x' (y', k') (y, k) =
      ∑ k₁', ∑ k₁, ∑ j₁', ∑ j₁,
        (∑ y', K.visitMatrix T B b t x' (y'', k₁') (y', k₁) *
          K.visitMatrix T B b s x (y', j₁') (y, j₁)) *
        ∏ d : {d // Γ.vert d = Γ.vert x.1}, exchangeSlot Γ Finset.univ
          (visitExchange B b s t x (K.exitPoint x) x' (K.exitPoint x')) d.1
          (passBond x'.1 (K.exitPoint x').1 k₁' k₁ d.1, passBond x.1 (K.exitPoint x).1 j₁' j₁ d.1)
          (passBond x.1 (K.exitPoint x).1 j' j d.1, passBond x'.1 (K.exitPoint x').1 k' k d.1) := by
  let X : Bool → Γ.SidePoint K.mid K.corner := fun i => bif i then x' else x
  have hX : ∀ i, (X i).2.1 = false := by rintro (_ | _) <;> assumption
  have hZ : ∀ i, (K.exitPoint (X i)).1 ≠ (X i).1 := by rintro (_ | _) <;> assumption
  have hno : ∀ y, OnVisit x y → OnVisit x' y → False := fun y h h' =>
    ((h.start_of_common hx0 h').eq_or_eq hx'0).elim hne hne'
  have hD : ∀ i j y, OnVisit (X i) y → OnVisit (X j) y → i = j := by
    rintro (_ | _) (_ | _) y h h'
    exacts [rfl, (hno y h h').elim, (hno y h' h).elim, rfl]
  have : Fintype (ClosurePoint X) := Fintype.ofFinite _
  have h := FurtherNotions.WalkerWang.sum_visitMatrix_mul_eq_commonExchange B
    (b := doubledBranching b ∅ K.trivalent) (L := (closure b hX hZ hD).numbered)
    Bool.false_ne_true s t (PlaquetteSystem.start_mem_loop _ false)
    (PlaquetteSystem.start_mid _ false) (PlaquetteSystem.start_mem_loop _ true)
    (PlaquetteSystem.start_mid _ true) (Prod.ext hv rfl) y'' y j' j k' k
  simp only [visitMatrix_closure] at h
  refine h.trans (Finset.sum_congr rfl fun k₁' _ => Finset.sum_congr rfl fun k₁ _ =>
    Finset.sum_congr rfl fun j₁' _ => Finset.sum_congr rfl fun j₁ _ => congrArg _ ?_)
  let e : {d // Γ.vert d = Γ.vert x.1} ≃ {d : D × Bool // (doubled b ∅ K.trivalent).vert d =
      (doubled b ∅ K.trivalent).vert ((closure b hX hZ hD).numbered.start false).1} :=
    ⟨fun d => ⟨(d.1, false), Prod.ext d.2 rfl⟩, fun d => ⟨d.1.1, congrArg Prod.fst d.2⟩,
      fun _ => rfl, fun d => Subtype.ext (Prod.ext rfl (congrArg Prod.snd d.2).symm)⟩
  refine (Fintype.prod_equiv e _ _ fun d => ?_).symm
  simp only [e, Equiv.coe_fn_mk, visitBond_closure]
  refine exchangeSlot_eq_exchangeSlot (fun h1 h2 => ?_) _
  have h1 := dart_eq_of_isSome_passBond h1
  have h2 := dart_eq_of_isSome_passBond h2
  have h1' := dart_closure (b := b) hX hZ hD (i := true) h1
  have h2' := dart_closure (b := b) hX hZ hD (i := false) h2
  refine ⟨Finset.mem_univ _, Finset.mem_inter.2
    ⟨edge_mem_loopEdges_of_visit (PlaquetteSystem.start_mem_loop _ _)
      (PlaquetteSystem.start_mid _ _) h2',
    edge_mem_loopEdges_of_visit (PlaquetteSystem.start_mem_loop _ _)
      (PlaquetteSystem.start_mid _ _) h1'⟩, ?_⟩
  funext y z
  refine Eq.trans ?_ (commonExchange_eq_visitExchange B _ Bool.false_ne_true s t
    (PlaquetteSystem.start_mem_loop _ false) (PlaquetteSystem.start_mid _ false)
    (PlaquetteSystem.start_mem_loop _ true) (PlaquetteSystem.start_mid _ true) h2' h1' y z).symm
  exact congrFun (congrFun
    (visitExchange_closure B hX hZ hD s t (i := false) (i' := true) h2 h1).symm y) z

end FurtherTheorems.WalkerWang
