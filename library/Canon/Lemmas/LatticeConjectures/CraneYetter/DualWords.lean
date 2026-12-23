/-
The words of the selected curves at the two vertices of a tetrahedron.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualCurves
import Canon.Lemmas.LatticeConjectures.CraneYetter.NetEntry
import Canon.Lemmas.LatticeConjectures.PlaquetteCurves.OfSystem
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFamily

/-!
# The words of the selected curves at the vertices of the dual cellulation

At the two vertices of a tetrahedron the words of the nets of selected curves are lists of the
tables of `DualGraphTables`: a selection that depends only on the edge of the tetrahedron to
which a point belongs filters them. The directions of the points are those of the tables up to
one sign for each curve.

## Main results

* `LatticeConjectures.DualCellulation.Gluing.bundleWord_root`, `bundleWord_firstLeg`,
  `bundleWord_secondLeg`, `cornerWord_middle`, `cornerWord_outer`: the six
  parts of the word of a vertex.
* `LatticeConjectures.DualCellulation.Gluing.plaquetteEdge_pointCurve`: the plaquette through a
  point.
* `LatticeConjectures.DualCellulation.Gluing.exists_isExit_eq`: the directions.
-/

namespace LatticeConjectures.DualCellulation

open CombinatorialMapB Equiv Modular

universe u v w

/-- The points of one side in a sheet, by increasing (`up`) or decreasing number. -/
def localSide (k : Fin 3) (c top up : Bool) : List LocalPoint :=
  let l := (List.finRange (sideCount k c top)).map fun i => (⟨k, c, top, i⟩ : LocalPoint)
  bif up then l else l.reverse

/-- The dart of the first leg at the upper (`s = true`) or lower vertex. -/
def firstDart (s : Bool) : Fin 3 :=
  bif s then 2 else 1

/-- The dart of the second leg at the upper or lower vertex. -/
def secondDart (s : Bool) : Fin 3 :=
  bif s then 1 else 2

/-- Whether a curve of reference leaves the hexagon at a point. -/
def localExit (s : Bool) : LocalPoint → Bool
  | ⟨_, true, top, _⟩ => top != s
  | ⟨k, false, _, i⟩ =>
    if k = 0 then decide (i.val % 2 = 1) != s else decide (i.val % 2 = 1) == s

/-- The two ends of a chord have opposite directions. -/
theorem localExit_localChord : ∀ pos s y, localExit s (localChord pos y) = !localExit s y := by
  decide

noncomputable section

namespace Gluing

variable {Tet : Type u} {Tri : Type v} {Q : Type w} (G : Gluing Tet Tri Q)

section Local

variable [Finite Tet]

/-- Across a corner a point changes its sheet. -/
theorem joinPoint_localPoint_corner (σ : Tet) (s top : Bool) (k : Fin 3)
    (i : Fin (sideCount k true top)) :
    joinPoint (G.localPoint σ s ⟨k, true, top, i⟩) = G.localPoint σ s ⟨k, true, !top, i⟩ :=
  rfl

/-- Across an edge or a corner the direction of reference is reversed. -/
theorem localExit_joinPoint : ∀ x : G.Point,
    localExit (joinPoint x).1.1.2 (G.pointEquiv (joinPoint x)).2 =
      !localExit x.1.1.2 (G.pointEquiv x).2
  | ⟨⟨⟨σ, s⟩, k⟩, true, top, i⟩ => by
    cases top <;> cases s <;> rfl
  | ⟨⟨⟨σ, s⟩, k⟩, false, top, i⟩ => by
    have hi : (i : ℕ) < sideCount k false top := lt_of_lt_of_eq i.isLt (G.sidePoints_eq _ _ _)
    have hd := G.dartEquiv_flipPerm ((σ, s), k)
    have hrev : (i.rev : ℕ) = sideCount k false top - ((i : ℕ) + 1) :=
      (Fin.val_rev i).trans (congrArg (fun n => n - ((i : ℕ) + 1)) (G.sidePoints_eq _ _ _))
    rcases hd' : G.flipPerm ((σ, s), k) with ⟨⟨σ', s'⟩, k'⟩
    rw [hd'] at hd
    change localExit (G.flipPerm ((σ, s), k)).1.2
        ⟨(G.flipPerm ((σ, s), k)).2, false, top, ⟨i.rev, _⟩⟩ =
      !localExit s ⟨k, false, top, ⟨i, hi⟩⟩
    have e1 : (G.flipPerm ((σ, s), k)).1.2 = s' := by rw [hd']
    have e2 : (G.flipPerm ((σ, s), k)).2 = k' := by rw [hd']
    simp only [localExit, e1, e2]
    have hkey : (k' = 0 ↔ k = 0) ∧ s' = !s := by
      by_cases hk : k = 0 <;> by_cases hk' : k' = 0
      · subst hk hk'
        simp only [G.dartEquiv_inner, Bool.not_not, Prod.mk.injEq, Sum.inl.injEq,
          Bool.not_eq_eq_eq_not] at hd
        exact ⟨Iff.rfl, hd.2⟩
      · subst hk
        simp [G.dartEquiv_inner, G.dartEquiv_leg σ' s' hk'] at hd
      · subst hk'
        simp [G.dartEquiv_inner, G.dartEquiv_leg σ s hk] at hd
      · simp only [G.dartEquiv_leg σ' s' hk', G.dartEquiv_leg σ s hk, Prod.mk.injEq,
          Sum.inr.injEq] at hd
        exact ⟨iff_of_false hk' hk, hd.2⟩
    obtain ⟨hk, rfl⟩ := hkey
    simp only [hk, hrev]
    by_cases h0 : k = 0
    · subst h0
      cases top <;> cases s <;> simp [sideCount] at hi ⊢ <;> omega
    · cases top <;> simp [sideCount, h0] at hi ⊢
      cases s <;> simp <;> omega

/-- The first dart of a vertex leaves it at the lower one, the other two at the upper one. -/
theorem dualDir_edge_eq_iff (σ : Tet) (s : Bool) (k : Fin 3) :
    G.dualDir (G.dualMap.edge ((σ, s), k)) = ((σ, s), k) ↔ ((k = 0) ↔ (s = false)) := by
  rw [G.dualDir_eq_iff]
  by_cases hk : k = 0
  · subst hk
    rw [G.dartEquiv_inner]
    simp
  · rw [G.dartEquiv_leg σ s hk]
    simp [hk]

/-- The inner edge leaves the lower vertex. -/
theorem dualDir_inner_iff (σ : Tet) (s : Bool) :
    G.dualDir (G.dualMap.edge ((σ, s), 0)) = ((σ, s), 0) ↔ (!s) = true := by
  rw [G.dualDir_edge_eq_iff]
  cases s <;> simp

end Local

variable [Fintype Tet] [DecidableEq Tet]

omit [DecidableEq Tet] in
/-- The inner edge is the root at both vertices. -/
theorem isRoot_inner (σ : Tet) (s : Bool) : G.dualMap.IsRoot G.dualDir ((σ, s), 0) := by
  have h : ∀ k, G.dualMap.rot ((σ, s), k) = ((σ, s), k + 1) := fun k => rfl
  unfold CombinatorialMapB.IsRoot
  rw [h, h, Ne, Ne, G.dualDir_edge_eq_iff, G.dualDir_edge_eq_iff, G.dualDir_edge_eq_iff]
  exact (by decide : ∀ s : Bool,
    (((0 : Fin 3) = 0 ↔ s = false) ↔ ¬((0 : Fin 3) + 1 = 0 ↔ s = false)) ∧
      (((0 : Fin 3) = 0 ↔ s = false) ↔ ¬((0 : Fin 3) + 1 + 1 = 0 ↔ s = false))) s

/-! ### The plaquette through a point -/

/-- The plaquette through a point is dual to the edge of the point. -/
theorem plaquetteEdge_pointCurve (x : G.Point) :
    G.plaquetteEdge (pointCurve (ofSystem G.dualSystem) x) = G.pointLabel x := by
  have key : ∀ y : G.Point, EntersAt G.chordPerm joinPoint G.dualSystem.start
      (pointCurve (ofSystem G.dualSystem) x) y →
      G.plaquetteEdge (pointCurve (ofSystem G.dualSystem) x) = G.pointLabel y := by
    rintro y ⟨n, rfl⟩
    exact (G.pointLabel_iterate_start _ n).symm
  rcases entersAt_pointCurve (L := ofSystem G.dualSystem) x with h | h
  · exact key x h
  · exact (key _ h).trans (G.pointLabel_chordPerm x)

/-! ### The sides as lists of the tables -/

/-- A side at a vertex is the side of the table. -/
theorem sideWord_eq (σ : Tet) (s : Bool) (k : Fin 3) (c top up : Bool) :
    sideWord (ofSystem G.dualSystem) ((σ, s), k) c top up =
      (localSide k c top up).map (G.localPoint σ s) := by
  have h : (List.finRange (G.dualMap.sidePoints edgeCount cornerCount ((σ, s), k) c top)).map
      (fun i => (⟨((σ, s), k), c, top, i⟩ : G.Point)) =
      ((List.finRange (sideCount k c top)).map fun i => (⟨k, c, top, i⟩ : LocalPoint)).map
        (G.localPoint σ s) := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange]
      exact G.sidePoints_eq _ _ _
    · intro j h₁ h₂
      simp only [List.getElem_map, List.getElem_finRange]
      rfl
  cases up
  · simp only [sideWord, localSide, cond_false, List.map_reverse]
    exact congrArg List.reverse h
  · simp only [sideWord, localSide, cond_true]
    exact h

variable {act : G.Plaquette → Bool} {σ : Tet} {s : Bool} {sel : LocalPoint → Bool}
  (hact : ∀ y, act (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y)) = sel y)

include hact

/-- Selection filters the lists of the tables. -/
theorem selectPoints_map_localPoint (l : List LocalPoint) :
    selectPoints (ofSystem G.dualSystem) act (l.map (G.localPoint σ s)) =
      (l.filter sel).map (G.localPoint σ s) := by
  rw [selectPoints]
  exact (List.filter_map (f := G.localPoint σ s) (p := fun x : G.Point =>
    act (pointCurve (ofSystem G.dualSystem) x)) (l := l)).trans
      (congrArg _ (List.filter_congr fun y _ => hact y))

/-- The strings on an edge at a vertex, seen from its end or from across it. -/
theorem bundleWord_dart (k : Fin 3) (top : Bool) :
    bundleWord (ofSystem G.dualSystem) act G.dualDir (G.dualMap.edge ((σ, s), k)) top =
      ((localSide k false top (decide (k = 0) == s)).filter sel).map
        ((bif decide (k = 0) == s then joinPoint else id) ∘ G.localPoint σ s) := by
  by_cases h : G.dualDir (G.dualMap.edge ((σ, s), k)) = ((σ, s), k)
  · have hb : (decide (k = 0) == s) = false := by
      exact (by decide : ∀ (s : Bool) (k : Fin 3), ((k = 0) ↔ (s = false)) →
        (decide (k = 0) == s) = false) s k ((G.dualDir_edge_eq_iff σ s k).1 h)
    rw [hb, cond_false, Function.id_comp, bundleWord, edgeWord, h, G.sideWord_eq]
    exact G.selectPoints_map_localPoint hact _
  · have hb : (decide (k = 0) == s) = true := by
      exact (by decide : ∀ (s : Bool) (k : Fin 3), ¬((k = 0) ↔ (s = false)) →
        (decide (k = 0) == s) = true) s k (mt (G.dualDir_edge_eq_iff σ s k).2 h)
    have hflip : G.dualMap.flip (G.dualDir (G.dualMap.edge ((σ, s), k))) = ((σ, s), k) :=
      ((((G.dualMap.edge_eq_iff _ _).1 (G.dualDir_isBranching.1 _)).resolve_left
        (Ne.symm h))).symm
    have e := congrArg (List.map joinPoint)
      (map_joinPoint_edgeWord (L := ofSystem G.dualSystem) G.dualDir
        (G.dualMap.edge ((σ, s), k)) top)
    rw [map_joinPoint_map_joinPoint, hflip, G.sideWord_eq] at e
    rw [hb, cond_true, bundleWord, e]
    exact (selectPoints_map_joinPoint (L := ofSystem G.dualSystem) (act := act) _).trans
      ((congrArg (List.map joinPoint) (G.selectPoints_map_localPoint hact _)).trans List.map_map)

/-- The strings on the inner edge. -/
theorem bundleWord_root (top : Bool) :
    bundleWord (ofSystem G.dualSystem) act G.dualDir (G.dualMap.edge ((σ, s), 0)) top =
      ((localSide 0 false top s).filter sel).map
        ((bif s then joinPoint else id) ∘ G.localPoint σ s) := by
  have h : (decide ((0 : Fin 3) = 0) == s) = s := by simp
  have := G.bundleWord_dart hact 0 top
  rwa [h] at this

/-- The strings on the first leg. -/
theorem bundleWord_firstLeg (top : Bool) :
    bundleWord (ofSystem G.dualSystem) act G.dualDir
        (G.dualMap.edge (G.dualMap.firstLeg G.dualDir ((σ, s), 0))) top =
      ((localSide (firstDart s) false top (!s)).filter sel).map
        ((bif !s then joinPoint else id) ∘ G.localPoint σ s) := by
  have h : (decide (firstDart s = 0) == s) = !s := by cases s <;> decide
  have := G.bundleWord_dart hact (firstDart s) top
  rw [show G.dualMap.firstLeg G.dualDir ((σ, s), 0) = ((σ, s), firstDart s) from
    (G.legs_root σ s).1]
  rwa [h] at this

/-- The strings on the second leg. -/
theorem bundleWord_secondLeg (top : Bool) :
    bundleWord (ofSystem G.dualSystem) act G.dualDir
        (G.dualMap.edge (G.dualMap.secondLeg G.dualDir ((σ, s), 0))) top =
      ((localSide (secondDart s) false top (!s)).filter sel).map
        ((bif !s then joinPoint else id) ∘ G.localPoint σ s) := by
  have h : (decide (secondDart s = 0) == s) = !s := by cases s <;> decide
  have := G.bundleWord_dart hact (secondDart s) top
  rw [show G.dualMap.secondLeg G.dualDir ((σ, s), 0) = ((σ, s), secondDart s) from
    (G.legs_root σ s).2]
  rwa [h] at this

/-- The points on the corner between the legs. -/
theorem cornerWord_middle :
    cornerWord (ofSystem G.dualSystem) act ((σ, s), 0) (!s) 1 =
      ((localSide 1 true (!s) (!s)).filter sel).map (G.localPoint σ s) := by
  have h : wordCorner G.dualMap ((σ, s), 0) (!s) 1 = ((σ, s), 1) := by cases s <;> rfl
  rw [cornerWord, h, G.sideWord_eq]
  exact G.selectPoints_map_localPoint hact _

omit hact

/-- The other two corners are empty. -/
theorem cornerWord_outer {i : Fin 3} (hi : i ≠ 1) :
    cornerWord (ofSystem G.dualSystem) act ((σ, s), 0) (!s) i = [] := by
  obtain ⟨k, hk, h⟩ : ∃ k : Fin 3, k ≠ 1 ∧
      wordCorner G.dualMap ((σ, s), 0) (!s) i = ((σ, s), k) := by
    fin_cases i <;> cases s <;> first
      | exact absurd rfl hi
      | exact ⟨0, by decide, rfl⟩
      | exact ⟨2, by decide, rfl⟩
  have h0 : localSide k true (!s) (!s) = [] :=
    (by decide : ∀ (s : Bool) (k : Fin 3), k ≠ 1 → localSide k true (!s) (!s) = []) s k hk
  rw [cornerWord, h, G.sideWord_eq, h0]
  rfl

/-! ### Directions -/

/-- **The directions of the points.** Up to one sign for each curve they are those of the
tables. -/
theorem exists_isExit_eq : ∃ δ : G.Plaquette → Bool, ∀ (σ : Tet) (s : Bool) (y : LocalPoint),
    isExit (ofSystem G.dualSystem) (G.localPoint σ s y) =
      (δ (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y)) != localExit s y) := by
  let L := ofSystem G.dualSystem
  let h : G.Point → Bool := fun x => isExit L x != localExit x.1.1.2 (G.pointEquiv x).2
  have hbool : ∀ a b : Bool, ((!a) != !b) = (a != b) := by decide
  have hchord : ∀ x, h (G.chordPerm x) = h x := fun x => by
    have e₂ : localExit (G.chordPerm x).1.1.2 (G.pointEquiv (G.chordPerm x)).2 =
        !localExit x.1.1.2 (G.pointEquiv x).2 := by
      rw [G.pointEquiv_chordPerm, G.chordPerm_vert, localExit_localChord]
    exact (congrArg₂ (· != ·) (congrArg Prod.snd (Modular.pointLabel_chord (L := L) id x))
      e₂).trans (hbool _ _)
  have hjoin : ∀ x : G.Point, h (joinPoint x) = h x := fun x =>
    (congrArg₂ (· != ·) (congrArg Prod.snd (Modular.pointLabel_joinPoint (L := L) id x))
      (G.localExit_joinPoint x)).trans (hbool _ _)
  have key : ∀ p n, h (G.nextPerm^[n] (G.dualSystem.start p)) = h (G.dualSystem.start p) := by
    intro p n
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (congrArg h (Function.iterate_succ_apply' G.nextPerm n _)).trans
        ((hjoin _).trans ((hchord _).trans ih))
  refine ⟨fun p => h (G.dualSystem.start p), fun σ s y => ?_⟩
  have hh : h (G.localPoint σ s y) =
      h (G.dualSystem.start (pointCurve L (G.localPoint σ s y))) := by
    rcases entersAt_pointCurve (L := L) (G.localPoint σ s y) with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact (congrArg h hn.symm).trans (key _ n)
    · exact ((hchord _).symm.trans (congrArg h hn.symm)).trans (key _ n)
  have hy : localExit (G.localPoint σ s y).1.1.2 (G.pointEquiv (G.localPoint σ s y)).2 =
      localExit s y := by
    rw [localPoint, Equiv.apply_symm_apply]
    rfl
  refine Eq.trans ?_ (congrArg (· != localExit s y) hh)
  refine Eq.trans ?_ (congrArg
    (fun b => (isExit L (G.localPoint σ s y) != b) != localExit s y) hy.symm)
  exact ((by decide : ∀ a b : Bool, ((a != b) != b) = a) _ _).symm

end Gluing

end

end LatticeConjectures.DualCellulation
