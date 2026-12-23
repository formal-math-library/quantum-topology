/-
Jacobi diagrams with numbered vertices as diagrams with lists of legs.
-/
import Canon.Jacobi.SkeletonSpace
import Canon.Lemmas.Jacobi.EquivalentClass
import Canon.Lemmas.Jacobi.Fuse
import Canon.Lemmas.FurtherNotions.StuRelations
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Class

/-!
# Jacobi diagrams with numbered vertices and with lists of legs

A diagram on a skeleton may be given by numbered vertices, as `Canon.FiniteType.JacobiDiagram`, or
by finite types of vertices and legs with a list of legs for each component, as
`Jacobi.TangleDiagram`.
The file turns the first into the second and shows that isomorphisms, and the two operations that
enter the relation STU, correspond.

## Main definitions

* `Published.Links.JacobiSpace.tangle`: a diagram with numbered vertices as one with lists of legs.

## Main results

* `Published.Links.JacobiSpace.equivalentAt_tangle_iff`: isomorphic diagrams correspond to
  equivalent ones.
* `Published.Links.JacobiSpace.exists_tangle`: up to names, every diagram with lists of legs has
  numbered vertices.
* `Published.Links.JacobiSpace.iso_swapPoints`, `Published.Links.JacobiSpace.iso_mergePoints`:
  exchanging and merging two neighbouring points of a component.
-/

namespace Published.Links.JacobiSpace

open Canon.FiniteType Canon.FiniteType.JacobiDiagram
open Jacobi (SiteKind skeletonKinds TangleDiagram)

section Lists

variable {α : Type*} {n n' : ℕ}

/-- The powers of the rotation of `n` numbers add to them modulo `n`. -/
theorem val_finRotate_pow (n k : ℕ) (p : Fin n) : ((finRotate n ^ k) p : ℕ) = (p + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt p.2]
  | succ k ih =>
    have := p.neZero
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih]
    simp [← add_assoc]

/-- Two lists of points are in the same order on a component exactly when a renumbering of the
points, a rotation on a circle and the identity on an interval, carries one to the other. -/
theorem sameLegs_iff (b : Bool) {m : Fin n → α} {m' : Fin n' → α} :
    (cond b SiteKind.circle SiteKind.interval).SameLegs ((List.finRange n').map m')
        ((List.finRange n).map m) ↔
      ∃ (h : n = n') (r : ℕ), (b = false → r = 0) ∧
        ∀ p, m p = m' (Fin.cast h ((finRotate n ^ r) p)) := by
  cases b
  · refine ⟨fun h => ?_, ?_⟩
    · have hn : n' = n := by simpa using congrArg List.length h
      subst hn
      refine ⟨rfl, 0, fun _ => rfl, fun p => ?_⟩
      have := List.map_inj_left.1 h p (List.mem_finRange p)
      simpa using this.symm
    · rintro ⟨rfl, r, hr, h⟩
      obtain rfl := hr rfl
      exact List.map_inj_left.2 fun p _ => by simpa using (h p).symm
  · refine ⟨fun ⟨k, h⟩ => ?_, ?_⟩
    · have hn : n' = n := by simpa using congrArg List.length h
      subst hn
      refine ⟨rfl, k, nofun, fun p => ?_⟩
      have := List.getElem_of_eq h.symm (i := p) (by simp)
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_rotate, List.length_map,
        List.length_finRange] at this
      exact this.trans (congrArg m' (Fin.ext (val_finRotate_pow _ _ _).symm))
    · rintro ⟨rfl, r, -, h⟩
      refine ⟨r, List.ext_getElem (by simp) fun i hi hi' => ?_⟩
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_rotate, List.length_map,
        List.length_finRange]
      exact (congrArg m' (Fin.ext (val_finRotate_pow n r ⟨i, by simpa using hi'⟩).symm)).trans
        (h _).symm

end Lists

section Tangle

variable {X : Skeleton} {C : Type*}

/-- The dashed graph of a diagram with numbered vertices. -/
def graph (D : JacobiDiagram X C) :
    Jacobi.Diagram (Fin D.numVertices) ((Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs) where
  pair := D.mate_involutive.toPerm D.mate
  pair_pair := D.mate_mate
  pair_ne := D.mate_ne

/-- Ends joined by a path are at vertices that are linked. -/
theorem linked_of_reach {D : JacobiDiagram X C} {a b : D.Ends} (h : D.Reach a b) :
    (graph D).Linked (Jacobi.Diagram.vertexOf a) (Jacobi.Diagram.vertexOf b) := by
  induction h with
  | refl => exact .refl _ _
  | tail _ h ih =>
    obtain h | ⟨w, i, j, rfl, rfl⟩ := h
    · exact ih.trans (h ▸ (graph D).linked_pair _)
    · exact ih

/-- Ends at linked vertices are joined by a path. -/
theorem reach_of_linked {D : JacobiDiagram X C} {a b : D.Ends}
    (h : (graph D).Linked (Jacobi.Diagram.vertexOf a) (Jacobi.Diagram.vertexOf b)) :
    D.Reach a b := by
  have hv : ∀ {a b : D.Ends}, Jacobi.Diagram.vertexOf a = Jacobi.Diagram.vertexOf b →
      D.Reach a b := by
    rintro (⟨v, i⟩ | a) (⟨w, j⟩ | b) h
    · obtain rfl := Sum.inl.inj h
      exact reach_vertexEnd _ _ _
    · exact nomatch h
    · exact nomatch h
    · obtain rfl := Sum.inr.inj h
      exact .refl
  generalize hc : Jacobi.Diagram.vertexOf b = c at h
  induction h generalizing b with
  | refl => exact hv hc.symm
  | tail _ h ih =>
    obtain ⟨x, hx, hx'⟩ := h
    exact ((ih hx).trans (reach_mate x)).trans (hv (hx'.trans hc.symm))

/-- No component of a diagram is closed exactly when its dashed graph has a leg, or a point on the
skeleton, in each component. -/
theorem legLinked_graph_iff (D : JacobiDiagram X C) :
    (graph D).LegLinked ↔ D.HasNoClosedComponent :=
  forall_congr' fun _ => exists_congr fun _ => ⟨reach_of_linked (a := vertexEnd _ 0) (b := .inr _),
    linked_of_reach⟩

/-- A diagram on a skeleton with numbered vertices as a diagram with lists of legs: each component
of the skeleton has the list of its points. -/
def tangle (D : JacobiDiagram X Empty) (h : D.HasNoClosedComponent) :
    TangleDiagram X.Component where
  V := Fin D.numVertices
  L := (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs
  graph := graph D
  legs x := (List.finRange (D.numPoints x)).map fun p => .inl ⟨x, p⟩
  legs_nodup x := (List.nodup_finRange _).map fun p q h => by simpa using h
  legs_disjoint x y hxy := by
    intro l hl hl'
    simp only [List.mem_map, List.mem_finRange, true_and] at hl hl'
    obtain ⟨p, rfl⟩ := hl
    obtain ⟨q, hq⟩ := hl'
    exact hxy (congrArg Sigma.fst (Sum.inl.inj hq)).symm
  legs_cover l := by
    obtain ⟨x, p⟩ | j := l
    · exact ⟨x, List.mem_map.2 ⟨p, List.mem_finRange p, rfl⟩⟩
    · exact (D.colour j).elim
  linked_leg := (legLinked_graph_iff D).2 h

/-- Two diagrams are isomorphic exactly when the diagrams with lists of legs are equivalent. -/
theorem equivalentAt_tangle_iff {D D' : JacobiDiagram X Empty} (h : D.HasNoClosedComponent)
    (h' : D'.HasNoClosedComponent) :
    TangleDiagram.EquivalentAt (skeletonKinds Sum.isLeft) (tangle D h) (tangle D' h') ↔
      Nonempty (D.Iso D') := by
  constructor
  · rintro ⟨f, g, r, hfg, hl⟩
    have key (x : X.Component) := (sameLegs_iff x.isLeft).1
      ((hl x).trans (.of_eq _ (List.map_map ..)))
    choose hk k hk' hg using key
    exact ⟨{
      vertexEquiv := f
      rotation := r
      numPoints_eq := funext hk
      pointPerm x := finRotate _ ^ k x
      isRenumbering := ⟨fun c => ⟨_, rfl⟩, fun c =>
        congrArg (finRotate _ ^ ·) (hk' (.inr c) rfl)⟩
      legEquiv := @Equiv.equivOfIsEmpty _ _ ⟨fun j => (D.colour j).elim⟩
        ⟨fun j => (D'.colour j).elim⟩
      colour_comp j := (D.colour j).elim
      mate_comm a := by
        have e (a : D.Ends) : relabelEnd f r (funext hk) (fun x => finRotate _ ^ k x)
            (@Equiv.equivOfIsEmpty _ _ ⟨fun j => (D.colour j).elim⟩
              ⟨fun j => (D'.colour j).elim⟩) a = Sum.map (fun p => (f p.1, p.2 + r p.1)) g a := by
          obtain ⟨w, i⟩ | ⟨x, p⟩ | j := a
          · rfl
          · exact congrArg Sum.inr (hg x p).symm
          · exact (D.colour j).elim
        exact (e _).trans ((hfg a).symm.trans (congrArg D'.mate (e a)).symm) }⟩
  · rintro ⟨e⟩
    refine ⟨e.vertexEquiv, .ofBijective _ (Sum.map_bijective.1 e.endMap_bijective).2, e.rotation,
      fun x => (e.mate_comm x).symm, fun x => ?_⟩
    refine .trans ((sameLegs_iff x.isLeft).2 ?_) (.of_eq _ (List.map_map ..).symm)
    obtain c | c := x
    · obtain ⟨r, hr⟩ := e.isRenumbering.1 c
      exact ⟨congrFun e.numPoints_eq _, r, nofun, fun p => by rw [← hr]; rfl⟩
    · exact ⟨congrFun e.numPoints_eq _, 0, fun _ => rfl, fun p => by
        rw [pow_zero, ← e.isRenumbering.2 c]; rfl⟩

/-- Every diagram with lists of legs is one with numbered vertices, up to the names of the vertices
and of the legs. -/
theorem exists_tangle (T : TangleDiagram X.Component) :
    ∃ (D : JacobiDiagram X Empty) (h : D.HasNoClosedComponent) (f : (tangle D h).V ≃ T.V)
      (g : (tangle D h).L ≃ T.L),
      T.graph = (tangle D h).graph.map (TangleDiagram.halfEdgeEquiv f g) ∧
        ∀ x, T.legs x = ((tangle D h).legs x).map g := by
  have hbij : Function.Bijective fun q : Σ x, Fin (T.legs x).length => (T.legs q.1)[q.2] := by
    refine ⟨?_, fun l => ?_⟩
    · rintro ⟨x, p⟩ ⟨y, q⟩ h
      have hxy : x = y := by_contra fun hxy =>
        T.legs_disjoint x y hxy (List.getElem_mem p.2)
          (Eq.subst (motive := (· ∈ T.legs y)) h.symm (List.getElem_mem q.2))
      subst hxy
      exact congrArg (Sigma.mk x) (Fin.ext ((T.legs_nodup x).getElem_inj_iff.1 h))
    · obtain ⟨x, hx⟩ := T.legs_cover l
      obtain ⟨p, hp, h⟩ := List.getElem_of_mem hx
      exact ⟨⟨x, p, hp⟩, h⟩
  let f : Fin (Fintype.card T.V) ≃ T.V := (Fintype.equivFin T.V).symm
  let g : (Σ x, Fin (T.legs x).length) ⊕ Fin 0 ≃ T.L :=
    (Equiv.sumEmpty _ _).trans (.ofBijective _ hbij)
  let e := TangleDiagram.halfEdgeEquiv f g
  let D : JacobiDiagram X Empty :=
    { numVertices := Fintype.card T.V
      numPoints := fun x => (T.legs x).length
      numLegs := 0
      colour := Fin.elim0
      mate := fun a => e.symm (T.graph.pair (e a))
      mate_involutive := fun a => by simp
      mate_ne := fun a h => T.graph.pair_ne (e a) (e.symm_apply_eq.1 h) }
  have hD : (graph D).LegLinked := by
    have h := Jacobi.Diagram.LegLinked.map_equiv (G := T.graph) T.linked_leg f.symm g.symm
    exact h
  refine ⟨D, (legLinked_graph_iff D).1 hD, f, g, Jacobi.Diagram.ext fun a => ?_, fun x => ?_⟩
  · change T.graph.pair a = e (e.symm (T.graph.pair (e (e.symm a))))
    rw [e.apply_symm_apply, e.apply_symm_apply]
  · refine Eq.trans ?_ (List.map_map (g := g) (f := fun p => .inl ⟨x, p⟩)).symm
    exact (List.map_get_finRange _).symm

/-- The leg at the point number `p` of the component `x`. -/
def legAt (D : JacobiDiagram X Empty) (h : D.HasNoClosedComponent) (x : X.Component)
    (p : Fin (D.numPoints x)) : (tangle D h).L :=
  .inl ⟨x, p⟩

/-- Exchanging two neighbouring points of a component is exchanging two legs. -/
theorem iso_swapPoints (κ : X.Component → SiteKind) {D : JacobiDiagram X Empty}
    (h : D.HasNoClosedComponent) {x : X.Component} {p : ℕ} (hp : p + 1 < D.numPoints x)
    (h' : (D.swapPoints x p hp).HasNoClosedComponent) :
    TangleDiagram.Iso κ ((tangle D h).permLegs
      (Equiv.swap (legAt D h x ⟨p, by omega⟩) (legAt D h x ⟨p + 1, hp⟩)))
      (tangle (D.swapPoints x p hp) h') := by
  let σ : Equiv.Perm (tangle D h).L :=
    Equiv.swap (legAt D h x ⟨p, by omega⟩) (legAt D h x ⟨p + 1, hp⟩)
  refine .of_pair (Equiv.refl _) σ (fun a => ?_) fun y => .of_eq _ ?_
  · have e : ∀ a : D.Ends, TangleDiagram.halfEdgeEquiv (Equiv.refl (tangle D h).V) σ a =
        Equiv.swap (pointEnd x ⟨p, by omega⟩) (pointEnd x ⟨p + 1, hp⟩) a := by
      rintro (⟨w, i⟩ | l)
      · exact (Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr).symm
      · exact (Sum.inr_injective.swap_apply _ _ l).symm
    exact (congrArg (D.swapPoints x p hp).mate (e a)).trans
      ((rewire_mate D _ a).trans (e (D.mate a)).symm)
  · change _ = List.map σ (List.map σ _)
    rw [List.map_map]
    exact (List.map_id _).symm.trans (List.map_congr_left fun l _ =>
      (Equiv.swap_apply_self _ _ l).symm)

theorem legAt_ne (D : JacobiDiagram X Empty) (h : D.HasNoClosedComponent) {x : X.Component} {p : ℕ}
    (hp : p + 1 < D.numPoints x) :
    legAt D h x ⟨p, by omega⟩ ≠ legAt D h x ⟨p + 1, hp⟩ :=
  fun e => absurd (Sum.inl.inj e) (by simp)

/-- Two neighbouring points of a component are two legs that follow each other in its list. -/
theorem exists_legs_eq {D : JacobiDiagram X Empty} (h : D.HasNoClosedComponent) {x : X.Component}
    {p : ℕ} (hp : p + 1 < D.numPoints x) : ∃ l₁ l₂, (tangle D h).legs x =
      l₁ ++ legAt D h x ⟨p, by omega⟩ :: legAt D h x ⟨p + 1, hp⟩ :: l₂ := by
  have hl : ((tangle D h).legs x).length = D.numPoints x :=
    (List.length_map _).trans List.length_finRange
  refine ⟨((tangle D h).legs x).take p, ((tangle D h).legs x).drop (p + 1 + 1),
    (List.take_append_drop p _).symm.trans (congrArg _ ?_)⟩
  rw [List.drop_eq_getElem_cons (hl ▸ by omega), List.drop_eq_getElem_cons (hl ▸ hp)]
  simp [tangle, legAt]

/-- When two neighbouring points are merged, the points of the component after them move down by
one. -/
theorem mergeEnd_fuseEquiv_symm {D : JacobiDiagram X Empty} (h : D.HasNoClosedComponent)
    {x : X.Component} {p : ℕ} (hp : p + 1 < D.numPoints x) (y : X.Component)
    (j : Fin (D.numPoints y)) (hj : legAt D h y j ≠ legAt D h x ⟨p + 1, hp⟩) :
    ∃ q, D.mergeEnd x p hp ((Jacobi.Diagram.fuseEquiv _ _ (legAt_ne D h hp)).symm
      (.inr ⟨legAt D h y j, hj⟩)) = pointEnd y q ∧
        (q : ℕ) = if y = x ∧ p + 1 < j then (j : ℕ) - 1 else j := by
  have key {n : ℕ} (hn : n < D.numPoints x) (hne : legAt D h y j ≠ legAt D h x ⟨n, hn⟩) :
      ¬(y = x ∧ (j : ℕ) = n) := by
    rintro ⟨rfl, rfl⟩
    exact hne rfl
  by_cases hp' : legAt D h y j = legAt D h x ⟨p, by omega⟩
  · obtain ⟨rfl, hj'⟩ := Sigma.mk.inj (Sum.inl.inj hp')
    obtain rfl := eq_of_heq hj'
    exact ⟨_, congrArg (D.mergeEnd y p hp) (if_pos rfl), by simp⟩
  · exact ⟨_, (congrArg (D.mergeEnd x p hp) (if_neg hp')).trans
      ((dif_neg (key _ hp')).trans (dif_neg (key _ hj))), rfl⟩

/-- The position of a leg on its component. -/
def position {ι : Type*} {k : ι → ℕ} {l : ℕ} : (Σ y, Fin (k y)) ⊕ Fin l → ℕ :=
  Sum.elim (fun q => q.2) fun _ => 0

/-- Two lists of legs in the order of the positions agree if they have the same members. -/
theorem legs_eq_map {S : Type} {T T' : TangleDiagram S} (g : T.L ≃ T'.L) (t : T'.L → ℕ)
    (h : ∀ s, (T.legs s).Pairwise fun a b => t (g a) < t (g b))
    (h' : ∀ s, (T'.legs s).Pairwise fun a b => t a < t b)
    (hg : ∀ s, ∀ a ∈ T.legs s, g a ∈ T'.legs s) (s : S) : T'.legs s = (T.legs s).map g := by
  refine List.Perm.eq_of_pairwise (le := fun a b => t a < t b)
    (fun a b _ _ hab hba => absurd (hab.trans hba) (lt_irrefl _)) (h' s) (List.pairwise_map.2 (h s))
    ((List.perm_ext_iff_of_nodup (T'.legs_nodup s) ((T.legs_nodup s).map g.injective)).2
      fun a => ⟨fun ha => ?_, fun ha => ?_⟩)
  · obtain ⟨b, rfl⟩ := g.surjective a
    obtain ⟨s', hb⟩ := T.legs_cover b
    have : s = s' := by_contra fun hs => T'.legs_disjoint s s' hs ha (hg s' b hb)
    exact List.mem_map_of_mem (this ▸ hb)
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact hg s b hb

/-- Merging two neighbouring points of a component is merging two legs. -/
theorem iso_mergePoints (κ : X.Component → SiteKind) {D : JacobiDiagram X Empty}
    (h : D.HasNoClosedComponent) {x : X.Component} {p : ℕ} (hp : p + 1 < D.numPoints x)
    (h' : (D.mergePoints x p hp).HasNoClosedComponent) :
    TangleDiagram.Iso κ ((tangle D h).fuse _ _ (legAt_ne D h hp))
      (tangle (D.mergePoints x p hp) h') := by
  let φ := Jacobi.Diagram.fuseEquiv (V := (tangle D h).V) _ _ (legAt_ne D h hp)
  have key (l : {l : (tangle D h).L // l ≠ legAt D h x ⟨p + 1, hp⟩}) :
      ∃ l' : (tangle (D.mergePoints x p hp) h').L,
        D.mergeEnd x p hp (φ.symm (.inr l)) = .inr l' := by
    obtain ⟨⟨y, j⟩ | j, hl⟩ := l
    · obtain ⟨q, hq, -⟩ := mergeEnd_fuseEquiv_symm h hp y j hl
      exact ⟨_, hq⟩
    · exact (D.colour j).elim
  choose g hg using key
  let f : Option (Fin D.numVertices) ≃ Fin (D.numVertices + 1) := finSuccEquivLast.symm
  have hM (a) : D.mergeEnd x p hp (φ.symm a) = Sum.map (Prod.map f id) g a := by
    obtain ⟨_ | v, i⟩ | l := a
    · fin_cases i
      · rfl
      · exact (dif_neg (by simp)).trans (dif_pos ⟨rfl, rfl⟩)
      · exact dif_pos ⟨rfl, rfl⟩
    · exact congrArg (fun w => (vertexEnd w i : (D.mergePoints x p hp).Ends))
        (finSuccEquivLast_symm_some v).symm
    · exact hg l
  have hgb : Function.Bijective g := by
    have hb := (D.mergeEnd_bijective x p hp).comp φ.symm.bijective
    rw [show D.mergeEnd x p hp ∘ φ.symm = Sum.map (Prod.map f id) g from funext hM] at hb
    exact (Sum.map_bijective.1 hb).2
  have e (a) : Sum.map (Prod.map f id) g (φ a) = D.mergeEnd x p hp a :=
    (hM _).symm.trans (congrArg _ (φ.symm_apply_apply a))
  refine .of_fuse _ _ f (.ofBijective g hgb) (fun a => ?_) ?_ fun y => .of_eq _ ?_
  · exact (congrArg _ (e (.inl a))).trans ((D.mate_mergePoints x p hp (.inl a)).trans
      (e (.inl (D.mate a))).symm)
  · exact (D.mate_mergePoints x p hp (.inr 0)).trans
      ((congrArg _ (if_pos rfl).symm).trans (hg ⟨_, legAt_ne D h hp⟩))
  · have hg' {y} {j : Fin (D.numPoints y)} {a}
        (ha : (if hj : legAt D h y j ≠ legAt D h x ⟨p + 1, hp⟩ then
          some (⟨legAt D h y j, hj⟩ : {l // l ≠ _}) else none) = some a) :
        ∃ q, g a = .inl ⟨y, q⟩ ∧ (q : ℕ) = (if y = x ∧ p + 1 < j then (j : ℕ) - 1 else j) ∧
          ¬(y = x ∧ (j : ℕ) = p + 1) := by
      obtain ⟨hj, hja⟩ := Option.dite_none_right_eq_some.1 ha
      obtain rfl := Option.some.inj hja
      obtain ⟨q, hq, hq'⟩ := mergeEnd_fuseEquiv_symm h hp y j hj
      refine ⟨q, Sum.inr.inj ((hg _).symm.trans hq), hq', ?_⟩
      rintro ⟨rfl, hj'⟩
      exact hj (congrArg (legAt D h y) (Fin.ext hj'))
    refine legs_eq_map (T := (tangle D h).fuse _ _ (legAt_ne D h hp))
      (T' := tangle (D.mergePoints x p hp) h') (.ofBijective g hgb) position (fun s => ?_)
      (fun s => List.pairwise_map.2 (List.pairwise_lt_finRange _)) (fun s a ha => ?_) y
    · refine List.pairwise_filterMap.2 (List.pairwise_map.2
        ((List.pairwise_lt_finRange _).imp fun {i j} hij a ha b hb => ?_))
      obtain ⟨q, hq, hq', hi⟩ := hg' ha
      obtain ⟨r, hr, hr', hj⟩ := hg' hb
      change position (g a) < position (g b)
      rw [hq, hr]
      change (q : ℕ) < r
      rw [hq', hr']
      have hij' : (i : ℕ) < j := hij
      by_cases hs : s = x
      · simp only [hs, true_and] at hi hj ⊢
        split_ifs <;> omega
      · simpa only [hs, false_and, if_false] using hij'
    · obtain ⟨l, hl, ha⟩ := List.mem_filterMap.1 ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl
      obtain ⟨q, hq, -⟩ := hg' ha
      exact List.mem_map.2 ⟨q, List.mem_finRange q, hq.symm⟩

end Tangle

end Published.Links.JacobiSpace
