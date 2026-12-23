import Canon.CombinatorialMap.Branching
import Canon.Lemmas.CombinatorialMap.PlaquetteSystem
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualGraphTables
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The cellulation dual to glued tetrahedra

Tetrahedra with ordered vertices and signs are glued so that every triangle goes out of one
tetrahedron and into one. The dual graph has two trivalent vertices for each tetrahedron, joined
by an inner edge, and an edge for each triangle; its rotation is given by the tables of
`DualGraphTables`. The boundaries of the cells dual to the edges are a plaquette system on it.

## Main definitions

* `LatticeConjectures.DualCellulation.Gluing`: the glued tetrahedra.
* `LatticeConjectures.DualCellulation.Gluing.dualMap`, `dualDir`: the ribbon graph and its
  orientation, a branching.
* `LatticeConjectures.DualCellulation.Gluing.dualSystem`: the plaquette system.
* `LatticeConjectures.DualCellulation.Gluing.plaquetteEdge`: the edge dual to a plaquette.
-/

namespace LatticeConjectures.DualCellulation

open CombinatorialMapB Equiv

universe u v w

/-- Tetrahedra with ordered vertices and signs, glued along triangles: `face σ j` omits the
vertex `j`, each triangle is once an outgoing and once an incoming face, and `edgeAt σ a b` is
the edge on the faces `a < b`, which the gluing respects. -/
structure Gluing (Tet : Type u) (Tri : Type v) (Q : Type w) where
  /-- The face of a tetrahedron opposite to a vertex. -/
  face : Tet → Fin 4 → Tri
  /-- Whether the tetrahedron is positive. -/
  pos : Tet → Bool
  /-- The edge of a tetrahedron on two of its faces. -/
  edgeAt : Tet → Fin 4 → Fin 4 → Q
  bijective_face :
    Function.Bijective fun p : Tet × Fin 4 => (face p.1 p.2, isOut (pos p.1) p.2)
  edgeAt_glue : ∀ σ σ' j j' r, face σ j = face σ' j' →
    edgeAt σ (sortPair j (j.succAbove r)).1 (sortPair j (j.succAbove r)).2 =
      edgeAt σ' (sortPair j' (j'.succAbove r)).1 (sortPair j' (j'.succAbove r)).2
  edgeAt_injective : ∀ σ a b c d, a < b → c < d → edgeAt σ a b = edgeAt σ c d → a = c ∧ b = d

noncomputable section

namespace Gluing

variable {Tet : Type u} {Tri : Type v} {Q : Type w} (G : Gluing Tet Tri Q)

/-- The darts correspond to the marked ends of the edges: one inner edge at each vertex, and
one end on each triangle. -/
theorem exists_dartEquiv : ∃ e : (Tet × Bool) × Fin 3 ≃ (Tet ⊕ Tri) × Bool,
    (∀ σ s, e ((σ, s), 0) = (.inl σ, !s)) ∧
    ∀ σ s (k : Fin 3), k ≠ 0 → e ((σ, s), k) = (.inr (G.face σ (legFace (G.pos σ) s k)), s) :=
  ⟨(((Equiv.prodAssoc Tet Bool (Fin 3)).trans
      (Equiv.prodShear (Equiv.refl Tet) fun σ => localEquiv (G.pos σ))).trans
    (Equiv.prodSumDistrib Tet Bool (Fin 4))).trans
  ((Equiv.sumCongr (Equiv.refl (Tet × Bool)) (Equiv.ofBijective _ G.bijective_face)).trans
    (Equiv.sumProdDistrib Tet Tri Bool).symm),
    fun σ s => by simp [localEquiv],
    fun σ s k hk => by simp [localEquiv, hk, isOut_legFace _ _ k hk]⟩

/-- A dart is an end of an inner edge or of the edge across a triangle, the tail marked
`true`. The two equations below determine it. -/
noncomputable def dartEquiv : (Tet × Bool) × Fin 3 ≃ (Tet ⊕ Tri) × Bool :=
  G.exists_dartEquiv.choose

/-- The end of the inner edge at a vertex. -/
theorem dartEquiv_inner (σ : Tet) (s : Bool) : G.dartEquiv ((σ, s), 0) = (.inl σ, !s) :=
  G.exists_dartEquiv.choose_spec.1 σ s

/-- The end of the edge across a triangle at a vertex. -/
theorem dartEquiv_leg (σ : Tet) (s : Bool) {k : Fin 3} (hk : k ≠ 0) :
    G.dartEquiv ((σ, s), k) = (.inr (G.face σ (legFace (G.pos σ) s k)), s) :=
  G.exists_dartEquiv.choose_spec.2 σ s k hk

/-- A dart on an inner edge is its end at the vertex. -/
theorem dartEquiv_fst_isLeft (d : (Tet × Bool) × Fin 3) :
    (G.dartEquiv d).1.isLeft = decide (d.2 = 0) := by
  obtain ⟨⟨σ, s⟩, k⟩ := d
  by_cases hk : k = 0
  · subst hk
    simp [G.dartEquiv_inner]
  · simp [G.dartEquiv_leg σ s hk, hk]

/-- The other end of an edge. -/
noncomputable def flipPerm : Perm ((Tet × Bool) × Fin 3) :=
  G.dartEquiv.trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.swap false true)).trans G.dartEquiv.symm)

/-- The ends of an edge differ in their mark alone. -/
theorem dartEquiv_flipPerm (d : (Tet × Bool) × Fin 3) :
    G.dartEquiv (G.flipPerm d) = ((G.dartEquiv d).1, !(G.dartEquiv d).2) := by
  simp only [flipPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
  cases h : (G.dartEquiv d).2 <;> ext <;> simp [h]

/-- Across the inner edge is the other vertex of the tetrahedron. -/
theorem flipPerm_inner (σ : Tet) (s : Bool) : G.flipPerm ((σ, s), 0) = ((σ, !s), 0) :=
  G.dartEquiv.injective (by simp [G.dartEquiv_flipPerm, G.dartEquiv_inner])

/-- Across a triangle is a leg at the other vertex of the tetrahedron on the other side. -/
theorem exists_flipPerm_leg (σ : Tet) (s : Bool) {k : Fin 3} (hk : k ≠ 0) :
    ∃ σ', ∃ k' : Fin 3, k' ≠ 0 ∧ G.flipPerm ((σ, s), k) = ((σ', !s), k') ∧
      G.face σ' (legFace (G.pos σ') (!s) k') = G.face σ (legFace (G.pos σ) s k) := by
  have hd := G.dartEquiv_flipPerm ((σ, s), k)
  rw [G.dartEquiv_leg σ s hk] at hd
  obtain ⟨⟨⟨σ', s'⟩, k'⟩, hd'⟩ : ∃ d, d = G.flipPerm ((σ, s), k) := ⟨_, rfl⟩
  rw [← hd'] at hd
  have hk' : k' ≠ 0 := fun e => by
    subst e
    simp [G.dartEquiv_inner] at hd
  rw [G.dartEquiv_leg σ' s' hk'] at hd
  simp only [Prod.mk.injEq, Sum.inr.injEq] at hd
  obtain ⟨hf, rfl⟩ := hd
  exact ⟨σ', k', hk', hd'.symm, hf⟩

/-- The next dart counterclockwise at a vertex. -/
def rotPerm : Perm ((Tet × Bool) × Fin 3) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)

/-- A turn keeps the vertex and adds one to the number of the dart. -/
theorem rotPerm_apply (d : (Tet × Bool) × Fin 3) : rotPerm d = (d.1, d.2 + 1) :=
  rfl

variable [Finite Tet]

/-- The ribbon graph dual to the glued tetrahedra. -/
noncomputable def dualMap : CombinatorialMapB ((Tet × Bool) × Fin 3) (Tet × Bool) (Tet ⊕ Tri)
    (Quotient (Perm.SameCycle.setoid (rotPerm⁻¹ * G.flipPerm))) where
  rot := rotPerm
  flip := G.flipPerm
  vert := Prod.fst
  edge d := (G.dartEquiv d).1
  face := Quotient.mk _
  flip_flip d := G.dartEquiv.injective (by simp [G.dartEquiv_flipPerm])
  flip_ne d h := by
    have := congrArg (fun x => (G.dartEquiv x).2) h
    simp [G.dartEquiv_flipPerm] at this
  vert_surjective v := ⟨(v, 0), rfl⟩
  edge_surjective e := ⟨G.dartEquiv.symm (e, true), by simp⟩
  face_surjective := Quotient.mk_surjective
  vert_eq_iff d d' := by
    constructor
    · obtain ⟨v, k⟩ := d
      obtain ⟨v', k'⟩ := d'
      rintro (rfl : v = v')
      have h3 : k' = k ∨ k' = k + 1 ∨ k' = k + 1 + 1 := by
        clear v
        revert k k'
        decide
      rcases h3 with rfl | rfl | rfl
      · exact Perm.SameCycle.refl _ _
      · exact ⟨1, by simp [rotPerm_apply]⟩
      · exact ⟨2, by rw [zpow_two, Perm.mul_apply, rotPerm_apply, rotPerm_apply]⟩
    · intro h
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ih ⟨n, by simp⟩
  edge_eq_iff d d' := by
    constructor
    · intro h
      rcases Bool.eq_or_eq_not (G.dartEquiv d').2 (G.dartEquiv d).2 with hb | hb
      · exact Or.inl (G.dartEquiv.injective (Prod.ext h.symm hb))
      · exact Or.inr (G.dartEquiv.injective
          (by rw [G.dartEquiv_flipPerm]; exact Prod.ext h.symm hb))
    · rintro (rfl | rfl)
      · rfl
      · simp [G.dartEquiv_flipPerm]
  face_eq_iff d d' := Quotient.eq

/-- The dual graph is trivalent. -/
theorem dualMap_isTrivalent : G.dualMap.IsTrivalent := by
  rintro ⟨v, k⟩
  change rotPerm (rotPerm (rotPerm (v, k))) = (v, k) ∧ rotPerm (v, k) ≠ (v, k)
  simp only [rotPerm_apply, ne_eq, Prod.mk.injEq, true_and]
  revert k
  decide

/-- Each inner edge runs from the lower to the upper vertex, each edge across a triangle out of
the tetrahedron that induces the orientation of the order of its vertices. -/
noncomputable def dualDir (e : Tet ⊕ Tri) : (Tet × Bool) × Fin 3 :=
  G.dartEquiv.symm (e, true)

/-- A dart leaves its vertex exactly when it is marked as a tail. -/
theorem dualDir_eq_iff (d : (Tet × Bool) × Fin 3) :
    G.dualDir (G.dualMap.edge d) = d ↔ (G.dartEquiv d).2 = true := by
  rw [dualDir, Equiv.symm_apply_eq]
  constructor
  · exact fun h => (congrArg Prod.snd h).symm
  · exact fun h => Prod.ext rfl h.symm

/-- The orientation of the dual graph is a branching. -/
theorem dualDir_isBranching : G.dualMap.IsBranching G.dualDir := by
  refine ⟨fun e => by simp [dualMap, dualDir], fun v => ?_⟩
  obtain ⟨σ, s⟩ := v
  have key : ∀ k, (G.dartEquiv ((σ, s), k)).2 =
      (localEquiv (G.pos σ) (s, k)).elim id (isOut (G.pos σ)) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp [G.dartEquiv_inner, localEquiv]
    · simp [G.dartEquiv_leg σ s hk, localEquiv, hk, isOut_legFace _ _ k hk]
  obtain ⟨⟨k, hk⟩, k', hk'⟩ := exists_tail_and_head (G.pos σ) s
  refine ⟨⟨((σ, s), k), rfl, ?_⟩, ⟨((σ, s), k'), rfl, ?_⟩⟩
  · rw [G.dualDir_eq_iff, key, hk]
  · rw [ne_eq, G.dualDir_eq_iff, key, hk']
    simp

/-! ### Points and chords -/

/-- Three points on the middle of each edge below, one above on the inner edges. -/
def edgeCount (e : Tet ⊕ Tri) (top : Bool) : ℕ :=
  bif top then (bif e.isLeft then 1 else 0) else 3

/-- One point on the corner after the first leg. -/
def cornerCount (d : (Tet × Bool) × Fin 3) : ℕ :=
  if d.2 = 1 then 1 else 0

/-- The numbers of points are those of the tables. -/
theorem sidePoints_eq (d : (Tet × Bool) × Fin 3) (c top : Bool) :
    G.dualMap.sidePoints edgeCount cornerCount d c top = sideCount d.2 c top := by
  have h : (G.dualMap.edge d).isLeft = decide (d.2 = 0) := G.dartEquiv_fst_isLeft d
  cases c <;> cases top <;>
    simp [sidePoints, edgeCount, cornerCount, sideCount, h]

/-- The points of the dual system. -/
abbrev Point : Type u := G.dualMap.SidePoint edgeCount cornerCount

/-- A point is a point of the tables at its vertex. -/
def pointEquiv : G.Point ≃ (Tet × Bool) × LocalPoint where
  toFun x := (x.1.1, ⟨x.1.2, x.2.1, x.2.2.1, Fin.cast (G.sidePoints_eq _ _ _) x.2.2.2⟩)
  invFun y := ⟨(y.1, y.2.1), y.2.2.1, y.2.2.2.1,
    Fin.cast (G.sidePoints_eq (y.1, y.2.1) _ _).symm y.2.2.2.2⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _, _⟩ => rfl

/-- The coordinates of a point. -/
theorem pointEquiv_apply (x : G.Point) : G.pointEquiv x =
    (x.1.1, ⟨x.1.2, x.2.1, x.2.2.1, Fin.cast (G.sidePoints_eq _ _ _) x.2.2.2⟩) :=
  rfl

/-- The table of chords at a vertex of the tetrahedron. -/
def chordPerm : Perm G.Point :=
  G.pointEquiv.trans ((Equiv.prodShear (Equiv.refl _) fun v => localChord (G.pos v.1)).trans
    G.pointEquiv.symm)

/-- A chord in the coordinates of the tables. -/
theorem pointEquiv_chordPerm (x : G.Point) : G.pointEquiv (G.chordPerm x) =
    ((G.pointEquiv x).1, localChord (G.pos x.1.1.1) (G.pointEquiv x).2) := by
  simp only [chordPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- The chords are an involution. -/
theorem chordPerm_chordPerm (x : G.Point) : G.chordPerm (G.chordPerm x) = x := by
  apply G.pointEquiv.injective
  rw [G.pointEquiv_chordPerm, G.pointEquiv_chordPerm]
  exact Prod.ext rfl (localChord_localChord _ _).1

/-- A chord has two ends. -/
theorem chordPerm_ne (x : G.Point) : G.chordPerm x ≠ x := by
  intro h
  have := congrArg (fun y => (G.pointEquiv y).2) h
  simp only [G.pointEquiv_chordPerm] at this
  exact (localChord_localChord _ _).2 this

/-- A chord stays at its vertex. -/
theorem chordPerm_vert (x : G.Point) : (G.chordPerm x).1.1 = x.1.1 :=
  (congrArg Prod.fst (G.pointEquiv_chordPerm x) :)

/-- A chord stays in its sheet. -/
theorem chordPerm_sheet (x : G.Point) : (G.chordPerm x).2.2.1 = x.2.2.1 :=
  localChord_sheet (G.pos x.1.1.1) (G.pointEquiv x).2

/-- The order round a hexagon is that of the tables. -/
theorem arcPosition_eq [DecidableEq Tet] {x y : G.Point} (h : y.1.1 = x.1.1) :
    arcPosition x y = localArc (G.pointEquiv x).2 (G.pointEquiv y).2 := by
  obtain ⟨⟨v, k⟩, c, top, i⟩ := x
  obtain ⟨⟨v', k'⟩, c', top', i'⟩ := y
  obtain rfl : v' = v := h
  simp only [arcPosition, legsPassed, localArc, pointEquiv_apply, Fin.val_cast]
  have hr : G.dualMap.rot (v', k) = (v', k + 1) := rfl
  simp only [hr, Prod.mk.injEq, true_and]
  rfl

/-- The chords do not cross. -/
theorem chordPerm_noncrossing [DecidableEq Tet] (x z : G.Point) (hv : z.1.1 = x.1.1)
    (hs : z.2.2.1 = x.2.2.1) (hne : z ≠ x)
    (h : arcPosition x z < arcPosition x (G.chordPerm x)) :
    arcPosition x (G.chordPerm z) < arcPosition x (G.chordPerm x) := by
  rw [G.arcPosition_eq hv, G.arcPosition_eq (G.chordPerm_vert x), G.pointEquiv_chordPerm] at h
  rw [G.arcPosition_eq ((G.chordPerm_vert z).trans hv), G.arcPosition_eq (G.chordPerm_vert x),
    G.pointEquiv_chordPerm, G.pointEquiv_chordPerm, show z.1.1.1 = x.1.1.1 by rw [hv]]
  exact localChord_noncrossing _ _ _ hs
    (fun e => hne (G.pointEquiv.injective (Prod.ext hv e))) h

/-! ### The edge of a point -/

/-- The edge of the glued complex to which a point belongs. -/
def pointLabel (x : G.Point) : Q :=
  G.edgeAt x.1.1.1 (facePair (G.pos x.1.1.1) x.1.1.2 (G.pointEquiv x).2).1
    (facePair (G.pos x.1.1.1) x.1.1.2 (G.pointEquiv x).2).2

/-- A chord keeps the edge. -/
theorem pointLabel_chordPerm (x : G.Point) : G.pointLabel (G.chordPerm x) = G.pointLabel x := by
  have h := G.pointEquiv_chordPerm x
  rw [pointLabel, pointLabel, G.chordPerm_vert, h, facePair_localChord]

/-- The edge of a point given by the number of the point on its side. -/
theorem pointLabel_eq {σ : Tet} {s : Bool} {k : Fin 3} {c top : Bool}
    (i : Fin (G.dualMap.sidePoints edgeCount cornerCount ((σ, s), k) c top))
    (j : Fin (sideCount k c top)) (h : (i : ℕ) = j) :
    G.pointLabel ⟨((σ, s), k), c, top, i⟩ =
      G.edgeAt σ (facePair (G.pos σ) s ⟨k, c, top, j⟩).1
        (facePair (G.pos σ) s ⟨k, c, top, j⟩).2 := by
  have e : Fin.cast (G.sidePoints_eq ((σ, s), k) c top) i = j := Fin.ext h
  rw [← e]
  rfl

/-- The passage to the next hexagon keeps the edge. -/
theorem pointLabel_joinPoint : ∀ x : G.Point, G.pointLabel (joinPoint x) = G.pointLabel x
  | ⟨⟨⟨σ, s⟩, k⟩, true, top, i⟩ => by
    have hi : (i : ℕ) < sideCount k true top := lt_of_lt_of_eq i.isLt (G.sidePoints_eq _ _ _)
    have hi' : (i : ℕ) < sideCount k true (!top) := by simpa [sideCount] using hi
    change G.pointLabel ⟨((σ, s), k), true, !top, i⟩ = _
    refine (G.pointLabel_eq (top := !top) i ⟨i, hi'⟩ rfl).trans
      (Eq.trans ?_ (G.pointLabel_eq (top := top) i ⟨i, hi⟩ rfl).symm)
    exact congrArg (fun q => G.edgeAt σ q.1 q.2) (facePair_corner (G.pos σ) s k top ⟨i, hi⟩)
  | ⟨⟨⟨σ, s⟩, k⟩, false, top, i⟩ => by
    have hi : (i : ℕ) < sideCount k false top := lt_of_lt_of_eq i.isLt (G.sidePoints_eq _ _ _)
    obtain ⟨i', hi', hj⟩ : ∃ i' : Fin (G.dualMap.sidePoints edgeCount cornerCount
        (G.flipPerm ((σ, s), k)) false top), (i' : ℕ) = i.rev ∧
        joinPoint (⟨((σ, s), k), false, top, i⟩ : G.Point) =
          ⟨G.flipPerm ((σ, s), k), false, top, i'⟩ := ⟨_, Fin.val_cast _ _, rfl⟩
    rw [hj]
    clear hj
    revert i'
    have hrev : ∀ {n : ℕ}, n = (i.rev : ℕ) → n = sideCount k false top - ((i : ℕ) + 1) :=
      fun h => h.trans ((Fin.val_rev i).trans
        (congrArg (fun n => n - ((i : ℕ) + 1)) (G.sidePoints_eq _ _ _)))
    by_cases hk : k = 0
    · subst hk
      rw [G.flipPerm_inner]
      intro i' hi'
      rw [G.pointLabel_eq i' (Fin.rev ⟨i, hi⟩)
          ((hrev hi').trans (Fin.val_rev (⟨i, hi⟩ : Fin _)).symm),
        G.pointLabel_eq i ⟨i, hi⟩ rfl, facePair_inner]
    · obtain ⟨σ', k', hk', hflip, hf⟩ := G.exists_flipPerm_leg σ s hk
      rw [hflip]
      intro i' hi'
      rw [G.pointLabel_eq i ⟨i, hi⟩ rfl]
      cases top
      swap
      · simp [sideCount, hk] at hi
      have hi3 : (i : ℕ) < 3 := by simpa [sideCount] using hi
      have hr : (i' : ℕ) = 2 - (i : ℕ) := by
        rw [hrev hi']
        simp only [sideCount, cond_false]
        omega
      have hr2 : (i : ℕ) = 2 - (i' : ℕ) := by omega
      rw [G.pointLabel_eq i' ⟨i', by simp only [sideCount, cond_false]; omega⟩ rfl]
      simp only [facePair, hk, hk', if_false]
      cases s <;> simp only [Bool.not_false, Bool.not_true, if_true, if_false,
        Bool.false_eq_true, ← hr, ← hr2] <;> exact G.edgeAt_glue _ _ _ _ _ hf

/-- The points on a dart in either sheet belong to different edges. -/
theorem eq_of_pointLabel_eq {x y : G.Point} (hx : x.2.1 = false) (hy : y.2.1 = false)
    (hd : x.1 = y.1) (h : G.pointLabel x = G.pointLabel y) : x = y := by
  apply G.pointEquiv.injective
  refine Prod.ext (congrArg (fun d : (Tet × Bool) × Fin 3 => d.1) hd) ?_
  rw [pointLabel, pointLabel, ← hd] at h
  obtain ⟨h1, h2⟩ := G.edgeAt_injective _ _ _ _ _ (facePair_lt _ _ _) (facePair_lt _ _ _) h
  exact facePair_injective _ _ _ _ hx hy (congrArg Prod.snd hd) (Prod.ext h1 h2)

/-! ### The curves -/

/-- Along a chord and into the next hexagon. -/
def nextPerm : Perm G.Point :=
  G.chordPerm.trans ⟨joinPoint, joinPoint, joinPoint_joinPoint, joinPoint_joinPoint⟩

/-- The step along a curve. -/
theorem nextPerm_apply (x : G.Point) : G.nextPerm x = joinPoint (G.chordPerm x) :=
  rfl

/-- Following a curve keeps the edge. -/
theorem pointLabel_iterate (x : G.Point) : ∀ n, G.pointLabel (G.nextPerm^[n] x) = G.pointLabel x
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', nextPerm_apply, G.pointLabel_joinPoint,
      G.pointLabel_chordPerm, pointLabel_iterate x n]

/-- A point differs from the one across from it. -/
theorem joinPoint_point_ne : ∀ x : G.Point, joinPoint x ≠ x
  | ⟨_, true, top, _⟩, h => by
    have := congrArg (fun y => y.2.2.1) h
    cases top <;> simp [joinPoint] at this
  | ⟨d, false, _, _⟩, h => G.dualMap.flip_ne d (congrArg Sigma.fst h)

/-- A curve does not come to the point across from where it is. -/
theorem iterate_ne_joinPoint : ∀ n (x : G.Point), G.nextPerm^[n] x ≠ joinPoint x
  | 0, x => fun h => G.joinPoint_point_ne x h.symm
  | 1, x => fun h => G.chordPerm_ne x (by
      have := congrArg joinPoint h
      simpa [nextPerm_apply, joinPoint_joinPoint] using this)
  | n + 2, x => fun h => iterate_ne_joinPoint n (G.nextPerm x) (by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at h
      rw [nextPerm_apply] at h
      have h' := congrArg joinPoint h
      rw [joinPoint_joinPoint, joinPoint_joinPoint] at h'
      have h'' := congrArg G.chordPerm h'
      rw [G.chordPerm_chordPerm] at h''
      rw [h'']
      conv_rhs => rw [nextPerm_apply, joinPoint_joinPoint])

/-- The chord takes a curve to the same curve run backwards. -/
theorem sameCycle_chordPerm {x y : G.Point} (h : G.nextPerm.SameCycle x y) :
    G.nextPerm.SameCycle (G.chordPerm x) (G.chordPerm y) := by
  have hconj : G.chordPerm * G.nextPerm * G.chordPerm⁻¹ = G.nextPerm⁻¹ := by
    have hinv : G.chordPerm⁻¹ = G.chordPerm := by
      refine Equiv.ext fun z => ?_
      rw [Perm.inv_eq_iff_eq, G.chordPerm_chordPerm]
    refine eq_inv_of_mul_eq_one_left (Equiv.ext fun z => ?_)
    simp only [hinv, Perm.mul_apply, Perm.one_apply, nextPerm_apply, G.chordPerm_chordPerm,
      joinPoint_joinPoint]
  rw [← Perm.sameCycle_inv, ← hconj]
  exact h.conj

/-- Two points are on one curve. -/
def OnCurve (x y : G.Point) : Prop :=
  G.nextPerm.SameCycle x y ∨ G.nextPerm.SameCycle x (G.chordPerm y)

variable {G}

/-- Being on one curve is transitive. -/
theorem OnCurve.trans {x y z : G.Point} (h : G.OnCurve x y) (h' : G.OnCurve y z) :
    G.OnCurve x z := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (h.trans h')
  · exact Or.inr (h.trans h')
  · exact Or.inr (h.trans (G.sameCycle_chordPerm h'))
  · have := h.trans (G.sameCycle_chordPerm h')
    rw [G.chordPerm_chordPerm] at this
    exact Or.inl this

variable (G)

/-- Two middle points are on one curve. -/
def curveSetoid : Setoid {x : G.Point // x.2.1 = false} where
  r x y := G.OnCurve x.1 y.1
  iseqv :=
    ⟨fun _ => Or.inl (Perm.SameCycle.refl _ _),
      fun {x y} h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr (by
        have := G.sameCycle_chordPerm h
        rw [G.chordPerm_chordPerm] at this
        exact this.symm),
      fun h h' => h.trans h'⟩

/-- The curves, which are the plaquettes. -/
abbrev Plaquette : Type u := Quotient G.curveSetoid

/-- The plaquette system of the dual cellulation. -/
noncomputable def dualSystem [DecidableEq Tet] : G.dualMap.PlaquetteSystem G.Plaquette where
  trivalent := G.dualMap_isTrivalent
  mid := edgeCount
  corner := cornerCount
  chord := G.chordPerm
  start p := p.out.1
  chord_chord := G.chordPerm_chordPerm
  chord_ne := G.chordPerm_ne
  chord_vert := G.chordPerm_vert
  chord_sheet := G.chordPerm_sheet
  noncrossing := G.chordPerm_noncrossing
  start_mid p := p.out.2
  once p m n := by
    intro a b ha hb he
    wlog hle : m ≤ n generalizing m n with H
    · exact (H n m hb ha he.symm (le_of_not_ge hle)).symm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hb' : b = G.nextPerm^[j] a := by
      change G.nextPerm^[m + j] _ = G.nextPerm^[j] (G.nextPerm^[m] _)
      rw [Nat.add_comm, Function.iterate_add_apply]
    have hlab : G.pointLabel a = G.pointLabel b := by rw [hb', G.pointLabel_iterate]
    rcases (G.dualMap.edge_eq_iff _ _).1 he with hd | hd
    · exact G.eq_of_pointLabel_eq ha hb hd.symm hlab
    · exfalso
      apply G.iterate_ne_joinPoint j a
      rw [← hb']
      refine G.eq_of_pointLabel_eq hb ((joinPoint_side a).trans ha) ?_ ?_
      · rw [joinPoint_dart_of_mid ha]
        exact hd
      · rw [G.pointLabel_joinPoint, hlab]
  cover x := by
    classical
    obtain ⟨y, hy⟩ : ∃ y : {y : G.Point // y.2.1 = false}, y.1 = x ∨ y.1 = G.chordPerm x := by
      by_cases hx : x.2.1 = false
      · exact ⟨⟨x, hx⟩, Or.inl rfl⟩
      · exact ⟨⟨G.chordPerm x, localChord_side (G.pos x.1.1.1) (G.pointEquiv x).2
          (show x.2.1 = true from Bool.not_eq_false _ ▸ hx)⟩, Or.inr rfl⟩
    have hiff : ∀ p : G.Plaquette,
        (∃ n, G.nextPerm^[n] p.out.1 = x ∨ G.nextPerm^[n] p.out.1 = G.chordPerm x) ↔
          p = Quotient.mk _ y := by
      intro p
      conv_rhs => rw [← Quotient.out_eq p, Quotient.eq]
      change _ ↔ G.nextPerm.SameCycle _ _ ∨ G.nextPerm.SameCycle _ _
      have hs : ∀ z, (∃ n, G.nextPerm^[n] p.out.1 = z) ↔ G.nextPerm.SameCycle p.out.1 z := by
        intro z
        constructor
        · rintro ⟨n, rfl⟩
          exact ⟨n, by rw [zpow_natCast, Perm.coe_pow]⟩
        · intro h
          obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
          exact ⟨n, by rw [← Perm.coe_pow]; exact hn⟩
      rw [exists_or, hs, hs]
      rcases hy with hy | hy <;> rw [hy]
      rw [G.chordPerm_chordPerm, or_comm]
    exact ⟨Quotient.mk _ y, (hiff _).2 rfl, fun q hq => (hiff q).1 hq⟩

/-- The edge dual to a plaquette. -/
def plaquetteEdge : G.Plaquette → Q :=
  Quotient.lift (fun x => G.pointLabel x.1) fun x y h => by
    rcases h with h | h <;> obtain ⟨n, hn⟩ := h.exists_nat_pow_eq <;> rw [Perm.coe_pow] at hn
    · rw [← hn, G.pointLabel_iterate]
    · rw [← G.pointLabel_chordPerm y.1, ← hn, G.pointLabel_iterate]

/-- Every point of the curve of a plaquette belongs to its edge. -/
theorem pointLabel_iterate_start [DecidableEq Tet] (p : G.Plaquette) (n : ℕ) :
    G.pointLabel (G.nextPerm^[n] (G.dualSystem.start p)) = G.plaquetteEdge p := by
  refine (G.pointLabel_iterate _ n).trans ?_
  conv_rhs => rw [← Quotient.out_eq p]
  rfl

end Gluing

end

end LatticeConjectures.DualCellulation
