import Canon.Lemmas.LatticeConjectures.CraneYetter.DualGraph

/-!
# The curves of the dual cellulation are the edges of the glued tetrahedra

A curve of the dual plaquette system goes round one edge of the glued tetrahedra: inside a
tetrahedron it joins all points of that edge, and across a triangle it goes on in the tetrahedron
on the other side. So the curves correspond to the edges as soon as every edge lies on a
tetrahedron and the tetrahedra at an edge are connected through the triangles at it.

## Main results

* `LatticeConjectures.DualCellulation.Gluing.plaquetteEdge_bijective_of`: plaquettes and edges.
-/

namespace LatticeConjectures.DualCellulation

open CombinatorialMapB Equiv

universe u v w

/-- The chord at one of the two vertices of a tetrahedron. -/
def tetChord (pos : Bool) (p : Bool × LocalPoint) : Bool × LocalPoint :=
  (p.1, localChord pos p.2)

/-- The point across from a point inside its tetrahedron; a point on a leg stays. -/
def tetJoin : Bool × LocalPoint → Bool × LocalPoint
  | (s, ⟨k, true, top, i⟩) => (s, ⟨k, true, !top, i⟩)
  | (s, ⟨k, false, top, i⟩) =>
    if k = 0 then (!s, ⟨k, false, top, i.rev⟩) else (s, ⟨k, false, top, i⟩)

/-- The step along a curve inside a tetrahedron. -/
def tetStep (pos : Bool) (p : Bool × LocalPoint) : Bool × LocalPoint :=
  tetJoin (tetChord pos p)

/-- Inside a tetrahedron the curve through a point passes all points of its edge. -/
theorem exists_tetStep : ∀ pos (p p' : Bool × LocalPoint),
    facePair pos p.1 p.2 = facePair pos p'.1 p'.2 →
      ∃ n : Fin 24, (tetStep pos)^[n] p = p' ∨ tetChord pos ((tetStep pos)^[n] p) = p' := by
  decide +kernel

/-- Every edge of a face is carried by a point on the leg across the face. -/
theorem exists_leg_point : ∀ pos (j : Fin 4) (r : Fin 3),
    ∃ (s : Bool) (k : Fin 3) (top : Bool) (i : Fin (sideCount k false top)), k ≠ 0 ∧
      legFace pos s k = j ∧ facePair pos s ⟨k, false, top, i⟩ = sortPair j (j.succAbove r) := by
  decide

noncomputable section

namespace Gluing

variable {Tet : Type u} {Tri : Type v} {Q : Type w} (G : Gluing Tet Tri Q) [Finite Tet]

/-- A chord stays on its curve. -/
theorem onCurve_chordPerm (x : G.Point) : G.OnCurve x (G.chordPerm x) :=
  Or.inr (by rw [G.chordPerm_chordPerm])

/-- The next hexagon continues the curve. -/
theorem onCurve_joinPoint (x : G.Point) : G.OnCurve x (joinPoint x) := by
  have h : G.nextPerm.SameCycle (G.chordPerm x) (joinPoint x) :=
    ⟨1, by rw [zpow_one, nextPerm_apply, G.chordPerm_chordPerm]⟩
  have h' := G.sameCycle_chordPerm h
  rw [G.chordPerm_chordPerm] at h'
  exact Or.inr h'

/-- The point of the dual system with given coordinates at a vertex. -/
def localPoint (σ : Tet) (s : Bool) (y : LocalPoint) : G.Point :=
  G.pointEquiv.symm ((σ, s), y)

/-- Every point has coordinates in its tetrahedron. -/
theorem exists_localPoint_eq (x : G.Point) :
    ∃ p : Bool × LocalPoint, G.localPoint x.1.1.1 p.1 p.2 = x :=
  ⟨(x.1.1.2, (G.pointEquiv x).2), by rw [localPoint]; exact G.pointEquiv.symm_apply_apply x⟩

/-- The edge of a point at a vertex. -/
theorem pointLabel_localPoint (σ : Tet) (s : Bool) (y : LocalPoint) :
    G.pointLabel (G.localPoint σ s y) =
      G.edgeAt σ (facePair (G.pos σ) s y).1 (facePair (G.pos σ) s y).2 :=
  rfl

/-- The chord at a point of a vertex. -/
theorem chordPerm_localPoint (σ : Tet) (s : Bool) (y : LocalPoint) :
    G.chordPerm (G.localPoint σ s y) = G.localPoint σ s (localChord (G.pos σ) y) := by
  apply G.pointEquiv.injective
  rw [G.pointEquiv_chordPerm]
  rfl

/-- The point across inside a tetrahedron is on the curve. -/
theorem onCurve_tetJoin (σ : Tet) :
    ∀ p, G.OnCurve (G.localPoint σ p.1 p.2) (G.localPoint σ (tetJoin p).1 (tetJoin p).2)
  | (s, ⟨k, true, top, i⟩) => by
    convert G.onCurve_joinPoint (G.localPoint σ s ⟨k, true, top, i⟩) using 1
    rfl
  | (s, ⟨k, false, top, i⟩) => by
    by_cases hk : k = 0
    · subst hk
      have hflip := G.flipPerm_inner σ s
      have aux : ∀ d', d' = ((σ, !s), (0 : Fin 3)) →
          ∀ i' : Fin (G.dualMap.sidePoints edgeCount cornerCount d' false top),
            (i' : ℕ) = i.rev →
            G.pointEquiv ⟨d', false, top, i'⟩ = ((σ, !s), ⟨0, false, top, i.rev⟩) := by
        rintro _ rfl i' h
        rw [G.pointEquiv_apply]
        exact congrArg (fun a => ((σ, !s), (⟨0, false, top, a⟩ : LocalPoint))) (Fin.ext h)
      convert G.onCurve_joinPoint (G.localPoint σ s ⟨0, false, top, i⟩) using 1
      rw [localPoint, Equiv.symm_apply_eq]
      refine (aux _ hflip _ ?_).symm
      simp only [Fin.val_cast, Fin.val_rev]
      exact congrArg (· - ((i : ℕ) + 1)) (G.sidePoints_eq ((σ, s), 0) false top)
    · simp only [tetJoin, hk, if_false]
      exact Or.inl (Perm.SameCycle.refl _ _)

/-- The points of one edge in one tetrahedron are on one curve. -/
theorem onCurve_of_pointLabel_eq {x y : G.Point} (ht : x.1.1.1 = y.1.1.1)
    (h : G.pointLabel x = G.pointLabel y) : G.OnCurve x y := by
  obtain ⟨p, hp⟩ := G.exists_localPoint_eq x
  obtain ⟨p', hp'⟩ := G.exists_localPoint_eq y
  rw [← ht] at hp'
  rw [← hp, ← hp'] at h ⊢
  rw [G.pointLabel_localPoint, G.pointLabel_localPoint] at h
  obtain ⟨h1, h2⟩ := G.edgeAt_injective _ _ _ _ _ (facePair_lt _ _ _) (facePair_lt _ _ _) h
  obtain ⟨n, hn⟩ := exists_tetStep _ p p' (Prod.ext h1 h2)
  have hit : ∀ m, G.OnCurve (G.localPoint x.1.1.1 p.1 p.2)
      (G.localPoint x.1.1.1 ((tetStep (G.pos x.1.1.1))^[m] p).1
        ((tetStep (G.pos x.1.1.1))^[m] p).2) := fun m => by
    induction m with
    | zero => exact Or.inl (Perm.SameCycle.refl _ _)
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine ih.trans ?_
      have h' := G.onCurve_chordPerm
        (G.localPoint x.1.1.1 ((tetStep (G.pos x.1.1.1))^[m] p).1
          ((tetStep (G.pos x.1.1.1))^[m] p).2)
      rw [G.chordPerm_localPoint] at h'
      exact h'.trans (G.onCurve_tetJoin _ (tetChord _ _))
  rcases hn with hn | hn <;> rw [← hn]
  · exact hit n
  · change G.OnCurve _ (G.localPoint _ _ (localChord _ _))
    rw [← G.chordPerm_localPoint]
    exact (hit n).trans (G.onCurve_chordPerm _)

/-- A curve goes on in the tetrahedron on the other side of a triangle. -/
theorem exists_onCurve_of_face_eq {σ σ' : Tet} {j j' : Fin 4} {r : Fin 3}
    (hf : G.face σ j = G.face σ' j') {x : G.Point} (hx : x.1.1.1 = σ)
    (hl : G.edgeAt σ (sortPair j (j.succAbove r)).1 (sortPair j (j.succAbove r)).2 =
      G.pointLabel x) :
    ∃ y : G.Point, y.1.1.1 = σ' ∧ G.pointLabel y = G.pointLabel x ∧ G.OnCurve x y := by
  by_cases hσ : σ = σ'
  · exact ⟨x, hx.trans hσ, rfl, Or.inl (Perm.SameCycle.refl _ _)⟩
  obtain ⟨s, k, top, i, hk, hj, hp⟩ := exists_leg_point (G.pos σ) j r
  set w := G.localPoint σ s ⟨k, false, top, i⟩
  have hw : G.pointLabel w = G.pointLabel x := by
    rw [G.pointLabel_localPoint, hp, hl]
  refine ⟨joinPoint w, ?_, (G.pointLabel_joinPoint w).trans hw,
    (G.onCurve_of_pointLabel_eq (by exact hx) hw.symm).trans (G.onCurve_joinPoint w)⟩
  rw [joinPoint_dart_of_mid (show w.2.1 = false from rfl)]
  change (G.flipPerm ((σ, s), k)).1.1 = σ'
  obtain ⟨τ, k', hk', hflip, hτ⟩ := G.exists_flipPerm_leg σ s hk
  rw [hflip]
  rw [hj] at hτ
  have key : ∀ {p q : Tet × Fin 4}, G.face p.1 p.2 = G.face q.1 q.2 →
      isOut (G.pos p.1) p.2 = isOut (G.pos q.1) q.2 → p = q := fun h h' =>
    G.bijective_face.injective (Prod.ext h h')
  have hj' : isOut (G.pos σ') j' = !s := by
    have hs : isOut (G.pos σ) j = s := hj ▸ isOut_legFace _ _ _ hk
    rcases Bool.eq_or_eq_not (isOut (G.pos σ') j') s with h | h
    · exact absurd (congrArg Prod.fst (key (p := (σ, j)) (q := (σ', j')) hf (hs.trans h.symm))) hσ
    · exact h
  exact congrArg Prod.fst (key (p := (τ, legFace (G.pos τ) (!s) k')) (q := (σ', j'))
    (hτ.trans hf) ((isOut_legFace _ _ _ hk').trans hj'.symm))

/-- **The curves are the edges.** If every edge lies on a tetrahedron and a property of the
tetrahedra that passes through every triangle at an edge passes to all tetrahedra at it, the
plaquettes correspond to the edges. -/
theorem plaquetteEdge_bijective_of
    (hsurj : ∀ q, ∃ σ a b, a < b ∧ G.edgeAt σ a b = q)
    (hconn : ∀ (q : Q) (χ : Tet → Prop), (∀ σ σ' j j' r, G.face σ j = G.face σ' j' →
        G.edgeAt σ (sortPair j (j.succAbove r)).1 (sortPair j (j.succAbove r)).2 = q →
          χ σ → χ σ') →
      ∀ σ a b σ' a' b', a < b → a' < b' → G.edgeAt σ a b = q → G.edgeAt σ' a' b' = q →
        χ σ → χ σ') :
    Function.Bijective G.plaquetteEdge := by
  constructor
  · intro p p'
    induction p using Quotient.inductionOn with | _ x => ?_
    induction p' using Quotient.inductionOn with | _ y => ?_
    intro (h : G.pointLabel x.1 = G.pointLabel y.1)
    apply Quotient.sound
    change G.OnCurve x.1 y.1
    have hlab : ∀ z : G.Point, ∃ a b, a < b ∧ G.edgeAt z.1.1.1 a b = G.pointLabel z :=
      fun z => ⟨_, _, facePair_lt _ _ _, rfl⟩
    obtain ⟨a, b, hab, hx⟩ := hlab x.1
    obtain ⟨a', b', hab', hy⟩ := hlab y.1
    obtain ⟨z, hz, hzl, hzc⟩ := hconn (G.pointLabel x.1)
      (fun σ => ∃ z : G.Point, z.1.1.1 = σ ∧ G.pointLabel z = G.pointLabel x.1 ∧
        G.OnCurve x.1 z)
      (fun σ σ' j j' r hf hl ⟨z, hz, hzl, hzc⟩ => by
        obtain ⟨z', h1, h2, h3⟩ := G.exists_onCurve_of_face_eq hf hz (hl.trans hzl.symm)
        exact ⟨z', h1, h2.trans hzl, hzc.trans h3⟩)
      _ a b _ a' b' hab hab' hx (hy.trans h.symm)
      ⟨x.1, rfl, rfl, Or.inl (Perm.SameCycle.refl _ _)⟩
    exact hzc.trans (G.onCurve_of_pointLabel_eq hz (hzl.trans h))
  · intro q
    obtain ⟨σ, a, b, hab, rfl⟩ := hsurj q
    obtain ⟨r, hr⟩ : ∃ r, a.succAbove r = b := Fin.exists_succAbove_eq hab.ne'
    obtain ⟨s, k, top, i, -, -, hp⟩ := exists_leg_point (G.pos σ) a r
    refine ⟨Quotient.mk _ ⟨G.localPoint σ s ⟨k, false, top, i⟩, rfl⟩, ?_⟩
    change G.pointLabel _ = _
    rw [G.pointLabel_localPoint, hp, hr, sortPair, min_eq_left hab.le, max_eq_right hab.le]

end Gluing

end

end LatticeConjectures.DualCellulation
