/-
The three-cells of the cellulation dual to glued tetrahedra are their vertices.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualGraph
import Canon.Lemmas.LatticeConjectures.CraneYetter.PieceTables
import Canon.Lemmas.LatticeConjectures.PlaquetteCurves.OfSystem

/-!
# The pieces of the dual cellulation

The surface of the thickened dual graph cut along the curves has one piece for each vertex of
the glued tetrahedra, provided that the star of each vertex is connected through faces at the
vertex: a gap lies at one vertex of its tetrahedron, adjacent gaps at one vertex of the complex.

## Main definitions

* `LatticeConjectures.DualCellulation.Gluing.gapEquiv`, `gapAt`: a gap given by its vertex and
  local gap.
* `LatticeConjectures.DualCellulation.Gluing.pieceAt`: the piece at a vertex of a tetrahedron.

## Main results

* `LatticeConjectures.DualCellulation.Gluing.natCard_quot_areAdjacent`: the pieces are the
  vertices.
-/

noncomputable section

namespace LatticeConjectures.DualCellulation.Gluing

open CombinatorialMapB

universe u v w

variable {Tet : Type u} {Tri : Type v} {Q : Type w} (G : Gluing Tet Tri Q) [Finite Tet]
  [DecidableEq Tet]

/-- A gap is its vertex and its place on the hexagons there. -/
def gapEquiv : (ofSystem G.dualSystem).Gap ≃ (Tet × Bool) × LocalGap where
  toFun a := (a.1.1, ⟨a.1.2, a.2.1, a.2.2.1,
    Fin.cast (congrArg (· + 1) (G.sidePoints_eq a.1 a.2.1 a.2.2.1)) a.2.2.2⟩)
  invFun y := ⟨(y.1, y.2.1), y.2.2.1, y.2.2.2.1,
    Fin.cast (congrArg (· + 1) (G.sidePoints_eq (y.1, y.2.1) y.2.2.1 y.2.2.2.1)).symm y.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A gap given by its vertex and its place on the hexagons there. -/
def gapAt (v : Tet × Bool) (g : LocalGap) : (ofSystem G.dualSystem).Gap :=
  G.gapEquiv.symm (v, g)

/-- Every gap is given by its vertex and its place there. -/
theorem exists_gapAt_eq (a : (ofSystem G.dualSystem).Gap) : ∃ v g, G.gapAt v g = a :=
  ⟨_, _, G.gapEquiv.symm_apply_apply a⟩

/-- The vertex and the place of a gap are unique. -/
theorem gapAt_injective {v v' : Tet × Bool} {g g' : LocalGap} (h : G.gapAt v g = G.gapAt v' g') :
    v = v' ∧ g = g' :=
  Prod.ext_iff.1 (G.gapEquiv.symm.injective h)

/-- Two gaps at one place and vertex are equal. -/
theorem gapAt_congr (v : Tet × Bool) (k : Fin 3) (c top : Bool)
    {i : Fin (G.dualMap.sidePoints edgeCount cornerCount (v, k) c top + 1)}
    {j : Fin (sideCount k c top + 1)} (h : (i : ℕ) = j) :
    (⟨(v, k), c, top, i⟩ : (ofSystem G.dualSystem).Gap) = G.gapAt v ⟨k, c, top, j⟩ := by
  have e : i = Fin.cast (congrArg (· + 1) (G.sidePoints_eq (v, k) c top)).symm j := Fin.ext h
  rw [e]
  rfl

/-- Adjacent gaps at one vertex are adjacent. -/
theorem areAdjacent_gapAt {v : Tet × Bool} {g h : LocalGap}
    (hg : LocalGapAdj (G.pos v.1) g h) :
    (ofSystem G.dualSystem).AreAdjacent (G.gapAt v g) (G.gapAt v h) := by
  rcases hg with ⟨k, top, rfl, rfl⟩ | ⟨k, top, rfl, rfl⟩ | ⟨hc, rfl⟩ | ⟨x, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨(v, k), top,
      (G.gapAt_congr v k false top (i := Fin.last _) (j := Fin.last _)
        (G.sidePoints_eq (v, k) false top)).symm,
      (G.gapAt_congr v k true top rfl).symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(v, k), top,
      (G.gapAt_congr v k true top (i := Fin.last _) (j := Fin.last _)
        (G.sidePoints_eq (v, k) true top)).symm,
      (G.gapAt_congr v (k + 1) false top rfl).symm⟩))
  · obtain ⟨k, c, top, i⟩ := g
    obtain rfl : c = true := hc
    exact Or.inl rfl
  · refine Or.inr (Or.inr (Or.inr ⟨G.pointEquiv.symm (v, x), rfl, ?_⟩))
    have hp := G.pointEquiv_chordPerm (G.pointEquiv.symm (v, x))
    rw [Equiv.apply_symm_apply] at hp
    rw [show (ofSystem G.dualSystem).chord (G.pointEquiv.symm (v, x)) =
      G.pointEquiv.symm (v, localChord (G.pos v.1) x) from
        (Equiv.eq_symm_apply _).2 hp]
    rfl

/-- Across the inner edge a gap is the gap of the same place seen from the other end. -/
theorem joinGap_inner (σ : Tet) (s top : Bool) (i : Fin (sideCount 0 false top + 1)) :
    (ofSystem G.dualSystem).joinGap (G.gapAt (σ, s) ⟨0, false, top, i⟩) =
      G.gapAt (σ, !s) ⟨0, false, top, i.rev⟩ := by
  obtain ⟨i', hi', hj⟩ : ∃ i' : Fin (G.dualMap.sidePoints edgeCount cornerCount
      (G.flipPerm ((σ, s), 0)) false top + 1), (i' : ℕ) = sideCount 0 false top - i ∧
      (ofSystem G.dualSystem).joinGap (G.gapAt (σ, s) ⟨0, false, top, i⟩) =
        ⟨G.flipPerm ((σ, s), 0), false, top, i'⟩ := ⟨_, by
    have : edgeCount (G.dualMap.edge ((σ, s), 0)) top = sideCount 0 false top :=
      G.sidePoints_eq ((σ, s), 0) false top
    simp only [Fin.val_cast, Fin.val_rev]
    change edgeCount (G.dualMap.edge ((σ, s), 0)) top + 1 - ((i : ℕ) + 1) = _
    omega, rfl⟩
  rw [hj]
  clear hj
  revert i'
  rw [G.flipPerm_inner]
  intro i' hi'
  exact G.gapAt_congr (σ, !s) 0 false top (hi'.trans (by simp [Fin.val_rev]))

/-- Across a triangle a gap is the gap of the reversed place on the other leg at the triangle. -/
theorem exists_joinGap_leg (σ : Tet) (s top : Bool) {k : Fin 3} (hk : k ≠ 0)
    (i : Fin (sideCount k false top + 1)) :
    ∃ σ', ∃ k' : Fin 3, k' ≠ 0 ∧
      G.face σ' (legFace (G.pos σ') (!s) k') = G.face σ (legFace (G.pos σ) s k) ∧
      ∃ i' : Fin (sideCount k' false top + 1), (i' : ℕ) = sideCount k false top - i ∧
        (ofSystem G.dualSystem).joinGap (G.gapAt (σ, s) ⟨k, false, top, i⟩) =
          G.gapAt (σ', !s) ⟨k', false, top, i'⟩ := by
  obtain ⟨i', hi', hj⟩ : ∃ i' : Fin (G.dualMap.sidePoints edgeCount cornerCount
      (G.flipPerm ((σ, s), k)) false top + 1), (i' : ℕ) = sideCount k false top - i ∧
      (ofSystem G.dualSystem).joinGap (G.gapAt (σ, s) ⟨k, false, top, i⟩) =
        ⟨G.flipPerm ((σ, s), k), false, top, i'⟩ := ⟨_, by
    have : edgeCount (G.dualMap.edge ((σ, s), k)) top = sideCount k false top :=
      G.sidePoints_eq ((σ, s), k) false top
    simp only [Fin.val_cast, Fin.val_rev]
    change edgeCount (G.dualMap.edge ((σ, s), k)) top + 1 - ((i : ℕ) + 1) = _
    omega, rfl⟩
  rw [hj]
  clear hj
  obtain ⟨σ', k', hk', hflip, hf⟩ := G.exists_flipPerm_leg σ s hk
  revert i'
  rw [hflip]
  intro i' hi'
  have hc : sideCount k' false top = sideCount k false top := by
    cases top <;> simp [sideCount, hk, hk']
  exact ⟨σ', k', hk', hf, ⟨sideCount k false top - i, by omega⟩, rfl,
    G.gapAt_congr _ _ _ _ hi'⟩

section Vertices

variable {U : Type*} (vert : Tet → Fin 4 → U)

/-- The vertex at which a gap lies is the same for adjacent gaps. -/
theorem vert_eq_of_areAdjacent
    (hglue : ∀ σ σ' j j', G.face σ j = G.face σ' j' →
      ∀ r, vert σ (j.succAbove r) = vert σ' (j'.succAbove r))
    {v v' : Tet × Bool} {g g' : LocalGap}
    (h : (ofSystem G.dualSystem).AreAdjacent (G.gapAt v g) (G.gapAt v' g')) :
    vert v.1 (gapCorner (G.pos v.1) v.2 g) = vert v'.1 (gapCorner (G.pos v'.1) v'.2 g') := by
  have hloc : ∀ {g g' : LocalGap} (w : Tet × Bool),
      LocalGapAdj (G.pos w.1) g g' → G.gapAt v g = G.gapAt w g ∧ G.gapAt v' g' = G.gapAt w g' →
      vert v.1 (gapCorner (G.pos v.1) v.2 g) = vert v'.1 (gapCorner (G.pos v'.1) v'.2 g') := by
    intro g g' w hl he
    rw [(G.gapAt_injective he.1).1, (G.gapAt_injective he.2).1, gapCorner_adj _ w.2 _ _ hl]
  rcases h with h | ⟨⟨w, k⟩, top, ha, hb⟩ | ⟨⟨w, k⟩, top, ha, hb⟩ | ⟨x, ha, hb⟩
  · obtain ⟨σ, s⟩ := v
    obtain ⟨k, c, top, i⟩ := g
    cases c
    · by_cases hk : k = 0
      · subst hk
        rw [G.joinGap_inner] at h
        obtain ⟨rfl, rfl⟩ := G.gapAt_injective h
        rw [gapCorner_inner]
      · obtain ⟨σ', k', hk', hf, i', hi', hj⟩ := G.exists_joinGap_leg σ s top hk i
        rw [hj] at h
        obtain ⟨rfl, rfl⟩ := G.gapAt_injective h
        obtain ⟨r, hr⟩ := exists_gapCorner_leg (G.pos σ) s k hk top i
        rw [hr, gapCorner_across _ (G.pos σ') s k k' hk hk' top i i' hi' r hr]
        exact (hglue _ _ _ _ hf r).symm
    · have hl : LocalGapAdj (G.pos σ) ⟨k, true, top, i⟩ (cornerAcross ⟨k, true, top, i⟩) :=
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      obtain ⟨rfl, rfl⟩ := G.gapAt_injective
        (show G.gapAt v' g' = G.gapAt (σ, s) (cornerAcross ⟨k, true, top, i⟩) from h)
      exact hloc _ hl ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := G.gapAt_injective (ha.trans (G.gapAt_congr w k false top
      (j := Fin.last _) (G.sidePoints_eq (w, k) false top)))
    obtain ⟨rfl, rfl⟩ := G.gapAt_injective (hb.trans (G.gapAt_congr v k true top (j := 0) rfl))
    exact hloc _ (Or.inl ⟨k, top, rfl, rfl⟩) ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := G.gapAt_injective (ha.trans (G.gapAt_congr w k true top
      (j := Fin.last _) (G.sidePoints_eq (w, k) true top)))
    obtain ⟨rfl, rfl⟩ :=
      G.gapAt_injective (hb.trans (G.gapAt_congr v (k + 1) false top (j := 0) rfl))
    exact hloc _ (Or.inr (Or.inl ⟨k, top, rfl, rfl⟩)) ⟨rfl, rfl⟩
  · obtain ⟨⟨w, p⟩, rfl⟩ := G.pointEquiv.symm.surjective x
    have hp := G.pointEquiv_chordPerm (G.pointEquiv.symm (w, p))
    rw [Equiv.apply_symm_apply] at hp
    rw [show (ofSystem G.dualSystem).chord (G.pointEquiv.symm (w, p)) =
      G.pointEquiv.symm (w, localChord (G.pos w.1) p) from (Equiv.eq_symm_apply _).2 hp] at hb
    obtain ⟨rfl, rfl⟩ := G.gapAt_injective (show G.gapAt v g =
      G.gapAt w ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.succ⟩ from ha)
    obtain ⟨rfl, rfl⟩ := G.gapAt_injective (show G.gapAt v' g' = G.gapAt v
      ⟨(localChord (G.pos v.1) p).1, (localChord (G.pos v.1) p).2.1,
        (localChord (G.pos v.1) p).2.2.1, (localChord (G.pos v.1) p).2.2.2.castSucc⟩ from hb)
    exact hloc _ (Or.inr (Or.inr (Or.inr ⟨p, rfl, rfl⟩))) ⟨rfl, rfl⟩

end Vertices

/-- The piece at a vertex of a tetrahedron. -/
def pieceAt (σ : Tet) (i : Fin 4) : Quot (ofSystem G.dualSystem).AreAdjacent :=
  Quot.mk _ (G.gapAt (σ, false) (gapRoot false i))

/-- A gap belongs to the piece at its vertex. -/
theorem mk_gapAt (σ : Tet) (s : Bool) (g : LocalGap) :
    Quot.mk _ (G.gapAt (σ, s) g) = G.pieceAt σ (gapCorner (G.pos σ) s g) := by
  induction hn : gapDepth (G.pos σ) g using Nat.strong_induction_on generalizing g with
  | _ n IH =>
    subst hn
    by_cases h0 : gapDepth (G.pos σ) g = 0
    · rw [eq_gapRoot_of_depth_eq_zero _ s g h0, gapCorner_gapRoot]
      cases s
      · rfl
      · obtain ⟨top, i, hi, hi'⟩ := gapRoot_inner true (gapCorner (G.pos σ) true g)
        rw [pieceAt, hi, show gapRoot false _ = _ from hi']
        exact Quot.sound (Or.inl (G.joinGap_inner σ true top i).symm)
    · obtain ⟨g', hadj, hlt⟩ := exists_localGapAdj_depth_lt _ g h0
      have hq : Quot.mk (ofSystem G.dualSystem).AreAdjacent (G.gapAt (σ, s) g) =
          Quot.mk _ (G.gapAt (σ, s) g') := by
        rcases hadj with h | h
        · exact Quot.sound (G.areAdjacent_gapAt h)
        · exact (Quot.sound (G.areAdjacent_gapAt h)).symm
      rw [hq, IH _ hlt g' rfl]
      congr 1
      rcases hadj with h | h
      · exact (gapCorner_adj _ s _ _ h).symm
      · exact gapCorner_adj _ s _ _ h

/-- Two tetrahedra on a triangle give one piece at each vertex of the triangle. -/
theorem pieceAt_glue {σ σ' : Tet} {j j' : Fin 4} (h : G.face σ j = G.face σ' j') (r : Fin 3) :
    G.pieceAt σ (j.succAbove r) = G.pieceAt σ' (j'.succAbove r) := by
  by_cases ho : isOut (G.pos σ) j = isOut (G.pos σ') j'
  · cases G.bijective_face.injective (a₁ := (σ, j)) (a₂ := (σ', j')) (Prod.ext h ho)
    rfl
  obtain ⟨s, k, hk, rfl⟩ := exists_legFace_eq (G.pos σ) j
  obtain ⟨i, hi⟩ := exists_gap_leg (G.pos σ) s k hk r
  obtain ⟨σ'', k', hk', hf, i', hi', hj⟩ := G.exists_joinGap_leg σ s false hk i
  have he : (σ'', legFace (G.pos σ'') (!s) k') = (σ', j') := by
    refine G.bijective_face.injective (Prod.ext (hf.trans h) ?_)
    change isOut _ _ = _
    rw [isOut_legFace _ _ _ hk']
    rw [isOut_legFace _ _ _ hk] at ho
    revert ho
    cases s <;> cases isOut (G.pos σ') j' <;> simp
  cases he
  rw [← hi, ← gapCorner_across _ (G.pos σ') s k k' hk hk' false i i' hi' r hi,
    ← G.mk_gapAt, ← G.mk_gapAt]
  exact Quot.sound (Or.inl hj.symm)

/-- **The pieces of the dual cellulation are the vertices**: with a name for the vertices of the
tetrahedra that the gluing respects, if the corners of tetrahedra at one vertex are connected
through common triangles at it, the surface cut along the curves has a piece for each vertex. -/
theorem natCard_quot_areAdjacent {U : Type*} (vert : Tet → Fin 4 → U)
    (hsurj : ∀ u, ∃ σ i, vert σ i = u)
    (hglue : ∀ σ σ' j j', G.face σ j = G.face σ' j' →
      ∀ r, vert σ (j.succAbove r) = vert σ' (j'.succAbove r))
    (hconn : ∀ χ : Tet → Fin 4 → Prop,
      (∀ σ σ' j j', G.face σ j = G.face σ' j' →
        ∀ r, χ σ (j.succAbove r) → χ σ' (j'.succAbove r)) →
      ∀ σ σ' i i', vert σ i = vert σ' i' → χ σ i → χ σ' i') :
    Nat.card (Quot (ofSystem G.dualSystem).AreAdjacent) = Nat.card U := by
  let f : (ofSystem G.dualSystem).Gap → U := fun a =>
    vert (G.gapEquiv a).1.1 (gapCorner (G.pos (G.gapEquiv a).1.1) (G.gapEquiv a).1.2
      (G.gapEquiv a).2)
  let q : Quot (ofSystem G.dualSystem).AreAdjacent → U := Quot.lift f fun a b h => by
    obtain ⟨v, g, rfl⟩ := G.exists_gapAt_eq a
    obtain ⟨v', g', rfl⟩ := G.exists_gapAt_eq b
    exact G.vert_eq_of_areAdjacent vert hglue h
  have hq : ∀ σ i, q (G.pieceAt σ i) = vert σ i := fun σ i =>
    (congrArg (vert σ) (gapCorner_gapRoot (G.pos σ) false i) :)
  have hrep : ∀ c : Quot (ofSystem G.dualSystem).AreAdjacent, ∃ σ i, c = G.pieceAt σ i := by
    refine Quot.ind fun a => ?_
    obtain ⟨⟨σ, s⟩, g, rfl⟩ := G.exists_gapAt_eq a
    exact ⟨σ, _, G.mk_gapAt σ s g⟩
  refine Nat.card_eq_of_bijective q ⟨fun a b h => ?_, fun u => ?_⟩
  · obtain ⟨σ, i, rfl⟩ := hrep a
    obtain ⟨σ', i', rfl⟩ := hrep b
    rw [hq, hq] at h
    refine (hconn (fun σ₁ i₁ => G.pieceAt σ₁ i₁ = G.pieceAt σ i) (fun σ₁ σ₂ j₁ j₂ hf r e => ?_)
      σ σ' i i' h rfl).symm
    exact (G.pieceAt_glue hf r).symm.trans e
  · obtain ⟨σ, i, rfl⟩ := hsurj u
    exact ⟨G.pieceAt σ i, hq σ i⟩

end LatticeConjectures.DualCellulation.Gluing
