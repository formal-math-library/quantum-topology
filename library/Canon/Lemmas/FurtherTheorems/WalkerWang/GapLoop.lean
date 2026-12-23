/-
Closed paths across the gaps between plaquette curves.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.OuterSurface
import Canon.Lemmas.FurtherTheorems.WalkerWang.SpanningEdges
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Closed paths across gaps

A closed path on the boundary surface of the thickened graph that meets no curve of a family runs
through the regions into which the curves cut the hexagons, and crosses the gaps between them.

## Main definitions

* `FurtherTheorems.WalkerWang.GapLoop`: closed paths that meet each region and each edge at most once.

## Main results

* `FurtherTheorems.WalkerWang.exists_gapLoop_of_joined`: a closed path across given gaps.
* `FurtherTheorems.WalkerWang.exists_potential`: if a function on darts adds up to zero along all of
  them, it is a difference.
-/

open CombinatorialMapB Equiv Function LatticeConjectures LatticeConjectures.PlaquetteCurves
  LatticeConjectures.SimplexGluing FurtherNotions.BoundaryStrings

namespace FurtherTheorems.WalkerWang

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- A closed path across gaps: it leaves a region across the gap `gap i` and comes to the region of
the gap `gap (i + 1)`. It meets no region and no edge twice and does not turn back. -/
structure GapLoop (n : ℕ) where
  /-- The gaps that are crossed, seen from the regions that are left. -/
  gap : Fin (n + 1) → L.Gap
  sameCycle : ∀ i, (cutTurn L).SameCycle (L.joinGap (gap i)) (gap (i + 1))
  eq_of_sameCycle : ∀ {i j}, (cutTurn L).SameCycle (gap i) (gap j) → i = j
  ne : ∀ i, gap (i + 1) ≠ L.joinGap (gap i)
  once : ∀ {i j}, (gap i).2.1 = false → (gap j).2.1 = false →
    Γ.edge (gap i).1 = Γ.edge (gap j).1 → i = j

variable {L}

/-- All gaps of a closed path are on one piece of the cut surface. -/
theorem GapLoop.piece_gap {n : ℕ} (c : GapLoop L n) (i : Fin (n + 1)) :
    Quot.mk L.AreAdjacent (c.gap i) = Quot.mk _ (c.gap (Fin.last n)) := by
  have hstep : ∀ i, Quot.mk L.AreAdjacent (c.gap (i + 1)) = Quot.mk _ (c.gap i) := fun i => by
    have h := (sup_sameCycle_iff L _ _).1
      ((le_sup_left : Perm.SameCycle.setoid (cutTurn L) ≤ _) (c.sameCycle i))
    have h' : Quot.mk L.AreAdjacent (c.gap i) = Quot.mk _ (L.joinGap (c.gap i)) :=
      Quot.sound (Or.inl rfl)
    exact h.symm.trans h'.symm
  have hzero : ∀ i, Quot.mk L.AreAdjacent (c.gap i) = Quot.mk _ (c.gap 0) := fun i => by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [← ih, ← hstep i.castSucc, Fin.coeSucc_eq_succ]
  rw [hzero, hzero (Fin.last n)]

/-- If the two sides of a gap `m` are joined across the gaps in `A`, then a path across different
regions closes up with `m`. -/
theorem exists_gapPath {A : Set L.Gap} (hA : ∀ g ∈ A, L.joinGap g ∈ A) {m : L.Gap}
    (h : ∀ r : Setoid L.Gap, (∀ g, r g (cutTurn L g)) → (∀ g ∈ A, r g (L.joinGap g)) →
      r (L.joinGap m) m) :
    ∃ (n : ℕ) (gap : Fin (n + 1) → L.Gap), gap (Fin.last n) = m ∧
      (∀ i ≠ Fin.last n, gap i ∈ A) ∧
      (∀ i, (cutTurn L).SameCycle (L.joinGap (gap i)) (gap (i + 1))) ∧
      ∀ i j, (cutTurn L).SameCycle (gap i) (gap j) → i = j := by
  classical
  let R := Quotient (Perm.SameCycle.setoid (cutTurn L))
  let region : L.Gap → R := Quotient.mk _
  let G : SimpleGraph R := SimpleGraph.fromRel fun a b =>
    ∃ g ∈ A, region g = a ∧ region (L.joinGap g) = b
  have hreach : G.Reachable (region (L.joinGap m)) (region m) :=
    h (G.reachableSetoid.comap region)
      (fun g => by
        have e : region g = region (cutTurn L g) := Quotient.sound ⟨1, rfl⟩
        exact (show G.Reachable _ _ from e ▸ SimpleGraph.Reachable.refl _))
      fun g hg => by
        by_cases e : region g = region (L.joinGap g)
        · exact (show G.Reachable _ _ from e ▸ SimpleGraph.Reachable.refl _)
        · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
            ⟨e, Or.inl ⟨g, hg, rfl, rfl⟩⟩)
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hstep : ∀ i : Fin p.length, ∃ g ∈ A, region g = p.getVert i ∧
      region (L.joinGap g) = p.getVert (i + 1) := fun i => by
    obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 (p.adj_getVert_succ i.isLt)
    · exact h
    · obtain ⟨g, hg, h₁, h₂⟩ := h
      exact ⟨L.joinGap g, hA g hg, h₂, by rw [joinGap_joinGap]; exact h₁⟩
  choose g hgA hg hg' using hstep
  let gap : Fin (p.length + 1) → L.Gap := Fin.lastCases m g
  have hlast : gap (Fin.last _) = m := Fin.lastCases_last ..
  have hcast : ∀ i : Fin p.length, gap i.castSucc = g i := fun i => Fin.lastCases_castSucc ..
  have hgap : ∀ i, region (gap i) = p.getVert i := fun i => by
    induction i using Fin.lastCases with
    | last => rw [hlast, Fin.val_last, p.getVert_length]
    | cast i => rw [hcast, hg]; rfl
  refine ⟨p.length, gap, hlast, fun i hi => ?_, fun i => ?_, fun i j hij => ?_⟩
  · induction i using Fin.lastCases with
    | last => exact absurd rfl hi
    | cast i => rw [hcast]; exact hgA i
  · refine Quotient.exact (s := Perm.SameCycle.setoid (cutTurn L)) ?_
    change region _ = region _
    rw [hgap]
    induction i using Fin.lastCases with
    | last => rw [hlast, Fin.last_add_one, Fin.val_zero, p.getVert_zero]
    | cast i => rw [hcast, hg', Fin.coeSucc_eq_succ, Fin.val_succ]
  · have h : region (gap i) = region (gap j) := Quotient.sound hij
    rw [hgap, hgap] at h
    exact Fin.ext (hp.getVert_injOn (Nat.lt_succ_iff.1 i.isLt) (Nat.lt_succ_iff.1 j.isLt) h)

/-- The two sides of a gap are on one edge or on one corner. -/
theorem joinGap_side : ∀ g : L.Gap,
    (L.joinGap g).2.1 = g.2.1 ∧ Γ.edge (L.joinGap g).1 = Γ.edge g.1
  | ⟨d, false, _, _⟩ => ⟨rfl, Γ.edge_flip_apply d⟩
  | ⟨_, true, _, _⟩ => ⟨rfl, rfl⟩

/-- Across the middle of an edge is its other dart. -/
theorem joinGap_dart : ∀ g : L.Gap, g.2.1 = false → (L.joinGap g).1 = Γ.flip g.1
  | ⟨_, false, _, _⟩, _ => rfl

/-- The gap next to the other end of a flag. -/
theorem sidedGap_otherEnd (f : L.Flag) : L.sidedGap ((L.change 0 f).1.1, (L.change 0 f).2) =
    L.joinGap (L.sidedGap (f.1.1, f.2)) := by
  rw [show L.change 0 = L.otherEnd from rfl, L.otherEnd_eq]
  obtain ⟨⟨x, hx⟩, s⟩ := f
  cases s
  · simp [sidedGap, joinGap_gapBefore, hx]
  · simp [sidedGap, joinGap_gapAfter, hx]

section Edges

variable {W : Type*} {γ : W → L.Gap} (hmid : ∀ y, (γ y).2.1 = false)
  (hinj : ∀ {y y'}, Γ.edge (γ y).1 = Γ.edge (γ y').1 → y = y')
include hmid hinj

/-- Let the gaps `γ y` be on different edges. If the gaps of `Y` and those of corners join the two
sides of another one of them, then a closed path runs across it and across these gaps. -/
theorem exists_gapLoop_of_joined {Y : Set W} {w : W} (hw : w ∉ Y)
    (h : ∀ r : Setoid (Quotient L.vertexPieceSetoid),
      (∀ y ∈ Y, r (L.vertexPiece (γ y)) (L.vertexPiece (L.joinGap (γ y)))) →
        r (L.vertexPiece (γ w)) (L.vertexPiece (L.joinGap (γ w)))) :
    ∃ (n : ℕ) (c : GapLoop L n), c.gap (Fin.last n) = γ w ∧ ∀ i, (c.gap i).2.1 = false →
      (c.gap i = γ w ∨ ∃ y ∈ Y, c.gap i = γ y ∨ c.gap i = L.joinGap (γ y)) := by
  let A : Set L.Gap := {g | g.2.1 = true ∨ ∃ y ∈ Y, g = γ y ∨ g = L.joinGap (γ y)}
  have hA : ∀ g ∈ A, L.joinGap g ∈ A := by
    rintro g (hg | ⟨y, hy, rfl | rfl⟩)
    · exact Or.inl ((joinGap_side g).1.trans hg)
    · exact Or.inr ⟨y, hy, Or.inr rfl⟩
    · exact Or.inr ⟨y, hy, Or.inl (joinGap_joinGap L _)⟩
  have hwA : γ w ∉ A := by
    rintro (hg | ⟨y, hy, hg | hg⟩)
    · exact Bool.false_ne_true ((hmid w).symm.trans hg)
    · exact hw (hinj (congrArg (fun g : L.Gap => Γ.edge g.1) hg) ▸ hy)
    · exact hw (hinj ((congrArg (fun g : L.Gap => Γ.edge g.1) hg).trans (joinGap_side _).2) ▸ hy)
  obtain ⟨n, gap, hlast, hgA, hsame, hsimple⟩ := exists_gapPath hA (m := γ w) fun r h₁ h₂ => by
    have hr : L.vertexPieceSetoid ≤ r := Setoid.eqvGen_le <| by
      rintro a b (hab | ⟨ha, rfl⟩)
      · exact Quotient.exact (apply_eq_of_sameCycle (g := Quotient.mk r)
          (fun g => (Quotient.sound (h₁ g)).symm) hab)
      · exact h₂ a (Or.inl ha)
    have hout : ∀ {a b}, r a b ↔ r.comap Quotient.out (L.vertexPiece a) (L.vertexPiece b) :=
      fun {a b} => by
        have ha := hr (Quotient.mk_out (s := L.vertexPieceSetoid) a)
        have hb := hr (Quotient.mk_out (s := L.vertexPieceSetoid) b)
        exact ⟨fun h => r.trans ha (r.trans h (r.symm hb)),
          fun h => r.trans (r.symm ha) (r.trans h hb)⟩
    exact r.symm (hout.2 (h _ fun y hy => hout.1 (h₂ _ (Or.inr ⟨y, hy, Or.inl rfl⟩))))
  have hmem : ∀ i, (gap i).2.1 = false →
      (gap i = γ w ∨ ∃ y ∈ Y, gap i = γ y ∨ gap i = L.joinGap (γ y)) := fun i hi => by
    by_cases h : i = Fin.last n
    · exact Or.inl (h ▸ hlast)
    · exact Or.inr ((hgA i h).resolve_left (by rw [hi]; exact Bool.false_ne_true))
  have hne : ∀ i, gap (i + 1) ≠ L.joinGap (gap i) := fun i h => by
    by_cases hi : i = Fin.last n
    · subst hi
      by_cases hj : Fin.last n + 1 = Fin.last n
      · exact joinGap_ne L _ (h.symm.trans (congrArg gap hj))
      · have := hA _ (hgA _ hj)
        rw [h, joinGap_joinGap, hlast] at this
        exact hwA this
    · by_cases hj : i + 1 = Fin.last n
      · refine hwA ?_
        rw [← hlast, ← hj, h]
        exact hA _ (hgA i hi)
      · have h₁ := hsame (i + 1)
        rw [h, joinGap_joinGap] at h₁
        have h₂ := congrArg Fin.val (hsimple _ _ h₁)
        rw [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hj),
          Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hi)] at h₂
        omega
  have hturn : ∀ {i j}, gap j = L.joinGap (gap i) → False := fun {i j} h => by
    have h₁ := hsame i
    rw [← h] at h₁
    exact hne i (hsimple _ _ h₁ ▸ h)
  refine ⟨n, ⟨gap, hsame, fun {i j} => hsimple i j, hne, fun {i j} hi hj hij => ?_⟩, hlast, hmem⟩
  have hmem' : ∀ i, (gap i).2.1 = false → ∃ y, gap i = γ y ∨ gap i = L.joinGap (γ y) := fun i hi =>
    (hmem i hi).elim (fun h => ⟨w, Or.inl h⟩) fun ⟨y, _, h⟩ => ⟨y, h⟩
  have hedge : ∀ {g y}, g = γ y ∨ g = L.joinGap (γ y) → Γ.edge g.1 = Γ.edge (γ y).1 := by
    rintro g y (rfl | rfl)
    exacts [rfl, (joinGap_side _).2]
  obtain ⟨y, hy⟩ := hmem' i hi
  obtain ⟨y', hy'⟩ := hmem' j hj
  obtain rfl := hinj ((hedge hy).symm.trans (hij.trans (hedge hy')))
  rcases hy with hy | hy <;> rcases hy' with hy' | hy'
  · exact hsimple i j (by rw [hy, hy'])
  · exact (hturn (by rw [hy, hy'] : gap j = L.joinGap (gap i))).elim
  · exact (hturn (by rw [hy, hy'] : gap i = L.joinGap (gap j))).elim
  · exact hsimple i j (by rw [hy, hy'])

/-- Let an antisymmetric function on darts add up to zero along all closed paths across gaps `γ y`
and gaps of corners. Then it is the difference of a function across these gaps. -/
theorem exists_potential [Finite W] {m : D → ℤ} (hm : ∀ d, m (Γ.flip d) = -m d)
    (h : ∀ (n : ℕ) (c : GapLoop L n), (c.gap (Fin.last n)).2.1 = false →
      (∀ i, (c.gap i).2.1 = false → ∃ y, c.gap i = γ y ∨ c.gap i = L.joinGap (γ y)) →
        ∑ i, (if (c.gap i).2.1 then 0 else m (c.gap i).1) = 0) :
    ∃ u : Quotient L.vertexPieceSetoid → ℤ, ∀ y,
      u (L.vertexPiece (L.joinGap (γ y))) = u (L.vertexPiece (γ y)) + m (γ y).1 := by
  classical
  have := Fintype.ofFinite W
  suffices ∀ Y : Finset W, ∃ u : Quotient L.vertexPieceSetoid → ℤ, ∀ y ∈ Y,
      u (L.vertexPiece (L.joinGap (γ y))) = u (L.vertexPiece (γ y)) + m (γ y).1 by
    obtain ⟨u, hu⟩ := this Finset.univ
    exact ⟨u, fun y => hu y (Finset.mem_univ y)⟩
  intro Y
  induction Y using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert w Y hw ih =>
    obtain ⟨u, hu⟩ := ih
    by_cases hr : ∀ r : Setoid (Quotient L.vertexPieceSetoid),
      (∀ y ∈ Y, r (L.vertexPiece (γ y)) (L.vertexPiece (L.joinGap (γ y)))) →
        r (L.vertexPiece (γ w)) (L.vertexPiece (L.joinGap (γ w)))
    · obtain ⟨n, c, hlast, hc⟩ := exists_gapLoop_of_joined hmid hinj (Y := Y) hw hr
      refine ⟨u, Finset.forall_mem_insert _ _ _ |>.2 ⟨?_, hu⟩⟩
      have hsum := h n c (hlast ▸ hmid w) fun i hi => (hc i hi).elim (fun h => ⟨w, Or.inl h⟩)
        fun ⟨y, _, h⟩ => ⟨y, h⟩
      have hnext : ∀ i, L.vertexPiece (c.gap (i + 1)) = L.vertexPiece (L.joinGap (c.gap i)) :=
        fun i => (Quotient.sound (s := L.vertexPieceSetoid)
          (Relation.EqvGen.rel _ _ (Or.inl (c.sameCycle i)))).symm
      have hcycle : ∑ i, (u (L.vertexPiece (c.gap (i + 1))) - u (L.vertexPiece (c.gap i))) = 0 := by
        rw [Finset.sum_sub_distrib, sub_eq_zero]
        exact Equiv.sum_comp (Equiv.addRight 1) fun i => u (L.vertexPiece (c.gap i))
      replace hsum := hsum.trans hcycle.symm
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single (Fin.last n) (fun i _ hi => ?_) (by simp), hnext, hlast,
        if_neg (by simp [hmid])] at hsum
      · linarith
      · rw [hnext]
        cases hg : (c.gap i).2.1
        · obtain hw | ⟨y, hy, hy' | hy'⟩ := hc i hg
          · exact absurd (c.eq_of_sameCycle (by rw [hw, hlast])) hi
          · rw [hy', hu y hy]
            simp
          · rw [hy', joinGap_joinGap, hu y hy, joinGap_dart _ (hmid y), hm]
            simp
        · simp [L.vertexPiece_joinGap _ hg]
    · push Not at hr
      obtain ⟨r, hr, hrw⟩ := hr
      let t := u (L.vertexPiece (γ w)) + m (γ w).1 - u (L.vertexPiece (L.joinGap (γ w)))
      refine ⟨fun q => u q + if r (L.vertexPiece (L.joinGap (γ w))) q then t else 0,
        Finset.forall_mem_insert _ _ _ |>.2 ⟨?_, fun y hy => ?_⟩⟩
      · dsimp only
        rw [if_pos (r.refl _), if_neg fun h => hrw (r.symm h)]
        ring
      · dsimp only
        rw [hu y hy, add_right_comm]
        refine congrArg (_ + · + _) (if_congr ?_ rfl rfl)
        exact ⟨fun h => r.trans h (r.symm (hr y hy)), fun h => r.trans h (hr y hy)⟩

end Edges

end FurtherTheorems.WalkerWang
