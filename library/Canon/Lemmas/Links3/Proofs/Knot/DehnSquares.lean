/-
The square complexes of the proof about alternating links and the official ones.
-/
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Knot.Menasco.DehnPeripheral
import Canon.Lemmas.Links3.Topology.SquareComplex
import Canon.Published3.LinkDiagram.BigonRing
import Canon.Published3.LinkDiagram.DehnComplex

/-!
# The Dehn complex of the proof about alternating links

The proof that an alternating link is hyperbolic describes a square complex with two vertices, and
with white and black edges that alternate around its squares, by the corners of the squares
(`Knot.Menasco.SquareData`).  This file compares the description with the official square complexes,
for every such complex and for the Dehn complex of a diagram.

## Main definitions

* `Published3.Links.DehnSquares.IsCornerData`: the corners of a square complex, as the proof
  describes them.

## Main results

* `Published3.Links.DehnSquares.exists_squareData_iff`: a square complex with two vertices has such
  a description exactly when it is a nonpositively curved VH-complex.
* `Published3.Links.DehnSquares.exists_squareComplex_iff`: every description belongs to a square
  complex, unless a square is folded by a half turn.
* `Published3.Links.DehnSquares.squareData_dehnComplex`,
  `Published3.Links.DehnSquares.arcData_dehnComplex`: the square complex of a diagram in the proof
  is the official Dehn complex.
* `Published3.Links.DehnSquares.isNecklace_iff`: the exceptional diagrams of the proof are the
  official rings of bigons.
-/

namespace Published3.Links.DehnSquares

open Diagram Knot.Menasco

universe u

variable {P E Q H V K : Type*}

/-- `S` describes the corners of the square complex `X`.  Here `v` names the vertices, `g` names the
edges and gives them their colours, and `e (q, i)` is the corner between the sides `i` and `i + 1`
of the square `q`.  The side `i + 1` begins at the vertex of this corner; it is the white or the
black edge there, and it leads to the next corner of the square. -/
structure IsCornerData (S : SquareData H V K) (X : SquareComplex P E Q) (v : P → Bool)
    (g : E → H ⊕ V) (e : Q × ZMod 4 → K) : Prop where
  side_eq : ∀ q i, S.side (e (q, i)) = v (X.ends (X.side q (i + 1)).1 (X.side q (i + 1)).2)
  edge_eq : ∀ q i,
    g (X.side q (i + 1)).1 = .inl (S.wh (e (q, i))) ∧ e (q, i + 1) = S.nw (e (q, i)) ∨
      g (X.side q (i + 1)).1 = .inr (S.bl (e (q, i))) ∧ e (q, i + 1) = S.nb (e (q, i))

namespace IsCornerData

variable {S : SquareData H V K} {X : SquareComplex P E Q} {v : P → Bool} {g : E → H ⊕ V}
  {e : Q × ZMod 4 → K}

/-- At every corner a white and a black edge meet. -/
theorem edges_eq (h : IsCornerData S X v g e) (he : Function.Injective e) (q : Q) (i : ZMod 4) :
    (g (X.side q i).1 = .inl (S.wh (e (q, i))) ∧ e (q, i - 1) = S.nw (e (q, i)) ∧
        g (X.side q (i + 1)).1 = .inr (S.bl (e (q, i))) ∧ e (q, i + 1) = S.nb (e (q, i))) ∨
      (g (X.side q i).1 = .inr (S.bl (e (q, i))) ∧ e (q, i - 1) = S.nb (e (q, i)) ∧
        g (X.side q (i + 1)).1 = .inl (S.wh (e (q, i))) ∧ e (q, i + 1) = S.nw (e (q, i))) := by
  have hne : e (q, i + 1) ≠ e (q, i - 1) := fun h0 =>
    (by decide : ∀ j : ZMod 4, j + 1 ≠ j - 1) i (Prod.ext_iff.1 (he h0)).2
  have h1 := h.edge_eq q (i - 1)
  rw [sub_add_cancel] at h1
  rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : e (q, i - 1) = S.nw (e (q, i)) := by rw [h2, S.nw_nw]
    have h4 : S.wh (e (q, i)) = S.wh (e (q, i - 1)) := by rw [h2, S.wh_nw]
    refine .inl ⟨by rw [h1, h4], h3, ?_⟩
    exact (h.edge_eq q i).resolve_left fun h5 => hne (h5.2.trans h3.symm)
  · have h3 : e (q, i - 1) = S.nb (e (q, i)) := by rw [h2, S.nb_nb]
    have h4 : S.bl (e (q, i)) = S.bl (e (q, i - 1)) := by rw [h2, S.bl_nb]
    refine .inr ⟨by rw [h1, h4], h3, ?_⟩
    exact (h.edge_eq q i).resolve_right fun h5 => hne (h5.2.trans h3.symm)

end IsCornerData

/-- **Corner data and VH-complexes.**  Let `X` be a square complex with two vertices in which every
edge leads from the one to the other, and let its edges be divided into white and black ones.  The
proof can describe it by its corners exactly when it is a VH-complex, with the black edges as the
vertical ones, and nonpositively curved. -/
theorem exists_squareData_iff (X : SquareComplex P E Q) (v : P ≃ Bool) (g : E ≃ H ⊕ V)
    (hX : ∀ x b, v (X.ends x !b) = !v (X.ends x b)) :
    (∃ S : SquareData H V (Q × ZMod 4), IsCornerData S X v g id) ↔
      X.IsVH (fun x => (g x).isRight = true) ∧ X.IsNonpositivelyCurved := by
  -- an end of an edge is known from the edge and the vertex
  let m : E × Bool → (H ⊕ V) × Bool := fun a => (g a.1, v (X.ends a.1 a.2))
  have hm : Function.Injective m := by
    rintro ⟨x, b⟩ ⟨y, c⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain rfl : x = y := g.injective h1
    refine Prod.ext rfl ?_
    by_contra hbc
    obtain rfl : c = !b := Bool.eq_not_iff.2 (Ne.symm hbc)
    have h3 : v (X.ends x b) = v (X.ends x !b) := h2
    rw [hX] at h3
    exact Bool.self_ne_not _ h3
  constructor
  · rintro ⟨S, h⟩
    have hVH : X.IsVH (fun x => (g x).isRight = true) := by
      refine SquareComplex.isVH_iff.2 fun q i => ?_
      rcases h.edges_eq Function.injective_id q i with ⟨h1, -, h2, -⟩ | ⟨h1, -, h2, -⟩ <;>
        simp [h1, h2]
    refine ⟨hVH, hVH.isNonpositivelyCurved_iff.2 fun c c' a b hc hc' => ?_⟩
    have key : ∀ c a b, X.link.IsLink c a b →
        s(m a, m b) = s((.inl (S.wh c), S.side c), (.inr (S.bl c), S.side c)) := by
      rintro ⟨q, i⟩ a b hab
      have h0 : s(a, b) = s(((X.side q i).1, !(X.side q i).2), X.side q (i + 1)) := hab
      have h1 : s(m a, m b) = s(m ((X.side q i).1, !(X.side q i).2), m (X.side q (i + 1))) :=
        congrArg (Sym2.map m) h0
      have h2 : v (X.ends (X.side q (i + 1)).1 (X.side q (i + 1)).2) = S.side (q, i) :=
        (h.side_eq q i).symm
      have h3 : v (X.ends (X.side q i).1 !(X.side q i).2) = S.side (q, i) := by
        rw [← h2, X.ends_side]
      rw [h1]
      show s((g (X.side q i).1, v (X.ends (X.side q i).1 !(X.side q i).2)),
        (g (X.side q (i + 1)).1, v (X.ends (X.side q (i + 1)).1 (X.side q (i + 1)).2))) = _
      rw [h2, h3]
      rcases h.edges_eq Function.injective_id q i with ⟨h4, -, h5, -⟩ | ⟨h4, -, h5, -⟩
      · rw [h4, h5]
        rfl
      · rw [h4, h5]
        exact Sym2.eq_swap
    have h1 := (key c a b hc).symm.trans (key c' a b hc')
    simp only [Sym2.eq_iff, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
      or_false] at h1
    exact S.ext _ _ h1.1.2 h1.1.1 h1.2.1
  · rintro ⟨hVH, hN⟩
    let o : Q × ZMod 4 → Bool := fun c => (g (X.side c.1 c.2).1).isRight
    have ho : ∀ q i, o (q, i + 1) = !o (q, i) := fun q i => by
      have := SquareComplex.isVH_iff.1 hVH q i
      show (g (X.side q (i + 1)).1).isRight = !(g (X.side q i).1).isRight
      revert this
      cases (g (X.side q (i + 1)).1).isRight <;> cases (g (X.side q i).1).isRight <;> simp
    have ho' : ∀ q i, o (q, i - 1) = !o (q, i) := fun q i => by
      have := ho q (i - 1)
      rw [sub_add_cancel] at this
      rw [this, Bool.not_not]
    have hex : ∀ c : Q × ZMod 4, ∃ p : H × V,
        (o c = true ∧ g (X.side c.1 c.2).1 = .inr p.2 ∧
          g (X.side c.1 (c.2 + 1)).1 = .inl p.1) ∨
        (o c = false ∧ g (X.side c.1 c.2).1 = .inl p.1 ∧
          g (X.side c.1 (c.2 + 1)).1 = .inr p.2) := by
      rintro ⟨q, i⟩
      have h1 := ho q i
      simp only [o] at h1 ⊢
      cases h2 : g (X.side q i).1 <;> cases h3 : g (X.side q (i + 1)).1 <;>
        simp_all
    choose p hp using hex
    let s : Q × ZMod 4 → Bool := fun c =>
      v (X.ends (X.side c.1 (c.2 + 1)).1 (X.side c.1 (c.2 + 1)).2)
    have hs : ∀ q i, s (q, i + 1) = !s (q, i) := fun q i => by
      show v (X.ends (X.side q (i + 1 + 1)).1 (X.side q (i + 1 + 1)).2) = _
      rw [X.ends_side, hX]
    have hs' : ∀ q i, s (q, i - 1) = !s (q, i) := fun q i => by
      have := hs q (i - 1)
      rw [sub_add_cancel] at this
      rw [this, Bool.not_not]
    let nb : Q × ZMod 4 → Q × ZMod 4 := fun c => if o c then (c.1, c.2 - 1) else (c.1, c.2 + 1)
    let nw : Q × ZMod 4 → Q × ZMod 4 := fun c => if o c then (c.1, c.2 + 1) else (c.1, c.2 - 1)
    refine ⟨{
      side := s
      wh := fun c => (p c).1
      bl := fun c => (p c).2
      nb := nb
      nw := nw
      nb_nb := ?_
      nw_nw := ?_
      nb_nw := ?_
      bl_nb := ?_
      wh_nw := ?_
      side_nb := ?_
      side_nw := ?_
      ext := ?_ }, fun _ _ => rfl, ?_⟩
    · rintro ⟨q, i⟩
      cases h : o (q, i) <;> simp [nb, h, ho, ho']
    · rintro ⟨q, i⟩
      cases h : o (q, i) <;> simp [nw, h, ho, ho']
    · rintro ⟨q, i⟩
      have h4 : i - 1 - 1 = i + 1 + 1 := (by decide : ∀ j : ZMod 4, j - 1 - 1 = j + 1 + 1) i
      cases h : o (q, i) <;> simp [nb, nw, h, ho, ho', h4]
    · rintro ⟨q, i⟩
      rcases hp (q, i) with ⟨h, h1, -⟩ | ⟨h, -, h1⟩
      · have h2 := (hp (q, i - 1)).resolve_left fun h0 => by simp [ho', h] at h0
        rw [sub_add_cancel, h1] at h2
        simpa [nb, h] using (Sum.inr_injective h2.2.2).symm
      · have h2 := (hp (q, i + 1)).resolve_right fun h0 => by simp [ho, h] at h0
        rw [h1] at h2
        simpa [nb, h] using (Sum.inr_injective h2.2.1).symm
    · rintro ⟨q, i⟩
      rcases hp (q, i) with ⟨h, -, h1⟩ | ⟨h, h1, -⟩
      · have h2 := (hp (q, i + 1)).resolve_left fun h0 => by simp [ho, h] at h0
        rw [h1] at h2
        simpa [nw, h] using (Sum.inl_injective h2.2.1).symm
      · have h2 := (hp (q, i - 1)).resolve_right fun h0 => by simp [ho', h] at h0
        rw [sub_add_cancel, h1] at h2
        simpa [nw, h] using (Sum.inl_injective h2.2.2).symm
    · rintro ⟨q, i⟩
      cases h : o (q, i) <;> simp [nb, h, hs, hs']
    · rintro ⟨q, i⟩
      cases h : o (q, i) <;> simp [nw, h, hs, hs']
    · have key : ∀ c : Q × ZMod 4,
          s(m ((X.side c.1 c.2).1, !(X.side c.1 c.2).2), m (X.side c.1 (c.2 + 1))) =
            s((.inl (p c).1, s c), (.inr (p c).2, s c)) := by
        rintro ⟨q, i⟩
        have h3 : v (X.ends (X.side q i).1 !(X.side q i).2) = s (q, i) := by
          rw [← X.ends_side]
        show s((g (X.side q i).1, v (X.ends (X.side q i).1 !(X.side q i).2)),
          (g (X.side q (i + 1)).1, s (q, i))) = _
        rw [h3]
        rcases hp (q, i) with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
        · rw [h1, h2]
          exact Sym2.eq_swap
        · rw [h1, h2]
      intro c c' h1 h2 h3
      have h4 := (key c).trans (by rw [h1, h2, h3, ← key c'] : _ = _)
      exact hN.1 c c' _ _ rfl (Sym2.map.injective hm h4)
    · intro q i
      rcases hp (q, i) with ⟨h, -, h1⟩ | ⟨h, -, h1⟩
      · exact .inl ⟨h1, by simp [nw, h]⟩
      · exact .inr ⟨h1, by simp [nb, h]⟩

/-- **Every description belongs to a square complex**, with the edges of the description, if no
square is folded by a half turn: the corners next to a corner, along its black and along its white
edge, are different. -/
theorem exists_squareComplex_iff {K : Type u} (S : SquareData H V K) :
    (∃ (Q : Type u) (X : SquareComplex Bool (H ⊕ V) Q) (e : Q × ZMod 4 ≃ K),
      (∀ x b, X.ends x b = b) ∧ IsCornerData S X id id e) ↔ ∀ k, S.nb k ≠ S.nw k := by
  constructor
  · rintro ⟨Q, X, e, -, h⟩ k hk
    obtain ⟨⟨q, i⟩, rfl⟩ := e.surjective k
    have h0 : e (q, i + 1) = e (q, i - 1) := by
      rcases h.edges_eq e.injective q i with ⟨-, h1, -, h2⟩ | ⟨-, h1, -, h2⟩
      · rw [h1, h2, hk]
      · rw [h1, h2, hk]
    exact (by decide : ∀ j : ZMod 4, j + 1 ≠ j - 1) i (Prod.ext_iff.1 (e.injective h0)).2
  · intro hne
    -- the squares are the orbits of the corners
    let st : Setoid K :=
      { r := fun k k' => k' = k ∨ k' = S.nb k ∨ k' = S.nw k ∨ k' = S.nb (S.nw k)
        iseqv :=
          { refl := fun k => .inl rfl
            symm := by
              rintro k k' (rfl | rfl | rfl | rfl)
              · exact .inl rfl
              · exact .inr (.inl (S.nb_nb k).symm)
              · exact .inr (.inr (.inl (S.nw_nw k).symm))
              · exact .inr (.inr (.inr (by rw [← S.nb_nw, S.nb_nb, S.nw_nw])))
            trans := by
              rintro k k' k'' (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
                simp [S.nb_nb, S.nw_nw, ← S.nb_nw] } }
    let turn : K → ZMod 4 → K := fun k i =>
      if i = 0 then k else if i = 1 then S.nb k else if i = 2 then S.nb (S.nw k) else S.nw k
    have h4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    have e1 : ∀ k, turn k 1 = S.nb k := fun k => rfl
    have e2 : ∀ k, turn k 2 = S.nb (S.nw k) := fun k => rfl
    have e3 : ∀ k, turn k 3 = S.nw k := fun k => rfl
    have hst : ∀ k i, st k (turn k i) := by
      intro k i
      obtain rfl | rfl | rfl | rfl := h4 i
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr rfl))
      · exact .inr (.inr (.inl rfl))
    have hturn : ∀ k, Function.Injective (turn k) := by
      have hb : ∀ k, S.nb k ≠ k := fun k h =>
        Bool.not_ne_self _ ((S.side_nb k).symm.trans (by rw [h]))
      have hw : ∀ k, S.nw k ≠ k := fun k h =>
        Bool.not_ne_self _ ((S.side_nw k).symm.trans (by rw [h]))
      have hbw : ∀ k, S.nb (S.nw k) ≠ k := fun k h => hne k (by rw [← h, S.nb_nb, h])
      have hbb : ∀ k, S.nb (S.nw k) ≠ S.nb k := fun k h =>
        hw k (by rw [← S.nb_nb (S.nw k), h, S.nb_nb])
      intro k i j hij
      obtain rfl | rfl | rfl | rfl := h4 i <;> obtain rfl | rfl | rfl | rfl := h4 j
      all_goals first
        | rfl
        | exact absurd hij (hb k)
        | exact absurd hij.symm (hb k)
        | exact absurd hij (hw k)
        | exact absurd hij.symm (hw k)
        | exact absurd hij (hbw k)
        | exact absurd hij.symm (hbw k)
        | exact absurd hij (hbb k)
        | exact absurd hij.symm (hbb k)
        | exact absurd hij (hne k)
        | exact absurd hij.symm (hne k)
        | exact absurd hij (hb _)
        | exact absurd hij.symm (hb _)
    let e : Quotient st × ZMod 4 → K := fun c => turn c.1.out c.2
    have hq : ∀ c, Quotient.mk st (e c) = c.1 := fun c =>
      (Quotient.sound (hst c.1.out c.2)).symm.trans (Quotient.out_eq c.1)
    have he : Function.Bijective e := by
      constructor
      · intro c c' h
        have h1 : c.1 = c'.1 := by rw [← hq c, h, hq c']
        refine Prod.ext h1 (hturn c.1.out ?_)
        show e c = turn c.1.out c'.2
        rw [h, h1]
      · intro k
        obtain h | h | h | h := Quotient.mk_out (s := st) k
        · exact ⟨(⟦k⟧, 0), h.symm⟩
        · exact ⟨(⟦k⟧, 1), h.symm⟩
        · exact ⟨(⟦k⟧, 3), h.symm⟩
        · exact ⟨(⟦k⟧, 2), h.symm⟩
    have hside : ∀ k i, S.side (turn k (i + 1)) = !S.side (turn k i) := by
      intro k i
      obtain rfl | rfl | rfl | rfl := h4 i
      · exact S.side_nb k
      · show S.side (S.nb (S.nw k)) = !S.side (S.nb k)
        rw [S.nb_nw, S.side_nw]
      · show S.side (S.nw k) = !S.side (S.nb (S.nw k))
        rw [S.side_nb, Bool.not_not]
      · show S.side k = !S.side (S.nw k)
        rw [S.side_nw, Bool.not_not]
    refine ⟨Quotient st, {
      ends := fun _ b => b
      side := fun q i => (if i = 1 ∨ i = 3 then .inr (S.bl (e (q, i - 1))) else
        .inl (S.wh (e (q, i - 1))), S.side (e (q, i - 1)))
      ends_side := fun q i => ?_ }, Equiv.ofBijective e he, fun _ _ => rfl, fun q i => ?_,
      fun q i => ?_⟩
    · show S.side (turn _ (i + 1 - 1)) = !S.side (turn _ (i - 1))
      rw [← hside, sub_add_cancel, add_sub_cancel_right]
    · show S.side (turn _ i) = S.side (turn _ (i + 1 - 1))
      rw [add_sub_cancel_right]
    · show (if i + 1 = 1 ∨ i + 1 = 3 then (.inr (S.bl (turn q.out (i + 1 - 1))) : H ⊕ V) else
          .inl (S.wh (turn q.out (i + 1 - 1)))) = .inl (S.wh (turn q.out i)) ∧
          turn q.out (i + 1) = S.nw (turn q.out i) ∨
        (if i + 1 = 1 ∨ i + 1 = 3 then (.inr (S.bl (turn q.out (i + 1 - 1))) : H ⊕ V) else
          .inl (S.wh (turn q.out (i + 1 - 1)))) = .inr (S.bl (turn q.out i)) ∧
          turn q.out (i + 1) = S.nb (turn q.out i)
      rw [add_sub_cancel_right]
      obtain rfl | rfl | rfl | rfl := h4 i
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, S.nb_nw _⟩
      · exact .inr ⟨rfl, (S.nb_nb _).symm⟩
      · exact .inl ⟨rfl, (S.nw_nw _).symm⟩

/-! ### The Dehn complex of a diagram -/

variable {D : PD}

/-- **The square complex of a prime alternating diagram in the proof is the official Dehn
complex**, if the diagram has no circles without crossings.  The squares have the same corners: the
corner `(c, i)` of the Dehn complex is the end `(c, i + 1)` of an arc.  An edge is a region, and the
proof gives it the colour of its corners; it also lists the region in the other colour, as an edge
at which no square lies.  The vertex below the diagram is `true` in the proof and `false` in the
official complex. -/
theorem squareData_dehnComplex (hp : D.IsPrime) (ha : D.IsAlternating) (h0 : D.loops = 0) :
    ∃ g : LinkDiagram.Region D → Knot.Menasco.Region D ⊕ Knot.Menasco.Region D,
      Function.Injective g ∧ (∀ d, g (LinkDiagram.regionAt D d) = letter D d) ∧
        IsCornerData (squareData D hp) (LinkDiagram.dehnComplex D) not g
          fun c => (c.1, c.2 + 1) := by
  have hg : ∀ d d' : D.Dart, D.nextCorner.SameCycle d d' → letter D d = letter D d' := by
    intro d d' h
    simp only [letter, ha.isOver_eq_of_sameCycle h,
      (Quotient.sound h : (⟦d⟧ : Knot.Menasco.Region D) = ⟦d'⟧)]
  have hl : ∀ _ : Fin D.loops, False := fun j => (Fin.cast h0 j).elim0
  have hsurj : ∀ r, ∃ d, LinkDiagram.regionAt D d = r := fun r =>
    (LinkDiagram.exists_regionAt_or_loopSide r).resolve_right fun ⟨j, _⟩ => hl j
  refine ⟨Sum.elim (Quotient.lift (letter D) hg) fun p => (hl p.1).elim, ?_, fun d => rfl,
    fun c i => ?_, fun c i => ?_⟩
  · intro r r' h
    obtain ⟨d, rfl⟩ := hsurj r
    obtain ⟨d', rfl⟩ := hsurj r'
    have h1 : letter D d = letter D d' := h
    have h2 : (⟦d⟧ : Knot.Menasco.Region D) = ⟦d'⟧ := by
      unfold letter at h1
      split at h1 <;> split at h1 <;> simp_all
    exact LinkDiagram.regionAt_eq_iff.2 (Quotient.exact h2)
  · show D.isOver (c, i + 1) = !!D.isOver (c, i + 1)
    rw [Bool.not_not]
  · show letter D (c, i + 1 + 1) = _ ∧ _ ∨ letter D (c, i + 1 + 1) = _ ∧ _
    have h1 : D.isOver (c, i + 1 + 1) = !D.isOver (c, i + 1) := D.isOver_rot c (i + 1)
    cases h : D.isOver (c, i + 1)
    · exact .inl (by simp [letter, squareData, h, h1, PD.rot])
    · exact .inr (by simp [letter, squareData, h, h1, PD.rot])

variable (hc : D.IsConnected) (hr : D.IsReduced) (ha : D.IsAlternating) (hp : D.IsPrime)

/-- **The square complex with its arcs.**  The proof also pairs the corners at the two vertices, as
the two ends of one arc.  In the official Dehn complex these are the two corners that lie between
the same two edges, one at either end of them. -/
theorem arcData_dehnComplex (d₀ : D.Dart) :
    (∃ g : LinkDiagram.Region D → Knot.Menasco.Region D ⊕ Knot.Menasco.Region D,
      Function.Injective g ∧ (∀ d, g (LinkDiagram.regionAt D d) = letter D d) ∧
        IsCornerData (arcData D hc hr ha hp d₀).toSquareData (LinkDiagram.dehnComplex D) not g
          fun c => (c.1, c.2 + 1)) ∧
      ∀ c c' : D.Crossing × ZMod 4,
        (arcData D hc hr ha hp d₀).mate (c.1, c.2 + 1) = (c'.1, c'.2 + 1) ↔
          ∀ a b, (LinkDiagram.dehnComplex D).link.IsLink c a b →
            (LinkDiagram.dehnComplex D).link.IsLink c' (a.1, !a.2) (b.1, !b.2) := by
  refine ⟨squareData_dehnComplex hp ha
    (hc.elim (fun h => (Fin.cast h.1 d₀.1).elim0) fun h => h.1), ?_⟩
  have hlink : ∀ (c : D.Crossing × ZMod 4) (a b : LinkDiagram.Region D × Bool),
      (LinkDiagram.dehnComplex D).link.IsLink c a b ↔
        s(a, b) = s((LinkDiagram.regionAt D (c.1, c.2 + 1), !D.isOver (c.1, c.2 + 1)),
          (LinkDiagram.regionAt D (D.edge (c.1, c.2 + 1)), !D.isOver (c.1, c.2 + 1))) := by
    rintro ⟨x, i⟩ a b
    have h1 : LinkDiagram.regionAt D (x, i + 1 + 1) =
        LinkDiagram.regionAt D (D.edge (x, i + 1)) :=
      (LinkDiagram.regionAt_eq_iff.2 ⟨1, by rw [zpow_one, PD.nextCorner_edge]; rfl⟩).symm
    show s(a, b) = s((LinkDiagram.regionAt D (x, i + 1), !!D.isOver (x, i)),
      (LinkDiagram.regionAt D (x, i + 1 + 1), !D.isOver (x, i + 1))) ↔ _
    rw [h1, D.isOver_rot]
  rintro c c'
  simp only [hlink]
  show D.edge (c.1, c.2 + 1) = (c'.1, c'.2 + 1) ↔ _
  generalize ((c.1, c.2 + 1) : D.Dart) = d
  generalize ((c'.1, c'.2 + 1) : D.Dart) = d'
  constructor
  · rintro rfl a b h
    have h1 := congrArg (Sym2.map fun x : LinkDiagram.Region D × Bool => (x.1, !x.2)) h
    rw [D.edge_edge, ha]
    exact h1.trans Sym2.eq_swap
  · intro h
    have h1 := h _ _ rfl
    simp only [Sym2.eq_iff, Prod.mk.injEq, LinkDiagram.regionAt_eq_iff, Bool.not_not] at h1
    rcases h1 with ⟨⟨h1, h2⟩, h3, -⟩ | ⟨⟨h1, -⟩, h3, -⟩
    · rw [hp.2 d d' h1 h3] at h2
      exact absurd h2.symm (Bool.not_ne_self _)
    · exact (hp.2 (D.edge d) d' h3 (by rwa [D.edge_edge])).symm

/-- **The exceptional diagrams of the proof are the official rings of bigons.** -/
theorem isNecklace_iff (d₀ : D.Dart) :
    (arcData D hc hr ha hp d₀).IsNecklace ↔ LinkDiagram.IsBigonRing D := by
  set S := arcData D hc hr ha hp d₀
  -- the regions of one colour have the corners of one kind
  let f : Bool → D.Dart → D.Dart := fun o k =>
    if D.isOver k = o then (k.1, k.2 - 1) else D.rot k
  have hnb : ∀ k, S.nb k = f false k := fun k => by
    cases h : D.isOver k <;> simp [S, arcData, squareData, f, h]
  have hnw : ∀ k, S.nw k = f true k := fun k => by
    cases h : D.isOver k <;> simp [S, arcData, squareData, f, h]
  have hB : S.BlackBigons ↔ ∀ k, D.edge (f false k) = f false (D.edge k) :=
    forall_congr' fun k => by
      rw [← hnb, ← hnb]
      rfl
  have hW : S.transpose.BlackBigons ↔ ∀ k, D.edge (f true k) = f true (D.edge k) :=
    forall_congr' fun k => by
      rw [← hnw, ← hnw]
      rfl
  have hf : ∀ o, (∀ k, D.edge (f o k) = f o (D.edge k)) ↔
      ∀ d, D.isOver d = o → D.nextCorner (D.nextCorner d) = d := by
    intro o
    have h0 : ∀ x y : D.Dart, D.rot x = y ↔ x = (y.1, y.2 - 1) := fun x y => by
      constructor
      · rintro rfl
        simp [PD.rot]
      · rintro rfl
        simp [PD.rot]
    have h1 : ∀ k, D.isOver k = o → f o k = (k.1, k.2 - 1) := fun k h => if_pos h
    have h2 : ∀ k, D.isOver k = o → f o (D.edge k) = D.rot (D.edge k) := fun k h =>
      if_neg (by rw [ha, h]; exact Bool.not_ne_self o)
    have h3 : ∀ d, D.isOver d = o →
        (D.nextCorner (D.nextCorner d) = d ↔ D.edge (f o d) = f o (D.edge d)) := by
      intro d hd
      rw [PD.nextCorner_apply, h0, h1 d hd, h2 d hd, PD.nextCorner_apply]
      constructor
      · intro h
        rw [← h, D.edge_edge]
      · intro h
        rw [← h, D.edge_edge]
    refine ⟨fun h d hd => (h3 d hd).2 (h d), fun h k => ?_⟩
    by_cases hk : D.isOver k = o
    · exact (h3 k hk).1 (h k hk)
    · have hk' : D.isOver (D.edge k) = o := by
        rw [ha]
        exact (Bool.eq_not_iff.2 (Ne.symm hk)).symm
      have h4 := (h3 _ hk').1 (h _ hk')
      rw [D.edge_edge] at h4
      rw [← h4, D.edge_edge]
  have hne : ∀ d, D.nextCorner d ≠ d := by
    intro d h
    have h1 : D.edge d = (d.1, d.2 - 1) := by
      rw [PD.nextCorner_apply] at h
      have h2 := congrArg (fun x : D.Dart => (x.1, x.2 - 1)) h
      simpa [PD.rot] using h2
    have h2 := (region_edge D d).1
    rw [h1] at h2
    exact region_ne D hr ((by decide : ∀ j : ZMod 4, j - 1 ≠ j + 1) d.2) h2
  constructor
  · intro h
    obtain ⟨o, ho⟩ : ∃ o, ∀ d, D.isOver d = o → D.nextCorner (D.nextCorner d) = d := by
      rcases h with h | h
      · exact ⟨false, (hf false).1 (hB.1 h)⟩
      · exact ⟨true, (hf true).1 (hW.1 h)⟩
    refine ⟨hc, d₀.1.pos, fun d => D.isOver d == o, ⟨fun d => ?_, fun d => ?_⟩,
      fun d hd => ⟨hne d, ho d (by simpa using hd)⟩⟩
    · show (D.isOver (D.rot (D.edge d)) == o) = _
      rw [PD.isOver_rot_eq_not, ha, Bool.not_not]
    · show (D.isOver (D.edge d) == o) = !(D.isOver d == o)
      rw [ha]
      cases D.isOver d <;> cases o <;> rfl
  · rintro ⟨-, -, χ, hχ, h⟩
    have hrot : ∀ x, (χ (D.rot x) == D.isOver (D.rot x)) = (χ x == D.isOver x) := fun x => by
      rw [D.checkerboard_rot hχ.1 hχ.2 x, PD.isOver_rot_eq_not]
      cases χ x <;> cases D.isOver x <;> rfl
    have hstep : ∀ o x, (χ (f o x) == D.isOver (f o x)) = (χ x == D.isOver x) := fun o x => by
      by_cases hx : D.isOver x = o
      · have h1 := hrot (x.1, x.2 - 1)
        rw [show D.rot (x.1, x.2 - 1) = x from Prod.ext rfl (sub_add_cancel _ _)] at h1
        rw [show f o x = (x.1, x.2 - 1) from if_pos hx, h1]
      · rw [show f o x = D.rot x from if_neg hx, hrot]
    have hψ : ∀ d, (χ d == D.isOver d) = (χ d₀ == D.isOver d₀) := by
      intro d
      have hd := S.walk d₀ d
      induction hd with
      | refl => rfl
      | @tail x y _ hxy ih =>
        rw [← ih]
        rcases hxy with rfl | rfl | rfl
        · rw [hnb, hstep]
        · rw [hnw, hstep]
        · show (χ (D.edge x) == D.isOver (D.edge x)) = _
          rw [hχ.2, ha]
          cases χ x <;> cases D.isOver x <;> rfl
    cases h0 : χ d₀ == D.isOver d₀
    · refine .inl (hB.2 ((hf false).2 fun d hd => (h d ?_).2))
      have := hψ d
      rw [h0, hd] at this
      simpa using this
    · refine .inr (hW.2 ((hf true).2 fun d hd => (h d ?_).2))
      have := hψ d
      rw [h0, hd] at this
      simpa using this

end Published3.Links.DehnSquares
