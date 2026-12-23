/-
Disjoint unions of families of surfaces with open and closed boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OrientedCategory
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Thin

/-!
# Unions of families of surfaces with open and closed boundaries

The disjoint union of two families of surfaces is unique up to isomorphism, and unions of composites
are composites of unions.  Unions are associative, can be exchanged and have the empty surface as a
unit, up to the thinnest strips and annuli, which renumber the boundaries.

## Main results

* `FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily.IsUnion.exists_isIso_pieces`
* `FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily.IsUnion.interchange`
* `FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily.IsUnion.assoc`, `IsUnion.swap`,
  `IsUnion.empty`
-/

open ChainFactorization Function Set StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli.EndPoint

theorem map_emptyUnion_inr {L : Type u} {α : OpenClosedBoundary L} (p : EndPoint α) :
    map (emptyUnion α) (inr (OpenBoundary.empty L).1 p) = p := by
  obtain ⟨k | k, z⟩ := p
  · exact ext (congrArg Sum.inl (Fin.ext (Nat.zero_add _))) rfl
  · exact ext (congrArg Sum.inr (Fin.ext (Nat.zero_add _))) rfl

theorem isEmpty_empty (L : Type u) : IsEmpty (EndPoint (OpenBoundary.empty L).1) :=
  ⟨fun p => p.1.elim Fin.elim0 Fin.elim0⟩

end FurtherNotions.OpenClosedModuli.EndPoint

namespace FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily

open FurtherNotions OpenClosedModuli _root_.StatementNotions.OpenModuli.OpenClosedFamily

variable {L : Type u} {α α' α'' β β' β'' γ γ' : OpenClosedBoundary L} {n : ℕ}

namespace IsUnion

variable {X : OpenClosedFamily α α' n} {Y : OpenClosedFamily β β' n}
  {Z : OpenClosedFamily (α.union β) (α'.union β') n}
  {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}

theorem inPoint_inl (h : IsUnion X Y Z i j) (b : ExtendedSimplex n) (p : EndPoint α) :
    Z.inPoint b (.inl β p) = i b (X.inPoint b p) := h.incoming_left p.1 b p.2 _ rfl

theorem inPoint_inr (h : IsUnion X Y Z i j) (b : ExtendedSimplex n) (p : EndPoint β) :
    Z.inPoint b (.inr α p) = j b (Y.inPoint b p) := h.incoming_right p.1 b p.2 _ rfl

theorem outPoint_inl (h : IsUnion X Y Z i j) (b : ExtendedSimplex n) (p : EndPoint α') :
    Z.outPoint b (.inl β' p) = i b (X.outPoint b p) := h.outgoing_left p.1 b p.2 _ rfl

theorem outPoint_inr (h : IsUnion X Y Z i j) (b : ExtendedSimplex n) (p : EndPoint β') :
    Z.outPoint b (.inr α' p) = j b (Y.outPoint b p) := h.outgoing_right p.1 b p.2 _ rfl

/-- The unions of isomorphic surfaces are isomorphic. -/
theorem exists_isIso_pieces (h : IsUnion X Y Z i j) {X' : OpenClosedFamily α α' n}
    {Y' : OpenClosedFamily β β' n} {Z' : OpenClosedFamily (α.union β) (α'.union β') n}
    {i' : ExtendedSimplex n → X'.carrier → Z'.carrier}
    {j' : ExtendedSimplex n → Y'.carrier → Z'.carrier} (h' : IsUnion X' Y' Z' i' j')
    {φ : ExtendedSimplex n → X.carrier → X'.carrier}
    {ψ : ExtendedSimplex n → Y.carrier → Y'.carrier} (hφ : IsIso X X' φ) (hψ : IsIso Y Y' ψ) :
    ∃ χ, IsIso Z Z' χ ∧ (∀ b x, χ b (i b x) = i' b (φ b x)) ∧
      ∀ b y, χ b (j b y) = j' b (ψ b y) := by
  have hin : ∀ b p, (∃ x, i b x = Z.inPoint b p ∧ i' b (φ b x) = Z'.inPoint b p) ∨
      ∃ y, j b y = Z.inPoint b p ∧ j' b (ψ b y) = Z'.inPoint b p := fun b p => by
    rcases p.exists_inl_or_inr with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact .inl ⟨_, (h.inPoint_inl b p).symm,
        (congrArg (i' b) (hφ.incoming p.1 b p.2)).trans (h'.inPoint_inl b p).symm⟩
    · exact .inr ⟨_, (h.inPoint_inr b p).symm,
        (congrArg (j' b) (hψ.incoming p.1 b p.2)).trans (h'.inPoint_inr b p).symm⟩
  have hout : ∀ b p, (∃ x, i b x = Z.outPoint b p ∧ i' b (φ b x) = Z'.outPoint b p) ∨
      ∃ y, j b y = Z.outPoint b p ∧ j' b (ψ b y) = Z'.outPoint b p := fun b p => by
    rcases p.exists_inl_or_inr with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact .inl ⟨_, (h.outPoint_inl b p).symm,
        (congrArg (i' b) (hφ.outgoing p.1 b p.2)).trans (h'.outPoint_inl b p).symm⟩
    · exact .inr ⟨_, (h.outPoint_inr b p).symm,
        (congrArg (j' b) (hψ.outgoing p.1 b p.2)).trans (h'.outPoint_inr b p).symm⟩
  exact hφ.exists_desc hψ h.left h.right h.mem_range h'.left h'.right h'.mem_range
    (fun b x y => iff_of_false (h.ne b x y) (h'.ne b _ _)) (fun k b z => hin b ⟨k, z⟩)
      fun k b z => hout b ⟨k, z⟩

/-- A surface covered by disjoint images of `X` and `Y` that has their collars is their union. -/
theorem of_points (hi : IsEmbedding X Z i) (hj : IsEmbedding Y Z j)
    (hij : ∀ b z, z ∈ range (i b) ∨ z ∈ range (j b)) (hne : ∀ b x y, i b x ≠ j b y)
    (h1 : ∀ b p, Z.inPoint b (.inl β p) = i b (X.inPoint b p))
    (h2 : ∀ b p, Z.inPoint b (.inr α p) = j b (Y.inPoint b p))
    (h3 : ∀ b p, Z.outPoint b (.inl β' p) = i b (X.outPoint b p))
    (h4 : ∀ b p, Z.outPoint b (.inr α' p) = j b (Y.outPoint b p)) : IsUnion X Y Z i j where
  left := hi
  right := hj
  mem_range := hij
  ne := hne
  incoming_left k b z w hw :=
    (congrArg (Z.inPoint b) (EndPoint.ext (p := ⟨_, w⟩) (q := .inl β ⟨k, z⟩) rfl hw)).trans
      (h1 b ⟨k, z⟩)
  incoming_right k b z w hw :=
    (congrArg (Z.inPoint b) (EndPoint.ext (p := ⟨_, w⟩) (q := .inr α ⟨k, z⟩) rfl hw)).trans
      (h2 b ⟨k, z⟩)
  outgoing_left k b z w hw :=
    (congrArg (Z.outPoint b) (EndPoint.ext (p := ⟨_, w⟩) (q := .inl β' ⟨k, z⟩) rfl hw)).trans
      (h3 b ⟨k, z⟩)
  outgoing_right k b z w hw :=
    (congrArg (Z.outPoint b) (EndPoint.ext (p := ⟨_, w⟩) (q := .inr α' ⟨k, z⟩) rfl hw)).trans
      (h4 b ⟨k, z⟩)

/-- The points of the first surface in the outgoing collars of a union. -/
theorem outPoint_eq_left_iff (h : IsUnion X Y Z i j) {p : EndPoint (α'.union β')}
    {b : ExtendedSimplex n} {x : X.carrier} :
    Z.outPoint b p = i b x ↔ ∃ q, p = .inl β' q ∧ X.outPoint b q = x := by
  constructor
  · intro hx
    rcases p.exists_inl_or_inr with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨p, rfl, h.left.injective b ((h.outPoint_inl b p).symm.trans hx)⟩
    · exact (h.ne b _ _ (hx.symm.trans (h.outPoint_inr b p))).elim
  · rintro ⟨p, rfl, rfl⟩
    exact h.outPoint_inl b p

/-- The points of the second surface in the outgoing collars of a union. -/
theorem outPoint_eq_right_iff (h : IsUnion X Y Z i j) {p : EndPoint (α'.union β')}
    {b : ExtendedSimplex n} {y : Y.carrier} :
    Z.outPoint b p = j b y ↔ ∃ q, p = .inr α' q ∧ Y.outPoint b q = y := by
  constructor
  · intro hy
    rcases p.exists_inl_or_inr with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact (h.ne b _ _ ((h.outPoint_inl b p).symm.trans hy)).elim
    · exact ⟨p, rfl, h.right.injective b ((h.outPoint_inr b p).symm.trans hy)⟩
  · rintro ⟨p, rfl, rfl⟩
    exact h.outPoint_inr b p

/-- Unions of composites are composites of unions: a surface glued from the union of `X` and `Y` and
the one of `X'` and `Y'` is the union of a surface glued from `X` and `X'` and one glued from `Y`
and `Y'`. -/
theorem interchange {X' : OpenClosedFamily α' α'' n} {Y' : OpenClosedFamily β' β'' n}
    {Z' : OpenClosedFamily (α'.union β') (α''.union β'') n}
    {i' : ExtendedSimplex n → X'.carrier → Z'.carrier}
    {j' : ExtendedSimplex n → Y'.carrier → Z'.carrier}
    {T : OpenClosedFamily (α.union β) (α''.union β'') n}
    {k : ExtendedSimplex n → Z.carrier → T.carrier}
    {k' : ExtendedSimplex n → Z'.carrier → T.carrier} {V : OpenClosedFamily α α'' n}
    {p : ExtendedSimplex n → X.carrier → V.carrier}
    {p' : ExtendedSimplex n → X'.carrier → V.carrier} {W : OpenClosedFamily β β'' n}
    {q : ExtendedSimplex n → Y.carrier → W.carrier}
    {q' : ExtendedSimplex n → Y'.carrier → W.carrier} (h : IsUnion X Y Z i j)
    (h' : IsUnion X' Y' Z' i' j') (hT : IsComposite Z Z' T k k') (hV : IsComposite X X' V p p')
    (hW : IsComposite Y Y' W q q') :
    ∃ r s, IsUnion V W T r s ∧ (∀ b x, r b (p b x) = k b (i b x)) ∧
      (∀ b x, r b (p' b x) = k' b (i' b x)) ∧ (∀ b y, s b (q b y) = k b (j b y)) ∧
      ∀ b y, s b (q' b y) = k' b (j' b y) := by
  obtain ⟨r, hr, r1, r2⟩ := hV.left.exists_desc hV.right hV.mem_range (hT.left.comp h.left)
    (hT.right.comp h'.left) fun b x y => by
      rw [hV.eq_iff_exists, comp_apply, comp_apply, hT.eq_iff_exists]
      constructor
      · rintro ⟨c, rfl, rfl⟩
        exact ⟨.inl β' c, h.outPoint_inl b c, h'.inPoint_inl b c⟩
      · rintro ⟨c, hx, hy⟩
        obtain ⟨c, rfl, rfl⟩ := h.outPoint_eq_left_iff.1 hx
        exact ⟨c, rfl, h'.left.injective b ((h'.inPoint_inl b c).symm.trans hy)⟩
  obtain ⟨s, hs, s1, s2⟩ := hW.left.exists_desc hW.right hW.mem_range (hT.left.comp h.right)
    (hT.right.comp h'.right) fun b x y => by
      rw [hW.eq_iff_exists, comp_apply, comp_apply, hT.eq_iff_exists]
      constructor
      · rintro ⟨c, rfl, rfl⟩
        exact ⟨.inr α' c, h.outPoint_inr b c, h'.inPoint_inr b c⟩
      · rintro ⟨c, hx, hy⟩
        obtain ⟨c, rfl, rfl⟩ := h.outPoint_eq_right_iff.1 hx
        exact ⟨c, rfl, h'.right.injective b ((h'.inPoint_inr b c).symm.trans hy)⟩
  refine ⟨r, s, of_points hr hs (fun b t => ?_) (fun b v w => ?_) (fun b c => ?_)
    (fun b c => ?_) (fun b c => ?_) fun b c => ?_, r1, r2, s1, s2⟩
  · rcases hT.mem_range b t with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact .inl ⟨_, r1 b x⟩
      · exact .inr ⟨_, s1 b y⟩
    · rcases h'.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact .inl ⟨_, r2 b x⟩
      · exact .inr ⟨_, s2 b y⟩
  · rcases hV.mem_range b v with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases hW.mem_range b w with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [r1, s1]
      exact (hT.left.injective b).ne (h.ne b x y)
    · rw [r1, s2]
      intro e
      obtain ⟨c, hx, hy⟩ := hT.eq_iff_exists.1 e
      obtain ⟨c, rfl, -⟩ := h.outPoint_eq_left_iff.1 hx
      exact h'.ne b _ y ((h'.inPoint_inl b c).symm.trans hy)
    · rw [r2, s1]
      intro e
      obtain ⟨c, hx, hy⟩ := hT.eq_iff_exists.1 e.symm
      obtain ⟨c, rfl, -⟩ := h.outPoint_eq_right_iff.1 hx
      exact h'.ne b x _ (hy.symm.trans (h'.inPoint_inr b c))
    · rw [r2, s2]
      exact (hT.right.injective b).ne (h'.ne b x y)
  · exact (hT.incoming _ b _).trans ((congrArg (k b) (h.inPoint_inl b c)).trans
      ((r1 b _).symm.trans (congrArg (r b) (hV.incoming c.1 b c.2).symm)))
  · exact (hT.incoming _ b _).trans ((congrArg (k b) (h.inPoint_inr b c)).trans
      ((s1 b _).symm.trans (congrArg (s b) (hW.incoming c.1 b c.2).symm)))
  · exact (hT.outgoing _ b _).trans ((congrArg (k' b) (h'.outPoint_inl b c)).trans
      ((r2 b _).symm.trans (congrArg (r b) (hV.outgoing c.1 b c.2).symm)))
  · exact (hT.outgoing _ b _).trans ((congrArg (k' b) (h'.outPoint_inr b c)).trans
      ((s2 b _).symm.trans (congrArg (s b) (hW.outgoing c.1 b c.2).symm)))

/-- Unions are associative up to thin surfaces that rebracket the boundaries. -/
theorem assoc {U : OpenClosedFamily γ γ' n}
    {V : OpenClosedFamily ((α.union β).union γ) ((α'.union β').union γ') n}
    {k : ExtendedSimplex n → Z.carrier → V.carrier} {l : ExtendedSimplex n → U.carrier → V.carrier}
    {A : OpenClosedFamily ((α'.union β').union γ') (α'.union (β'.union γ')) n}
    {T : OpenClosedFamily ((α.union β).union γ) (α'.union (β'.union γ')) n}
    {p : ExtendedSimplex n → V.carrier → T.carrier} {q : ExtendedSimplex n → A.carrier → T.carrier}
    {W : OpenClosedFamily (β.union γ) (β'.union γ') n}
    {r : ExtendedSimplex n → Y.carrier → W.carrier} {s : ExtendedSimplex n → U.carrier → W.carrier}
    {Q : OpenClosedFamily (α.union (β.union γ)) (α'.union (β'.union γ')) n}
    {f : ExtendedSimplex n → X.carrier → Q.carrier} {g : ExtendedSimplex n → W.carrier → Q.carrier}
    {B : OpenClosedFamily ((α.union β).union γ) (α.union (β.union γ)) n} (h : IsUnion X Y Z i j)
    (hV : IsUnion Z U V k l) (hA : IsThin (.assoc α' β' γ') A) (hT : IsComposite V A T p q)
    (hW : IsUnion Y U W r s) (hQ : IsUnion X W Q f g) (hB : IsThin (.assoc α β γ) B) :
    ∃ v m, IsComposite B Q T v m ∧ (∀ b x, m b (f b x) = p b (k b (i b x))) ∧
      (∀ b y, m b (g b (r b y)) = p b (k b (j b y))) ∧
      ∀ b u, m b (g b (s b u)) = p b (l b u) := by
  obtain ⟨g', hg', g1, g2⟩ := hW.left.exists_desc hW.right hW.mem_range
    (hT.left.comp (hV.left.comp h.right)) (hT.left.comp hV.right) fun b y u =>
      iff_of_false (hW.ne b y u) ((hT.left.injective b).ne (hV.ne b _ u))
  obtain ⟨m, hm, m1, m2⟩ := hQ.left.exists_desc hQ.right hQ.mem_range
    (hT.left.comp (hV.left.comp h.left)) hg' fun b x w => by
      refine iff_of_false (hQ.ne b x w) fun e => ?_
      rcases hW.mem_range b w with ⟨y, rfl⟩ | ⟨u, rfl⟩
      · rw [g1] at e
        exact h.ne b x y (hV.left.injective b (hT.left.injective b e))
      · rw [g2] at e
        exact hV.ne b _ u (hT.left.injective b e)
  replace m1 : ∀ b x, m b (f b x) = p b (k b (i b x)) := m1
  have m3 : ∀ b y, m b (g b (r b y)) = p b (k b (j b y)) := fun b y => (m2 b _).trans (g1 b y)
  have m4 : ∀ b u, m b (g b (s b u)) = p b (l b u) := fun b u => (m2 b _).trans (g2 b u)
  have hs : ∀ b, Surjective (m b) := fun b t => by
    obtain ⟨v, rfl⟩ := hA.surjective_left hT b t
    rcases hV.mem_range b v with ⟨z, rfl⟩ | ⟨u, rfl⟩
    · rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨_, m1 b x⟩
      · exact ⟨_, m3 b y⟩
    · exact ⟨_, m4 b u⟩
  suffices h' : ∃ v, IsComposite B Q T v m by
    obtain ⟨v, hv⟩ := h'
    exact ⟨v, m, hv, m1, m3, m4⟩
  refine hB.exists_isComposite_left hm hs (fun b c => (hT.incoming c.1 b c.2).trans ?_)
    fun b c => ?_
  · change p b (V.inPoint b c) = m b (Q.inPoint b (c.map _))
    rcases c.exists_inl_or_inr with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rcases c.exists_inl_or_inr with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · rw [EndPoint.map_assoc_inl_inl, hV.inPoint_inl, h.inPoint_inl, hQ.inPoint_inl, m1]
      · rw [EndPoint.map_assoc_inl_inr, hV.inPoint_inl, h.inPoint_inr, hQ.inPoint_inr,
          hW.inPoint_inl, m3]
    · rw [EndPoint.map_assoc_inr, hV.inPoint_inr, hQ.inPoint_inr, hW.inPoint_inr, m4]
  · obtain ⟨c, rfl⟩ := EndPoint.map_surjective (.assoc α' β' γ') c
    rw [hA.outgoing_eq hT]
    rcases c.exists_inl_or_inr with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rcases c.exists_inl_or_inr with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · rw [EndPoint.map_assoc_inl_inl, hV.outPoint_inl, h.outPoint_inl, hQ.outPoint_inl, m1]
      · rw [EndPoint.map_assoc_inl_inr, hV.outPoint_inl, h.outPoint_inr, hQ.outPoint_inr,
          hW.outPoint_inl, m3]
    · rw [EndPoint.map_assoc_inr, hV.outPoint_inr, hQ.outPoint_inr, hW.outPoint_inr, m4]

/-- Unions can be exchanged up to thin surfaces that exchange the boundaries. -/
theorem swap {A : OpenClosedFamily (α'.union β') (β'.union α') n}
    {T : OpenClosedFamily (α.union β) (β'.union α') n}
    {p : ExtendedSimplex n → Z.carrier → T.carrier} {q : ExtendedSimplex n → A.carrier → T.carrier}
    {Q : OpenClosedFamily (β.union α) (β'.union α') n}
    {f : ExtendedSimplex n → Y.carrier → Q.carrier} {g : ExtendedSimplex n → X.carrier → Q.carrier}
    {B : OpenClosedFamily (α.union β) (β.union α) n} (h : IsUnion X Y Z i j)
    (hA : IsThin (.swap α' β') A) (hT : IsComposite Z A T p q) (hQ : IsUnion Y X Q f g)
    (hB : IsThin (.swap α β) B) :
    ∃ v m, IsComposite B Q T v m ∧ (∀ b y, m b (f b y) = p b (j b y)) ∧
      ∀ b x, m b (g b x) = p b (i b x) := by
  obtain ⟨m, hm, m1, m2⟩ := hQ.left.exists_desc hQ.right hQ.mem_range (hT.left.comp h.right)
    (hT.left.comp h.left) fun b y x =>
      iff_of_false (hQ.ne b y x) ((hT.left.injective b).ne (h.ne b x y).symm)
  have hs : ∀ b, Surjective (m b) := fun b t => by
    obtain ⟨z, rfl⟩ := hA.surjective_left hT b t
    rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨_, m2 b x⟩
    · exact ⟨_, m1 b y⟩
  suffices h' : ∃ v, IsComposite B Q T v m by
    obtain ⟨v, hv⟩ := h'
    exact ⟨v, m, hv, m1, m2⟩
  refine hB.exists_isComposite_left hm hs (fun b c => (hT.incoming c.1 b c.2).trans ?_)
    fun b c => ?_
  · change p b (Z.inPoint b c) = m b (Q.inPoint b (c.map _))
    rcases c.exists_inl_or_inr with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [EndPoint.map_swap_inl, h.inPoint_inl, hQ.inPoint_inr]
      exact (m2 b _).symm
    · rw [EndPoint.map_swap_inr, h.inPoint_inr, hQ.inPoint_inl]
      exact (m1 b _).symm
  · obtain ⟨c, rfl⟩ := EndPoint.map_surjective (.swap α' β') c
    rw [hA.outgoing_eq hT]
    rcases c.exists_inl_or_inr with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [EndPoint.map_swap_inl, h.outPoint_inl, hQ.outPoint_inr]
      exact (m2 b _).symm
    · rw [EndPoint.map_swap_inr, h.outPoint_inr, hQ.outPoint_inl]
      exact (m1 b _).symm

/-- The union with the empty surface is the surface, up to thin surfaces that renumber the
boundaries. -/
theorem empty {O : OpenClosedFamily (OpenBoundary.empty L).1 (OpenBoundary.empty L).1 n}
    {X : OpenClosedFamily α β n} {Z : OpenClosedFamily ((OpenBoundary.empty L).1.union α)
      ((OpenBoundary.empty L).1.union β) n}
    {i : ExtendedSimplex n → O.carrier → Z.carrier} {j : ExtendedSimplex n → X.carrier → Z.carrier}
    {A : OpenClosedFamily ((OpenBoundary.empty L).1.union β) β n}
    {T : OpenClosedFamily ((OpenBoundary.empty L).1.union α) β n}
    {p : ExtendedSimplex n → Z.carrier → T.carrier} {q : ExtendedSimplex n → A.carrier → T.carrier}
    {B : OpenClosedFamily ((OpenBoundary.empty L).1.union α) α n}
    {e : BoundaryIso (OpenBoundary.empty L).1 (OpenBoundary.empty L).1} (hO : IsThin e O)
    (h : IsUnion O X Z i j) (hA : IsThin (emptyUnion β) A) (hT : IsComposite Z A T p q)
    (hB : IsThin (emptyUnion α) B) : ∃ v, IsComposite B X T v fun b => p b ∘ j b := by
  have := EndPoint.isEmpty_empty L
  refine hB.exists_isComposite_left (hT.left.comp h.right) (fun b t => ?_)
    (fun b c => (hT.incoming c.1 b c.2).trans ?_) fun b c => ?_
  · obtain ⟨z, rfl⟩ := hA.surjective_left hT b t
    rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact isEmptyElim (hO.exists_eq b x).choose
    · exact ⟨y, rfl⟩
  · rcases c.exists_inl_or_inr with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact isEmptyElim c
    · rw [EndPoint.map_emptyUnion_inr]
      exact congrArg (p b) (h.inPoint_inr b c)
  · obtain ⟨c, rfl⟩ := EndPoint.map_surjective (emptyUnion β) c
    rw [hA.outgoing_eq hT]
    rcases c.exists_inl_or_inr with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact isEmptyElim c
    · rw [EndPoint.map_emptyUnion_inr]
      exact congrArg (p b) (h.outPoint_inr b c)

/-- Unions of thin surfaces are thin. -/
theorem isThin {e : BoundaryIso α α'} {f : BoundaryIso β β'} (h : IsUnion X Y Z i j)
    (hX : IsThin e X) (hY : IsThin f Y) : IsThin (e.union f) Z := by
  refine ⟨fun b p => ?_, fun b z => ?_⟩
  · rcases p.exists_inl_or_inr with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [EndPoint.map_union_inl, h.outPoint_inl, hX.outgoing, h.inPoint_inl]
    · rw [EndPoint.map_union_inr, h.outPoint_inr, hY.outgoing, h.inPoint_inr]
  · rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨p, rfl⟩ := hX.exists_eq b x
      exact ⟨_, h.inPoint_inl b p⟩
    · obtain ⟨p, rfl⟩ := hY.exists_eq b y
      exact ⟨_, h.inPoint_inr b p⟩

end IsUnion

end FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily
