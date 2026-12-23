/-
Sub-diagrams of a homotopy coherent diagram give cofibred subsets of the homotopy colimit.
-/
import Canon.Lemmas.HomotopyCoherent.HocolimReduce
import Canon.Lemmas.Topology.CofibredCube

/-!
# Cofibred subsets of a homotopy colimit

Let `F` be a homotopy coherent diagram of compact spaces with finitely many sequences of
non-identity morphisms, and let `Z` be a family of cofibred subsets of the spaces of `F` that
contain the base points and are preserved by the maps of `F`.  The points `(p; t; a)` of the
homotopy colimit with `a` in `Z`, together with the base point, form a subset of the homotopy
colimit: the homotopy colimit of the sub-diagram.  It is cofibred, provided that the homotopy
colimit is a Hausdorff space in which the reduced points of the pieces are not identified.

The homotopy colimit is filtered by the unions of this subset with the pieces of the sequences
of fewer than `m` morphisms.  The next term of the filtration is obtained by attaching the
pieces `[0, 1]^m × F x₀` of the sequences of `m` non-identity morphisms along the subsets
`∂[0, 1]^m × F x₀ ∪ [0, 1]^m × Z x₀`, which are cofibred.

## Main definitions

* `HomotopyCoherentDiagram.Hocolim.sub F Z`: the points of the homotopy colimit over `Z`.
* `HomotopyCoherentDiagram.Hocolim.UniqueReduced F`: reduced points of pieces are not
  identified with each other or with the base point.

## Main results

* `HomotopyCoherentDiagram.Hocolim.cofibred_sub`: the subset over `Z` is cofibred.
-/

universe v u w

open CategoryTheory unitInterval Set Topology

namespace HomotopyCoherentDiagram

namespace Hocolim

variable {C : Type u} [Category.{v} C] {X : C → Type w} [∀ c, TopologicalSpace (X c)]
  {pt : ∀ c, X c} (F : HomotopyCoherentDiagram X pt)

/-- The points of the homotopy colimit of `F` *over* a family `Z` of subsets of the spaces of
`F`: the base point and the points `(p; t; a)` with `a` in `Z`. -/
def sub (Z : ∀ c, Set (X c)) : Set (Hocolim F).right :=
  {z | z = (Hocolim F).pt ∨ ∃ (x y : C) (p : Quiver.Path x y) (t : Fin p.length → I) (a : X x),
    a ∈ Z x ∧ z = mk F p t a}

/-- The points of the pieces of the homotopy colimit: a sequence of composable morphisms, its
parameters, and a point of the space at which it starts. -/
abbrev Cell (X : C → Type w) : Type max u v w :=
  Σ s : (Σ (x : C) (y : C), Quiver.Path x y), (Fin s.2.2.length → I) × X s.1

/-- The point of the homotopy colimit of a point of a piece. -/
def cellPoint (z : Cell X) : (Hocolim F).right :=
  mk F z.1.2.2 z.2.1 z.2.2

/-- A point of a piece is *reduced*: its sequence contains no identity, its parameters lie
strictly between `0` and `1`, and its point is not the base point. -/
def IsReducedCell (pt : ∀ c, X c) (z : Cell X) : Prop :=
  Burnside.NoIdentity z.1.2.2 ∧ (∀ i, 0 < z.2.1 i ∧ z.2.1 i < 1) ∧ z.2.2 ≠ pt z.1.1

/-- The reduced points of the pieces of the homotopy colimit of `F` are not identified: none of
them gives the base point, and two of them that give the same point are equal. -/
def UniqueReduced : Prop :=
  (∀ z : Cell X, IsReducedCell pt z → cellPoint F z ≠ (Hocolim F).pt) ∧
    ∀ z z' : Cell X, IsReducedCell pt z → IsReducedCell pt z' → cellPoint F z = cellPoint F z' →
      z = z'

/-- The term number `m` of the filtration of the homotopy colimit: the base point, the points
over `Z`, and the points of the pieces of the sequences of fewer than `m` morphisms. -/
def skeleton (Z : ∀ c, Set (X c)) (m : ℕ) : Set (Hocolim F).right :=
  {z | z = (Hocolim F).pt ∨ ∃ (x y : C) (p : Quiver.Path x y) (t : Fin p.length → I) (a : X x),
    (a ∈ Z x ∨ p.length < m) ∧ z = mk F p t a}

/-- The filtration starts with the points over `Z`. -/
theorem skeleton_zero (Z : ∀ c, Set (X c)) : skeleton F Z 0 = sub F Z := by
  ext z
  constructor
  · rintro (h | ⟨x, y, p, t, a, h | h, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, y, p, t, a, h, rfl⟩
    · exact absurd h (Nat.not_lt_zero _)
  · rintro (h | ⟨x, y, p, t, a, h, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, y, p, t, a, Or.inl h, rfl⟩

/-- The filtration is increasing. -/
theorem skeleton_subset_succ (Z : ∀ c, Set (X c)) (m : ℕ) :
    skeleton F Z m ⊆ skeleton F Z (m + 1) := by
  rintro z (h | ⟨x, y, p, t, a, h, rfl⟩)
  · exact Or.inl h
  · exact Or.inr ⟨x, y, p, t, a, h.imp id fun h => Nat.lt_succ_of_lt h, rfl⟩

/-- A point of the filtration is the base point or a point `(p; t; a)` of a sequence `p`
without identities, with `a` in `Z` or `p` of fewer than `m` morphisms. -/
theorem exists_noIdentity_of_mem_skeleton (Z : ∀ c, Set (X c))
    (hmap : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → I), ∀ a ∈ Z x,
      F.map p (t, a) ∈ Z y) {m : ℕ} {z : (Hocolim F).right} (hz : z ∈ skeleton F Z m) :
    z = (Hocolim F).pt ∨ ∃ (x y : C) (p : Quiver.Path x y) (t : Fin p.length → I) (a : X x),
      Burnside.NoIdentity p ∧ (a ∈ Z x ∨ p.length < m) ∧ z = mk F p t a := by
  rcases hz with h | ⟨x, y, p, t, a, h, rfl⟩
  · exact Or.inl h
  · rcases exists_reduced F Z hmap p t a with h' | ⟨x', y', p', t', a', h1, -, -, h4, h5, h6⟩
    · exact Or.inl h'
    · exact Or.inr ⟨x', y', p', t', a', h1, h.imp h6 fun h => lt_of_le_of_lt h5 h, h4⟩

/-- The filtration ends with the whole homotopy colimit, if the sequences of non-identity
morphisms have fewer than `N` morphisms. -/
theorem skeleton_eq_univ (Z : ∀ c, Set (X c)) {N : ℕ}
    (hN : ∀ {x y : C} (p : Quiver.Path x y), Burnside.NoIdentity p → p.length < N) :
    skeleton F Z N = univ := by
  refine eq_univ_of_forall fun z => ?_
  induction z using induction_on F with
  | base => exact Or.inl rfl
  | @mk x y p t a =>
    rcases exists_reduced F (fun _ => univ) (fun _ _ _ _ => mem_univ _) p t a with
      h | ⟨x', y', p', t', a', hp, -, -, h4, -, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨x', y', p', t', a', Or.inr (hN p' hp), h4⟩

/-- The terms of the filtration are closed. -/
theorem isClosed_skeleton
    [Finite {s : Σ (x : C) (y : C), Quiver.Path x y // Burnside.NoIdentity s.2.2}]
    [∀ c, CompactSpace (X c)] [T2Space (Hocolim F).right] (Z : ∀ c, Set (X c))
    (hZ : ∀ c, IsClosed (Z c))
    (hmap : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → I), ∀ a ∈ Z x,
      F.map p (t, a) ∈ Z y) (m : ℕ) : IsClosed (skeleton F Z m) := by
  have e : skeleton F Z m = {(Hocolim F).pt} ∪
      ⋃ s : {s : Σ (x : C) (y : C), Quiver.Path x y // Burnside.NoIdentity s.2.2},
        (fun q : (Fin s.1.2.2.length → I) × X s.1.1 => mk F s.1.2.2 q.1 q.2) ''
          {q | q.2 ∈ Z s.1.1 ∨ s.1.2.2.length < m} := by
    ext z
    constructor
    · intro hz
      rcases exists_noIdentity_of_mem_skeleton F Z hmap hz with h | ⟨x, y, p, t, a, hp, h, rfl⟩
      · exact Or.inl h
      · exact Or.inr (mem_iUnion.2 ⟨⟨⟨x, y, p⟩, hp⟩, (t, a), h, rfl⟩)
    · rintro (h | h)
      · exact Or.inl h
      · obtain ⟨s, q, hq, rfl⟩ := mem_iUnion.1 h
        exact Or.inr ⟨s.1.1, s.1.2.1, s.1.2.2, q.1, q.2, hq, rfl⟩
  rw [e]
  refine isClosed_singleton.union (isClosed_iUnion_of_finite fun s => ?_)
  have hK : IsClosed {q : (Fin s.1.2.2.length → I) × X s.1.1 |
      q.2 ∈ Z s.1.1 ∨ s.1.2.2.length < m} := by
    by_cases hs : s.1.2.2.length < m
    · have e' : {q : (Fin s.1.2.2.length → I) × X s.1.1 |
          q.2 ∈ Z s.1.1 ∨ s.1.2.2.length < m} = univ :=
        eq_univ_of_forall fun q => Or.inr hs
      rw [e']
      exact isClosed_univ
    · have e' : {q : (Fin s.1.2.2.length → I) × X s.1.1 |
          q.2 ∈ Z s.1.1 ∨ s.1.2.2.length < m} = Prod.snd ⁻¹' Z s.1.1 := by
        ext q
        exact or_iff_left hs
      rw [e']
      exact (hZ _).preimage continuous_snd
  exact (hK.isCompact.image (continuous_mk F s.1.2.2)).isClosed

/-- The sequences of `m` non-identity morphisms. -/
abbrev ChainIndex (C : Type u) [Category.{v} C] (m : ℕ) : Type max u v :=
  {s : Σ (x : C) (y : C), Quiver.Path x y // Burnside.NoIdentity s.2.2 ∧ s.2.2.length = m}

/-- The disjoint union of the pieces `[0, 1]^m × X x₀` of the sequences of `m` non-identity
morphisms. -/
abbrev ChainCells (X : C → Type w) (m : ℕ) : Type max u v w :=
  Σ s : ChainIndex C m, (Fin s.1.2.2.length → I) × X s.1.1

/-- The map of the pieces of the sequences of `m` non-identity morphisms into the homotopy
colimit. -/
def cellMap (m : ℕ) : C(ChainCells X m, (Hocolim F).right) :=
  ⟨fun d => mk F d.1.1.2.2 d.2.1 d.2.2, continuous_sigma fun s => continuous_mk F s.1.2.2⟩

/-- The part of the pieces of the sequences of `m` non-identity morphisms that is attached: the
points with a parameter `0` or `1` and the points over `Z`. -/
def cellBoundary (Z : ∀ c, Set (X c)) (m : ℕ) : Set (ChainCells X m) :=
  {d | (∃ i, d.2.1 i = 0 ∨ d.2.1 i = 1) ∨ d.2.2 ∈ Z d.1.1.1}

/-- The attached part of the pieces is cofibred, if the subsets `Z` are. -/
theorem cofibred_cellBoundary (Z : ∀ c, Set (X c)) (hZ : ∀ c, Cofibred (Z c)) (m : ℕ) :
    Cofibred (cellBoundary (X := X) Z m) := by
  have h := Cofibred.sigma (ι := ChainIndex C m)
    (D := fun s => (Fin s.1.2.2.length → I) × X s.1.1)
    (S := fun s => (univ : Set (Fin s.1.2.2.length → I)) ×ˢ Z s.1.1 ∪
      {t : Fin s.1.2.2.length → I | ∃ i, t i = 0 ∨ t i = 1} ×ˢ (univ : Set (X s.1.1)))
    fun s => (cofibred_cubeBoundary s.1.2.2.length).prod (hZ s.1.1)
  have e : cellBoundary (X := X) Z m = {z : ChainCells X m | z.2 ∈
      (univ : Set (Fin z.1.1.2.2.length → I)) ×ˢ Z z.1.1.1 ∪
        {t : Fin z.1.1.2.2.length → I | ∃ i, t i = 0 ∨ t i = 1} ×ˢ (univ : Set (X z.1.1.1))} := by
    ext d
    change ((∃ i, d.2.1 i = 0 ∨ d.2.1 i = 1) ∨ d.2.2 ∈ Z d.1.1.1) ↔
      (d.2 ∈ (univ : Set (Fin d.1.1.2.2.length → I)) ×ˢ Z d.1.1.1 ∨
        d.2 ∈ {t : Fin d.1.1.2.2.length → I | ∃ i, t i = 0 ∨ t i = 1} ×ˢ
          (univ : Set (X d.1.1.1)))
    rw [mem_prod, mem_prod]
    simp only [mem_univ, true_and, and_true]
    exact or_comm
  rw [e]
  exact h

/-- The next term of the filtration is the union of a term and the image of the pieces of the
sequences of `m` non-identity morphisms. -/
theorem skeleton_succ (Z : ∀ c, Set (X c))
    (hmap : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → I), ∀ a ∈ Z x,
      F.map p (t, a) ∈ Z y) (m : ℕ) :
    skeleton F Z (m + 1) = skeleton F Z m ∪ range (cellMap F m) := by
  ext z
  constructor
  · intro hz
    rcases exists_noIdentity_of_mem_skeleton F Z hmap hz with h | ⟨x, y, p, t, a, hp, h, rfl⟩
    · exact Or.inl (Or.inl h)
    · rcases h with h | h
      · exact Or.inl (Or.inr ⟨x, y, p, t, a, Or.inl h, rfl⟩)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
        · exact Or.inl (Or.inr ⟨x, y, p, t, a, Or.inr h', rfl⟩)
        · exact Or.inr ⟨⟨⟨⟨x, y, p⟩, hp, h'⟩, (t, a)⟩, rfl⟩
  · rintro (h | ⟨d, rfl⟩)
    · exact skeleton_subset_succ F Z m h
    · exact Or.inr ⟨d.1.1.1, d.1.1.2.1, d.1.1.2.2, d.2.1, d.2.2,
        Or.inr (lt_of_eq_of_lt d.1.2.2 (Nat.lt_succ_self m)), rfl⟩

/-- A point of a piece of a sequence of `m` morphisms with a parameter `0` or `1` lies in the
term number `m` of the filtration. -/
theorem mk_mem_skeleton_of_parameter (Z : ∀ c, Set (X c)) {x y : C} (p : Quiver.Path x y)
    (t : Fin p.length → I) (a : X x) (i : Fin p.length) (hi : t i = 0 ∨ t i = 1) {m : ℕ}
    (hm : p.length = m) : mk F p t a ∈ skeleton F Z m := by
  subst hm
  obtain ⟨t', rfl⟩ := exists_eq_restrict t
  obtain ⟨w, z, p₁, f, q, rfl, hp₁⟩ := exists_eq_cons_comp p i i.2
  have hlen : ((p₁.cons f).comp q).length = p₁.length + 1 + q.length := by
    rw [Quiver.Path.length_comp, Quiver.Path.length_cons]
  rcases hi with hi | hi
  · rw [mk_zero F p₁ f q t' a (by rw [hp₁]; exact hi)]
    exact Or.inr ⟨_, _, q, _, _, Or.inr (by rw [hlen]; omega), rfl⟩
  · by_cases hq : q.length = 0
    · obtain rfl := Quiver.Path.eq_of_length_zero q hq
      obtain rfl := Quiver.Path.eq_nil_of_length_zero q hq
      change mk F (p₁.cons f) (fun j => t' j) a ∈ _
      rw [mk_one_last F p₁ f t' a (by rw [hp₁]; exact hi)]
      exact Or.inr ⟨_, _, p₁, _, _, Or.inr (by rw [hlen]; omega), rfl⟩
    · obtain ⟨z', g, q', rfl⟩ := Burnside.exists_eq_toPath_comp q hq
      have hlen' : (g.toPath.comp q').length = 1 + q'.length := by
        rw [Quiver.Path.length_comp]
        rfl
      have hlen'' : ((p₁.cons (f ≫ g)).comp q').length = p₁.length + 1 + q'.length := by
        rw [Quiver.Path.length_comp, Quiver.Path.length_cons]
      rw [mk_one F p₁ f g q' t' a (by rw [hp₁]; exact hi)]
      exact Or.inr ⟨_, _, (p₁.cons (f ≫ g)).comp q', _, _,
        Or.inr (by rw [hlen, hlen', hlen'']; omega), rfl⟩

omit [∀ c, TopologicalSpace (X c)] in
/-- A point of the pieces of the sequences of `m` non-identity morphisms outside the attached
part is reduced. -/
theorem isReducedCell_of_notMem_cellBoundary (Z : ∀ c, Set (X c)) (hpt : ∀ c, pt c ∈ Z c)
    {m : ℕ} {d : ChainCells X m} (hd : d ∉ cellBoundary Z m) :
    IsReducedCell pt (⟨d.1.1, d.2⟩ : Cell X) := by
  refine ⟨d.1.2.1, fun i => ⟨?_, ?_⟩, fun h => hd (Or.inr ?_)⟩
  · exact unitInterval.pos_iff_ne_zero.2 fun h => hd (Or.inl ⟨i, Or.inl h⟩)
  · exact unitInterval.lt_one_iff_ne_one.2 fun h => hd (Or.inl ⟨i, Or.inr h⟩)
  · have h' : d.2.2 = pt d.1.1.1 := h
    rw [h']
    exact hpt _

/-- The preimage of the term number `m` of the filtration in the pieces of the sequences of
`m` non-identity morphisms is the attached part. -/
theorem cellMap_mem_skeleton_iff (hU : UniqueReduced F) (Z : ∀ c, Set (X c))
    (hpt : ∀ c, pt c ∈ Z c)
    (hmap : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → I), ∀ a ∈ Z x,
      F.map p (t, a) ∈ Z y) (m : ℕ) (d : ChainCells X m) :
    cellMap F m d ∈ skeleton F Z m ↔ d ∈ cellBoundary Z m := by
  constructor
  · intro hd
    by_contra hcon
    have hred := isReducedCell_of_notMem_cellBoundary Z hpt hcon
    have hdZ : d.2.2 ∉ Z d.1.1.1 := fun h => hcon (Or.inr h)
    rcases hd with h | ⟨x, y, p, t, a, h, heq⟩
    · exact hU.1 _ hred h
    · rcases exists_reduced F Z hmap p t a with h' | ⟨x', y', p', t', a', h1, h2, h3, h4, h5, h6⟩
      · exact hU.1 _ hred (heq.trans h')
      · have e := hU.2 (⟨d.1.1, d.2⟩ : Cell X) ⟨⟨x', y', p'⟩, (t', a')⟩ hred ⟨h1, h2, h3⟩
          (heq.trans h4)
        have e1 : d.1.1.2.2.length = p'.length :=
          congrArg (fun z : Cell X => z.1.2.2.length) e
        have e2 : (d.2.2 ∈ Z d.1.1.1) = (a' ∈ Z x') :=
          congrArg (fun z : Cell X => z.2.2 ∈ Z z.1.1) e
        rcases h with h | h
        · exact hdZ (e2 ▸ h6 h)
        · have := d.1.2.2
          omega
  · rintro (⟨i, hi⟩ | h)
    · exact mk_mem_skeleton_of_parameter F Z d.1.1.2.2 d.2.1 d.2.2 i hi d.1.2.2
    · exact Or.inr ⟨_, _, d.1.1.2.2, d.2.1, d.2.2, Or.inl h, rfl⟩

/-- The map of the pieces of the sequences of `m` non-identity morphisms is injective outside
the attached part. -/
theorem cellMap_eq_iff (hU : UniqueReduced F) (Z : ∀ c, Set (X c)) (hpt : ∀ c, pt c ∈ Z c)
    (hmap : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → I), ∀ a ∈ Z x,
      F.map p (t, a) ∈ Z y) (m : ℕ) (d d' : ChainCells X m)
    (h : cellMap F m d = cellMap F m d') :
    d = d' ∨ (d ∈ cellBoundary Z m ∧ d' ∈ cellBoundary Z m) := by
  have hiff : d ∈ cellBoundary Z m ↔ d' ∈ cellBoundary Z m := by
    rw [← cellMap_mem_skeleton_iff F hU Z hpt hmap, ← cellMap_mem_skeleton_iff F hU Z hpt hmap, h]
  by_cases hd : d ∈ cellBoundary Z m
  · exact Or.inr ⟨hd, hiff.1 hd⟩
  · refine Or.inl ?_
    have hd' : d' ∉ cellBoundary Z m := fun h' => hd (hiff.2 h')
    have e := hU.2 (⟨d.1.1, d.2⟩ : Cell X) ⟨d'.1.1, d'.2⟩
      (isReducedCell_of_notMem_cellBoundary Z hpt hd)
      (isReducedCell_of_notMem_cellBoundary Z hpt hd') h
    obtain ⟨⟨s, hs⟩, q⟩ := d
    obtain ⟨⟨s', hs'⟩, q'⟩ := d'
    obtain ⟨rfl, e2⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := eq_of_heq e2
    rfl

/-- **Sub-diagrams give cofibred subsets.**  Let `F` be a homotopy coherent diagram of compact
spaces with finitely many sequences of non-identity morphisms, whose homotopy colimit is a
Hausdorff space in which reduced points of pieces are not identified.  Let `Z` be a family of
cofibred subsets of the spaces of `F` that contain the base points and are preserved by the
maps of `F`.  Then the set of the points of the homotopy colimit over `Z` is cofibred. -/
theorem cofibred_sub
    [Finite {s : Σ (x : C) (y : C), Quiver.Path x y // Burnside.NoIdentity s.2.2}]
    [∀ c, CompactSpace (X c)] [T2Space (Hocolim F).right] [CompactSpace (Hocolim F).right]
    (hU : UniqueReduced F) (Z : ∀ c, Set (X c)) (hZ : ∀ c, Cofibred (Z c))
    (hpt : ∀ c, pt c ∈ Z c)
    (hmap : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → I), ∀ a ∈ Z x,
      F.map p (t, a) ∈ Z y) : Cofibred (sub F Z) := by
  -- a bound for the lengths of the sequences of non-identity morphisms
  obtain ⟨N, hN⟩ := Finite.bddAbove_range
    fun s : {s : Σ (x : C) (y : C), Quiver.Path x y // Burnside.NoIdentity s.2.2} =>
      s.1.2.2.length
  have hN' : ∀ {x y : C} (p : Quiver.Path x y), Burnside.NoIdentity p → p.length < N + 1 :=
    fun {x y} p hp => Nat.lt_succ_of_le (hN ⟨⟨⟨x, y, p⟩, hp⟩, rfl⟩)
  have hfin : ∀ m, Finite (ChainIndex C m) := fun m =>
    Finite.of_injective
      (fun s : ChainIndex C m =>
        (⟨s.1, s.2.1⟩ : {s : Σ (x : C) (y : C), Quiver.Path x y // Burnside.NoIdentity s.2.2}))
      fun s s' h => Subtype.ext (by
        have h' := congrArg Subtype.val h
        exact h')
  rw [← skeleton_zero]
  exact cofibred_of_filtration (skeleton F Z) (N + 1) (skeleton_eq_univ F Z hN')
    (isClosed_skeleton F Z (fun c => (hZ c).isClosed) hmap) (skeleton_subset_succ F Z)
    (cellBoundary Z) (cofibred_cellBoundary Z hZ) (cellMap F) (skeleton_succ F Z hmap)
    (cellMap_mem_skeleton_iff F hU Z hpt hmap) (cellMap_eq_iff F hU Z hpt hmap)

end Hocolim

end HomotopyCoherentDiagram
