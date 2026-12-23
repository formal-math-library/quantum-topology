/-
Lemmas only: moves in disjoint windows add up to even owners.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.Pieces
import Canon.Lemmas.FloerLinks.Detection.Forest.EvenOwners
import Canon.Lemmas.FloerLinks.Detection.Tongue.Push

/-!
# Moves in windows

A move changes a family of squares, and its curve, at the vertices of one window only, keeps the
pieces seen from outside of it and changes the parities of the owned vertices by the pieces of
some fixed squares outside the windows.  Moves whose windows are disjoint can be made one after
the other, so any set of them may be chosen, and one that makes all parities even gives even
owners.

## Main definitions

* `FloerLinks.Detection.AgreeAt`, `FloerLinks.Detection.SamePiece`,
  `FloerLinks.Detection.IsOwning`, `FloerLinks.Detection.ownedParity`
* `FloerLinks.Detection.IsWindowMove`: one move at a state.

## Main results

* `FloerLinks.Detection.exists_evenOwners_of_windowMoves`
-/

open Grid.Cubical Relation Finset

namespace FloerLinks.Detection

/-- Two states of families of squares are alike at the vertex: the same squares there with the same
signs and levels, and the same curve. -/
structure AgreeAt (X : Finset Square) (c : TongueState Square) (X' : Finset Square)
    (c' : TongueState Square) (v : Vertex) : Prop where
  /-- The same squares. -/
  mem : ∀ s, v ∈ squareVertices s → (s ∈ X' ↔ s ∈ X)
  /-- The same signs and levels. -/
  tags : ∀ s ∈ X, v ∈ squareVertices s → c'.τ s = c.τ s ∧ c'.lev s = c.lev s
  /-- The vertex is on both curves or on none. -/
  curve : v ∈ c'.S ↔ v ∈ c.S
  /-- On the curve the successor is the same. -/
  next : v ∈ c.S → c'.next v = c.next v

/-- States alike at a vertex in two steps are alike. -/
theorem AgreeAt.trans {X X' X'' : Finset Square} {c c' c'' : TongueState Square} {v : Vertex}
    (h : AgreeAt X c X' c' v) (h' : AgreeAt X' c' X'' c'' v) : AgreeAt X c X'' c'' v where
  mem s hs := (h'.mem s hs).trans (h.mem s hs)
  tags s hs hv :=
    have e := h'.tags s ((h.mem s hv).2 hs) hv
    ⟨e.1.trans (h.tags s hs hv).1, e.2.trans (h.tags s hs hv).2⟩
  curve := h'.curve.trans h.curve
  next hv := (h'.next (h.curve.2 hv)).trans (h.next hv)

/-- The square has a vertex off the set. -/
def IsOutside (W : Finset Vertex) (s : Square) : Prop := ∃ v ∈ squareVertices s, v ∉ W

/-- The squares are in one piece of the family. -/
def SamePiece (X : Finset Square) (c : TongueState Square) (t t' : Square) : Prop :=
  ∃ (h : t ∈ X) (h' : t' ∈ X), ReflTransGen
    (IsPieceStep c.S c.next (Subtype.val : X → Square) fun s => c.τ s.1) ⟨t, h⟩ ⟨t', h'⟩

variable {X X' : Finset Square} {c c' : TongueState Square} {t t' t'' : Square}

/-- Pieces are symmetric. -/
theorem SamePiece.symm (h : SamePiece X c t t') : SamePiece X c t' t := by
  obtain ⟨ht, ht', hr⟩ := h
  exact ⟨ht', ht, reflTransGen_isPieceStep_symm _ _ _ _ hr⟩

/-- Pieces are transitive. -/
theorem SamePiece.trans (h : SamePiece X c t t') (h' : SamePiece X c t' t'') :
    SamePiece X c t t'' := by
  obtain ⟨ht, _, hr⟩ := h
  obtain ⟨_, ht'', hr'⟩ := h'
  exact ⟨ht, ht'', hr.trans hr'⟩

/-- The owners are sole free squares of the vertices off the curve. -/
def IsOwning (X : Finset Square) (c : TongueState Square) (own : Vertex → Option Square) :
    Prop :=
  (∀ v r, own v = some r → v ∉ c.S ∧
    ∃ h : r ∈ X, IsSoleFreeAt (Subtype.val : X → Square) (fun s => c.τ s.1) ⟨r, h⟩ v) ∧
  ∀ s ∈ X, ∀ v ∈ squareVertices s, v ∉ c.S → (own v).isSome

open Classical in
/-- The vertices owned in the piece of a square, modulo two. -/
noncomputable def ownedParity (X : Finset Square) (c : TongueState Square)
    (own : Vertex → Option Square) (t : Square) : ZMod 2 :=
  (((X.biUnion squareVertices) \ c.S).filter fun v =>
    ∃ r, own v = some r ∧ SamePiece X c t r).card

open Classical in
/-- The squares of a list in the piece of a square, modulo two. -/
noncomputable def pieceParity (X : Finset Square) (c : TongueState Square) (l : List Square)
    (t : Square) : ZMod 2 :=
  l.countP fun r => decide (SamePiece X c t r)

/-- One move in the window `W`: nothing changes outside it, the pieces seen from outside are kept,
every square is in the piece of one outside, and the owned parities change by the pieces of the
squares in `l`. -/
def IsWindowMove (W : Finset Vertex) (l : List Square) (X : Finset Square)
    (c : TongueState Square) (own : Vertex → Option Square) (X' : Finset Square)
    (c' : TongueState Square) (own' : Vertex → Option Square) : Prop :=
  (∀ v, v ∉ W → AgreeAt X c X' c' v) ∧
  (∀ t ∈ X, ∀ r ∈ X, IsOutside W t → IsOutside W r →
    (SamePiece X' c' t r ↔ SamePiece X c t r)) ∧
  (∀ s ∈ X', ∃ r ∈ X, IsOutside W r ∧ SamePiece X' c' s r) ∧
  ∀ t ∈ X, IsOutside W t →
    ownedParity X' c' own' t = ownedParity X c own t + pieceParity X c l t

open Classical in
/-- **Any moves in disjoint windows can be made together.**  Let every move be possible at each
good state that is as the first one in its window.  Then moves that make the parities of all
pieces even lead to a good state with even owners. -/
theorem exists_evenOwners_of_windowMoves {κ : Type*} (win : κ → Finset Vertex)
    (mem : κ → List Square) (good : Finset Square → TongueState Square → Prop)
    {X₀ : Finset Square} {c₀ : TongueState Square} {own₀ : Vertex → Option Square}
    (hgood : good X₀ c₀) (hown : IsOwning X₀ c₀ own₀)
    (hdis : ∀ i j, i ≠ j → Disjoint (win i) (win j))
    (hmem : ∀ i, ∀ r ∈ mem i, r ∈ X₀ ∧ ∀ j, IsOutside (win j) r)
    (hanchor : ∀ s ∈ X₀, ∃ r ∈ X₀, (∀ j, IsOutside (win j) r) ∧ SamePiece X₀ c₀ s r)
    (hmove : ∀ i X c own, good X c → IsOwning X c own →
      (∀ v ∈ win i, AgreeAt X₀ c₀ X c v) →
      ∃ X' c' own', good X' c' ∧ IsOwning X' c' own' ∧
        IsWindowMove (win i) (mem i) X c own X' c' own')
    (x : Finset κ)
    (heven : ∀ t ∈ X₀, (∀ j, IsOutside (win j) t) →
      ownedParity X₀ c₀ own₀ t + ∑ i ∈ x, pieceParity X₀ c₀ (mem i) t = 0) :
    ∃ X c, good X c ∧
      HasEvenOwners c.S c.next (Subtype.val : X → Square) fun s => c.τ s.1 := by
  -- squares outside all windows stay, with their pieces
  suffices key : ∀ s : Finset κ, ∃ X c own, good X c ∧ IsOwning X c own ∧
      (∀ v, (∀ i ∈ s, v ∉ win i) → AgreeAt X₀ c₀ X c v) ∧
      (∀ t ∈ X₀, ∀ r ∈ X₀, (∀ j, IsOutside (win j) t) → (∀ j, IsOutside (win j) r) →
        (SamePiece X c t r ↔ SamePiece X₀ c₀ t r)) ∧
      (∀ t ∈ X₀, (∀ j, IsOutside (win j) t) → t ∈ X) ∧
      (∀ t ∈ X, ∃ r ∈ X₀, (∀ j, IsOutside (win j) r) ∧ SamePiece X c t r) ∧
      ∀ t ∈ X₀, (∀ j, IsOutside (win j) t) → ownedParity X c own t =
        ownedParity X₀ c₀ own₀ t + ∑ i ∈ s, pieceParity X₀ c₀ (mem i) t by
    obtain ⟨X, c, own, hg, ⟨how, htotal⟩, -, -, -, hanch, hpar⟩ := key x
    have hbi : (univ : Finset X).biUnion (fun r => squareVertices r.1) =
        X.biUnion squareVertices := by
      ext v
      simp
    refine ⟨X, c, hg, fun v => (own v).bind fun r => if h : r ∈ X then some ⟨r, h⟩ else none,
      fun v r hr => ?_, fun t v hv hvS => ?_, fun t => ?_⟩
    · obtain ⟨r', hr', he⟩ := Option.bind_eq_some_iff.1 hr
      obtain ⟨hvS, h, hfree⟩ := how v r' hr'
      rw [dif_pos h, Option.some.injEq] at he
      exact ⟨hvS, he ▸ hfree⟩
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (htotal t.1 t.2 v hv hvS)
      simp [hr, (how v r hr).2.1]
    · obtain ⟨r, hr₀, hout, hrt⟩ := hanch t.1 t.2
      have h0 := (hpar r hr₀ hout).trans (heven r hr₀ hout)
      rw [ownedParity, ZMod.natCast_eq_zero_iff_even] at h0
      convert h0 using 2
      rw [hbi]
      refine filter_congr fun v _ => ⟨?_, ?_⟩
      · rintro ⟨r', hr', hp⟩
        obtain ⟨u, hu, he⟩ := Option.bind_eq_some_iff.1 hr'
        obtain ⟨h, -⟩ := (how v u hu).2
        rw [dif_pos h, Option.some.injEq] at he
        subst he
        exact ⟨u, hu, hrt.symm.trans ⟨t.2, h, hp⟩⟩
      · rintro ⟨u, hu, hp⟩
        obtain ⟨ht, h, hp'⟩ := hrt.trans hp
        exact ⟨⟨u, h⟩, by simp [hu, h], hp'⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨X₀, c₀, own₀, hgood, hown, fun v _ => ⟨fun _ _ => .rfl, fun _ _ _ => ⟨rfl, rfl⟩, .rfl,
      fun _ => rfl⟩, fun _ _ _ _ _ _ => .rfl, fun _ ht _ => ht, hanchor, fun t _ _ => by simp⟩
  | insert i s hi ih =>
    obtain ⟨X, c, own, hg, ho, hagree, hpiece, hkeep, hanch, hpar⟩ := ih
    obtain ⟨X', c', own', hg', ho', hsame, hpiece', hanch', hpar'⟩ :=
      hmove i X c own hg ho fun v hv => hagree v fun j hj hvj =>
        disjoint_left.1 (hdis i j fun e => hi (e ▸ hj)) hv hvj
    refine ⟨X', c', own', hg', ho', fun v hv => ?_, fun t ht r hr hto hro => ?_,
      fun t ht hto => ?_, fun t ht => ?_, fun t ht hto => ?_⟩
    · exact (hagree v fun j hj => hv j (mem_insert_of_mem hj)).trans
        (hsame v (hv i (mem_insert_self i s)))
    · exact (hpiece' t (hkeep t ht hto) r (hkeep r hr hro) (hto i) (hro i)).trans
        (hpiece t ht r hr hto hro)
    · obtain ⟨v, hvt, hv⟩ := hto i
      exact ((hsame v hv).mem t hvt).2 (hkeep t ht hto)
    · obtain ⟨r, hr, hro, htr⟩ := hanch' t ht
      obtain ⟨r₀, hr₀, hro₀, hrr₀⟩ := hanch r hr
      exact ⟨r₀, hr₀, hro₀,
        htr.trans ((hpiece' r hr r₀ (hkeep r₀ hr₀ hro₀) hro (hro₀ i)).2 hrr₀)⟩
    · rw [hpar' t (hkeep t ht hto) (hto i), hpar t ht hto, sum_insert hi, add_assoc,
        add_comm (∑ j ∈ s, _) _]
      congr 2
      unfold pieceParity
      exact congrArg Nat.cast (List.countP_congr fun r hr => by
        simp only [decide_eq_true_eq]
        exact hpiece t ht r (hmem i r hr).1 hto (hmem i r hr).2)

end FloerLinks.Detection
