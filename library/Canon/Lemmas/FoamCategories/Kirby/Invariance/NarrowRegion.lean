/-
Regions of moves between caps below and cups above.
-/
import Canon.Lemmas.FoamCategories.Kirby.CurlPassing
import Canon.Lemmas.FoamCategories.Kirby.Invariance.LiftedRegion
import Canon.Lemmas.FoamCategories.Kirby.PlanarLoops

/-!
# Narrow regions

A cabled region of a move stands between junctions that only narrow it: caps below, from
multiplicities `A` to those of the marking, and cups above, up to multiplicities `D`.  Crossings at
its two ends and curls become crossings on `A` and `D`, which do not depend on the marking, and
on one of the two sides of each move what remains is caps followed by cups.  So any two markings
give a spanned pair in every degree from `-1` on.

## Main definitions

* `FoamCat.IsWidened`: multiplicities at most one turnback wider than the marking.
* `FoamCat.narrowWord`: the region between its two junctions.
* `FoamCat.IsNarrowRegion`: any two markings give a spanned pair.

## Main results

* `FoamCat.IsMoveRegion.isSpannedPair_narrow`: **the regions of moves are narrow.**
-/

open Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

variable {r a : ℕ}

/-- The multiplicities at the points of a level. -/
abbrev levelMultiplicities (w : Option (Fin r) → ℕ) (P : List (TangleStrand r)) : List ℕ :=
  P.map fun x => w x.1

/-- At each point of the level one more turnback at the place `a` at most. -/
abbrev IsWidened (a : ℕ) (w : Option (Fin r) → ℕ) (P : List (TangleStrand r)) (A : List ℕ) :
    Prop :=
  List.Forall₂ (fun x n => n = w x.1 ∨ (n = w x.1 + 2 ∧ a ≤ w x.1)) P A

variable {w w' : Option (Fin r) → ℕ} {P Q u v : List (TangleStrand r)} {A D : List ℕ}

/-- A row with more strands below is widened. -/
theorem isWidened_of_isRow_below : ∀ {P : List (TangleStrand r)} {A : List ℕ},
    IsTurnRow a P A (levelMultiplicities w P) →
      List.Forall₂ (· ≤ ·) (levelMultiplicities w P) A → IsWidened a w P A
  | [], [], _, _ => .nil
  | x :: P, n :: A, h, .cons hn hA => by
    refine .cons ?_ (isWidened_of_isRow_below h.2 hA)
    rcases (show IsTurnback a n (w x.1) from h.1) with e | ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      dsimp only at hn <;> omega
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-- A row with more strands above is widened. -/
theorem isWidened_of_isRow_above : ∀ {P : List (TangleStrand r)} {A : List ℕ},
    IsTurnRow a P (levelMultiplicities w P) A →
      List.Forall₂ (· ≤ ·) (levelMultiplicities w P) A → IsWidened a w P A
  | [], [], _, _ => .nil
  | x :: P, n :: A, h, .cons hn hA => by
    refine .cons ?_ (isWidened_of_isRow_above h.2 hA)
    rcases (show IsTurnback a (w x.1) n from h.1) with e | ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      dsimp only at hn <;> omega
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-- A widened point is a turnback on either side. -/
theorem isTurnback_of_widened {n m : ℕ} (h : n = m ∨ (n = m + 2 ∧ a ≤ m)) :
    IsTurnback a n m ∧ IsTurnback a m n ∧ m ≤ n := by
  rcases h with rfl | ⟨rfl, h⟩
  · exact ⟨Or.inl rfl, Or.inl rfl, le_rfl⟩
  · exact ⟨Or.inr (Or.inr ⟨rfl, h⟩), Or.inr (Or.inl ⟨rfl, h⟩), by omega⟩

/-- A widened level is a row on either side. -/
theorem IsWidened.isRow : ∀ {P : List (TangleStrand r)} {A : List ℕ}, IsWidened a w P A →
    IsTurnRow a P A (levelMultiplicities w P) ∧ IsTurnRow a P (levelMultiplicities w P) A
  | [], _, .nil => ⟨trivial, trivial⟩
  | _ :: _, _, .cons h hA => ⟨⟨(isTurnback_of_widened h).1, (IsWidened.isRow hA).1⟩,
      (isTurnback_of_widened h).2.1, (IsWidened.isRow hA).2⟩

/-- Narrowing a widened level takes caps alone. -/
theorem forall_cap_rowWord : ∀ {P : List (TangleStrand r)} {A : List ℕ}, IsWidened a w P A →
    ∀ p ∈ rowWord a P A (levelMultiplicities w P), ∃ i, p = PlanarPiece.cap i
  | [], _, .nil => by simp [rowWord, junctionWord]
  | x :: _, _, .cons h hA => fun p hp => by
    obtain ⟨h₁, -, h₃⟩ := isTurnback_of_widened h
    rw [levelMultiplicities, List.map_cons, rowWord_cons, List.mem_append] at hp
    exact hp.elim (forall_cap_slotWord h₁ h₃ x p)
      (forall_cap_map_move (forall_cap_rowWord hA) _ p)

/-- Widening a level takes cups alone. -/
theorem forall_cup_rowWord : ∀ {P : List (TangleStrand r)} {A : List ℕ}, IsWidened a w P A →
    ∀ p ∈ rowWord a P (levelMultiplicities w P) A, ∃ i, p = PlanarPiece.cup i
  | [], _, .nil => by simp [rowWord, junctionWord]
  | x :: _, _, .cons h hA => fun p hp => by
    obtain ⟨-, h₂, h₃⟩ := isTurnback_of_widened h
    rw [levelMultiplicities, List.map_cons, rowWord_cons, List.mem_append] at hp
    exact hp.elim (forall_cup_slotWord h₂ h₃ x p)
      (forall_cup_map_move (forall_cup_rowWord hA) _ p)

/-- Widened levels split along concatenation. -/
theorem isWidened_append_iff :
    IsWidened a w (u ++ v) A ↔ ∃ A₁ A₂, A = A₁ ++ A₂ ∧ IsWidened a w u A₁ ∧ IsWidened a w v A₂ := by
  constructor
  · intro h
    induction u generalizing A with
    | nil => exact ⟨[], A, rfl, .nil, h⟩
    | cons x u ih =>
      obtain ⟨n, A, hn, hA, rfl⟩ := List.forall₂_cons_left_iff.1 h
      obtain ⟨A₁, A₂, rfl, h₁, h₂⟩ := ih hA
      exact ⟨n :: A₁, A₂, rfl, .cons hn h₁, h₂⟩
  · rintro ⟨A₁, A₂, rfl, h₁, h₂⟩
    exact List.rel_append h₁ h₂

/-- Widened levels around two neighbours. -/
theorem isWidened_pair_iff {x y : TangleStrand r} :
    IsWidened a w (u ++ [x, y] ++ v) A ↔ ∃ A₁ α β A₂, A = A₁ ++ [α, β] ++ A₂ ∧
      IsWidened a w u A₁ ∧ (α = w x.1 ∨ (α = w x.1 + 2 ∧ a ≤ w x.1)) ∧
      (β = w y.1 ∨ (β = w y.1 + 2 ∧ a ≤ w y.1)) ∧ IsWidened a w v A₂ := by
  simp only [isWidened_append_iff, List.forall₂_cons_left_iff, List.forall₂_nil_left_iff]
  constructor
  · rintro ⟨_, A₂, rfl, ⟨A₁, _, rfl, h₁, α, _, hα, ⟨β, _, hβ, rfl, rfl⟩, rfl⟩, h₂⟩
    exact ⟨A₁, α, β, A₂, rfl, h₁, hα, hβ, h₂⟩
  · rintro ⟨A₁, α, β, A₂, rfl, h₁, hα, hβ, h₂⟩
    exact ⟨_, A₂, rfl, ⟨A₁, _, rfl, h₁, α, _, hα, ⟨β, _, hβ, rfl, rfl⟩, rfl⟩, h₂⟩

/-- Cabled cap layers are caps. -/
theorem forall_cap_cabledWord : ∀ {L : List (TangleLayer r)},
    (∀ l ∈ L, ∃ x, l.2.1 = Piece.cap x) → ∀ p ∈ cabledWord w L, ∃ i, p = PlanarPiece.cap i
  | [], _ => by simp [cabledWord]
  | l :: L, h => fun p hp => by
    obtain ⟨x, hx⟩ := h l List.mem_cons_self
    rw [cabledWord, hx, List.mem_append] at hp
    exact hp.elim (forall_cap_map_move (forall_cap_nestedCaps (w x.1)) _ p)
      (forall_cap_cabledWord (fun m hm => h m (List.mem_cons_of_mem _ hm)) p)

/-- Cabled cup layers are cups. -/
theorem forall_cup_cabledWord : ∀ {L : List (TangleLayer r)},
    (∀ l ∈ L, ∃ x, l.2.1 = Piece.cup x) → ∀ p ∈ cabledWord w L, ∃ i, p = PlanarPiece.cup i
  | [], _ => by simp [cabledWord]
  | l :: L, h => fun p hp => by
    obtain ⟨x, hx⟩ := h l List.mem_cons_self
    rw [cabledWord, hx, List.mem_append] at hp
    exact hp.elim (forall_cup_map_move (forall_cup_nestedCups (w x.1)) _ p)
      (forall_cup_cabledWord (fun m hm => h m (List.mem_cons_of_mem _ hm)) p)

/-! ### The words -/

/-- The cabled layers between the junction below and the one above. -/
abbrev narrowWord (a : ℕ) (w : Option (Fin r) → ℕ) (P : List (TangleStrand r))
    (S : List (TangleLayer r)) (Q : List (TangleStrand r)) (A D : List ℕ) : List PlanarPiece :=
  rowWord a P A (levelMultiplicities w P) ++ cabledWord w S ++
    rowWord a Q (levelMultiplicities w Q) D

/-- The word fits between the two lists. -/
theorem fits_narrowWord {S : List (TangleLayer r)}
    (hS : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P S Q) (hA : IsWidened a w P A)
    (hD : IsWidened a w Q D) :
    Fits A.sum (rowWord a P A (levelMultiplicities w P) ++ cabledWord w S) ∧
      wordAfter A.sum (rowWord a P A (levelMultiplicities w P) ++ cabledWord w S) =
        cabledWidth w Q ∧
      Fits A.sum (narrowWord a w P S Q A D) ∧
      wordAfter A.sum (narrowWord a w P S Q A D) = D.sum := by
  have h₁ := fits_comp (fits_rowWord hA.isRow.1) (fits_cabledWord w hS)
  have h₂ := fits_comp h₁ (fits_rowWord hD.isRow.2)
  exact ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩

variable (k : Type) [CommRing k]

/-- Any two markings of the region give a spanned pair between common junctions. -/
def IsNarrowRegion (a : ℕ) (δ : ℤ) (P : List (TangleStrand r)) (S : List (TangleLayer r))
    (Q : List (TangleStrand r)) : Prop :=
  ∀ ⦃w w' : Option (Fin r) → ℕ⦄ ⦃A D : List ℕ⦄, IsWidened a w P A → IsWidened a w' P A →
    IsWidened a w Q D → IsWidened a w' Q D →
      IsSpannedPair k δ A.sum (narrowWord a w P S Q A D) (narrowWord a w' P S Q A D)

variable {k} {δ : ℤ} {pw qw : List (TangleStrand r)} {x y : TangleStrand r} {o : Bool}
  {S S₁ S₂ : List (TangleLayer r)}

/-- **Caps below cups.** -/
theorem isNarrowRegion_capsCups (hδ : -1 ≤ δ)
    (hS : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P (S₁ ++ S₂) Q)
    (h₁ : ∀ l ∈ S₁, ∃ x, l.2.1 = Piece.cap x) (h₂ : ∀ l ∈ S₂, ∃ x, l.2.1 = Piece.cup x) :
    IsNarrowRegion k a δ P (S₁ ++ S₂) Q := by
  intro w w' A D hA hA' hD hD'
  have key : ∀ (w : Option (Fin r) → ℕ), IsWidened a w P A → IsWidened a w Q D →
      IsCapsCups A.sum (narrowWord a w P (S₁ ++ S₂) Q A D) := by
    intro w hA hD
    obtain ⟨-, -, hf, -⟩ := fits_narrowWord hS hA hD
    have hu : ∀ p ∈ rowWord a P A (levelMultiplicities w P) ++ cabledWord w S₁,
        ∃ i, p = PlanarPiece.cap i := fun p hp =>
      (List.mem_append.1 hp).elim (forall_cap_rowWord hA p) (forall_cap_cabledWord h₁ p)
    have hv : ∀ p ∈ cabledWord w S₂ ++ rowWord a Q (levelMultiplicities w Q) D,
        ∃ i, p = PlanarPiece.cup i := fun p hp =>
      (List.mem_append.1 hp).elim (forall_cup_cabledWord h₂ p) (forall_cup_rowWord hD p)
    have e : narrowWord a w P (S₁ ++ S₂) Q A D =
        (rowWord a P A (levelMultiplicities w P) ++ cabledWord w S₁) ++
          (cabledWord w S₂ ++ rowWord a Q (levelMultiplicities w Q) D) := by
      simp [narrowWord, cabledWord_append]
    exact ⟨by rw [e, wordCrossings_append, wordCrossings_of_caps hu, wordCrossings_of_cups hv],
      _, _, hu, hv, e ▸ hf, .of_eq e⟩
  exact isSpannedPair_of_loops (key w hA hD).hasLoops (key w' hA' hD').hasLoops (.refl _ _)
    (.refl _ _) (by omega)

/-- Nothing between the junctions. -/
theorem isNarrowRegion_nil (hδ : -1 ≤ δ) : IsNarrowRegion k a δ P [] P :=
  isNarrowRegion_capsCups hδ (S₁ := []) (S₂ := []) rfl (by simp) (by simp)

/-- **A crossing at the bottom becomes one below the junction.** -/
theorem IsNarrowRegion.cons_cross (h : IsNarrowRegion k a δ (pw ++ [y, x] ++ qw) S Q) :
    IsNarrowRegion k a δ (pw ++ [x, y] ++ qw) ((pw, Piece.cross x y o, qw) :: S) Q := by
  intro w w' A D hA hA' hD hD'
  obtain ⟨A₁, α, β, A₂, rfl, hA₁, hα, hβ, hA₂⟩ := isWidened_pair_iff.1 hA
  obtain ⟨B₁, α', β', B₂, e, hB₁, hα', hβ', hB₂⟩ := isWidened_pair_iff.1 hA'
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨rfl, e'⟩ := List.append_inj e (hA₁.length_eq.symm.trans hB₁.length_eq)
  obtain ⟨rfl, rfl, rfl⟩ : α = α' ∧ β = β' ∧ A₂ = B₂ := by simpa using e'
  have hv : IsCrossingWord (A₁ ++ [α, β] ++ A₂).sum
      ((grid o α β).map (PlanarPiece.move A₁.sum)) := by
    simpa [Nat.add_assoc] using (isCrossingWord_grid o α β).move A₁.sum A₂.sum
  have hs : (A₁ ++ [β, α] ++ A₂).sum = (A₁ ++ [α, β] ++ A₂).sum := by simp; omega
  have e₁ : ∀ (w : Option (Fin r) → ℕ), IsWidened a w pw A₁ → IsWidened a w qw A₂ →
      (α = w x.1 ∨ (α = w x.1 + 2 ∧ a ≤ w x.1)) → (β = w y.1 ∨ (β = w y.1 + 2 ∧ a ≤ w y.1)) →
      IsotopyMove (A₁ ++ [α, β] ++ A₂).sum
        (narrowWord a w (pw ++ [x, y] ++ qw) ((pw, Piece.cross x y o, qw) :: S) Q
          (A₁ ++ [α, β] ++ A₂) D)
        ((grid o α β).map (PlanarPiece.move A₁.sum) ++
          narrowWord a w (pw ++ [y, x] ++ qw) S Q (A₁ ++ [β, α] ++ A₂) D) := by
    intro w h₁ h₂ hx hy
    have h := crossing_slide o h₁.isRow.1 h₂.isRow.1 (isTurnback_of_widened hx).1
      (isTurnback_of_widened hy).1 x y
    rw [show A₁.sum + (α + β) + A₂.sum = (A₁ ++ [α, β] ++ A₂).sum by simp; omega] at h
    simpa [narrowWord, levelMultiplicities, cabledWord, cabledPiece, Piece.cross, cabledWidth]
      using ((IsotopyMove.of_wordMove h.symm).append (cabledWord w S)).append
        (rowWord a Q (levelMultiplicities w Q) D)
  have h' := h (isWidened_pair_iff.2 ⟨A₁, β, α, A₂, rfl, hA₁, hβ, hα, hA₂⟩)
    (isWidened_pair_iff.2 ⟨A₁, β, α, A₂, rfl, hB₁, hβ', hα', hB₂⟩) hD hD'
  exact ((hs ▸ h').prepend_crossings hv).of_move (e₁ w hA₁ hA₂ hα hβ) (e₁ w' hB₁ hB₂ hα' hβ')

/-- **A crossing on top becomes one above the junction.** -/
theorem IsNarrowRegion.append_cross (h : IsNarrowRegion k a δ P S (pw ++ [x, y] ++ qw))
    (hS : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P S (pw ++ [x, y] ++ qw)) :
    IsNarrowRegion k a δ P (S ++ [(pw, Piece.cross x y o, qw)]) (pw ++ [y, x] ++ qw) := by
  intro w w' A D hA hA' hD hD'
  obtain ⟨D₁, β, α, D₂, rfl, hD₁, hβ, hα, hD₂⟩ := isWidened_pair_iff.1 hD
  obtain ⟨B₁, β', α', B₂, e, hB₁, hβ', hα', hB₂⟩ := isWidened_pair_iff.1 hD'
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨rfl, e'⟩ := List.append_inj e (hD₁.length_eq.symm.trans hB₁.length_eq)
  obtain ⟨rfl, rfl, rfl⟩ : β = β' ∧ α = α' ∧ D₂ = B₂ := by simpa using e'
  have hE := isWidened_pair_iff.2 ⟨D₁, α, β, D₂, rfl, hD₁, hα, hβ, hD₂⟩
  have hE' := isWidened_pair_iff.2 ⟨D₁, α, β, D₂, rfl, hB₁, hα', hβ', hB₂⟩
  have hv : IsCrossingWord
      (wordAfter A.sum (narrowWord a w P S (pw ++ [x, y] ++ qw) A (D₁ ++ [α, β] ++ D₂)))
      ((grid o α β).map (PlanarPiece.move D₁.sum)) := by
    rw [(fits_narrowWord hS hA hE).2.2.2]
    simpa [Nat.add_assoc] using (isCrossingWord_grid o α β).move D₁.sum D₂.sum
  have e₁ : ∀ (w : Option (Fin r) → ℕ), IsWidened a w P A → IsWidened a w pw D₁ →
      IsWidened a w qw D₂ → (α = w x.1 ∨ (α = w x.1 + 2 ∧ a ≤ w x.1)) →
      (β = w y.1 ∨ (β = w y.1 + 2 ∧ a ≤ w y.1)) →
      IsotopyMove A.sum
        (narrowWord a w P (S ++ [(pw, Piece.cross x y o, qw)]) (pw ++ [y, x] ++ qw) A
          (D₁ ++ [β, α] ++ D₂))
        (narrowWord a w P S (pw ++ [x, y] ++ qw) A (D₁ ++ [α, β] ++ D₂) ++
          (grid o α β).map (PlanarPiece.move D₁.sum)) := by
    intro w hA h₁ h₂ hx hy
    obtain ⟨f, f', -, -⟩ := fits_narrowWord hS hA
      (isWidened_pair_iff.2 ⟨D₁, α, β, D₂, rfl, h₁, hx, hy, h₂⟩)
    have h := crossing_slide o h₁.isRow.2 h₂.isRow.2 (isTurnback_of_widened hx).2.1
      (isTurnback_of_widened hy).2.1 x y
    have hs : wordAfter A.sum (rowWord a P A (levelMultiplicities w P) ++ cabledWord w S) =
        cabledWidth w pw + (w x.1 + w y.1) + cabledWidth w qw := by
      rw [f']
      simp [Nat.add_assoc]
    have h' := IsotopyMove.append_left f (hs.symm ▸ IsotopyMove.of_wordMove h)
    simpa [narrowWord, levelMultiplicities, cabledWord, cabledWord_append, cabledPiece,
      Piece.cross, cabledWidth] using h'
  exact (IsSpannedPair.append_crossings (h hA hA' hE hE') hv).of_move
    (e₁ w hA hD₁ hD₂ hα hβ) (e₁ w' hA' hB₁ hB₂ hα' hβ')

/-- **A cabled curl passes caps.** -/
theorem isotopyMove_curlRight_rowWord {A₁ A₂ : List ℕ} {n : ℕ} (o : Bool)
    (h₁ : IsWidened a w pw A₁) (hn : n = w x.1 ∨ (n = w x.1 + 2 ∧ a ≤ w x.1))
    (h₂ : IsWidened a w qw A₂) :
    IsotopyMove (A₁ ++ [n] ++ A₂).sum
      (rowWord a (pw ++ [x] ++ qw) (A₁ ++ [n] ++ A₂)
          (levelMultiplicities w (pw ++ [x] ++ qw)) ++
        (curlRight o (w x.1)).map (PlanarPiece.move (cabledWidth w pw)))
      ((curlRight o n).map (PlanarPiece.move A₁.sum) ++
        rowWord a (pw ++ [x] ++ qw) (A₁ ++ [n] ++ A₂)
          (levelMultiplicities w (pw ++ [x] ++ qw))) := by
  have t := (isTurnback_of_widened hn).1
  obtain ⟨fp, fp'⟩ := fits_rowWord h₁.isRow.1
  obtain ⟨fq, fq'⟩ := fits_rowWord h₂.isRow.1
  obtain ⟨fs, fs'⟩ := t.fits_slotWord x
  have cs : wordCrossings (slotWord a x n (w x.1)) = 0 :=
    wordCrossings_of_caps (forall_cap_slotWord t (isTurnback_of_widened hn).2.2 x)
  have hrow : rowWord a (pw ++ [x] ++ qw) (A₁ ++ [n] ++ A₂)
      (levelMultiplicities w (pw ++ [x] ++ qw)) =
      rowWord a pw A₁ (levelMultiplicities w pw) ++
        ((slotWord a x n (w x.1)).map (PlanarPiece.move (cabledWidth w pw)) ++
          (rowWord a qw A₂ (levelMultiplicities w qw)).map
            (PlanarPiece.move (cabledWidth w pw + w x.1))) := by
    have h₃ : IsTurnRow a [x] [n] [w x.1] := ⟨t, trivial⟩
    rw [List.append_assoc pw, List.append_assoc A₁, levelMultiplicities, List.map_append,
      rowWord_append h₁.isRow.1, List.map_append, List.map_cons, List.map_nil,
      rowWord_append h₃, rowWord_cons,
      show rowWord a ([] : List (TangleStrand r)) [] [] = [] from rfl]
    simp [levelMultiplicities, cabledWidth, List.map_map, Function.comp_def]
  set c := cabledWidth w pw
  set m := w x.1
  have fn := fits_curlRight o n
  have fm := fits_curlRight o m
  have s₁ := IsotopyMove.between (n := A₁.sum + n + A₂.sum) (c := 0) (y := A₂.sum)
    ((slotWord a x n m).map (PlanarPiece.move c) ++
      (rowWord a qw A₂ (levelMultiplicities w qw)).map (PlanarPiece.move (c + m))) (u := [])
    (N := A₁.sum + n + A₂.sum) ⟨trivial, rfl⟩
    (IsotopyMove.far (N := A₁.sum + n) (c := 0) (x := 0) (y := 0) ⟨fp, fp'⟩ fn.1 (by omega)).symm
    (by omega)
  have s₂ := IsotopyMove.between (n := A₁.sum + n + A₂.sum) (c := c) (y := A₂.sum)
    ((rowWord a qw A₂ (levelMultiplicities w qw)).map (PlanarPiece.move (c + m)))
    (u := rowWord a pw A₁ (levelMultiplicities w pw)) (N := c + n + A₂.sum)
    ⟨(fp.pad n).pad _, by rw [(fp.pad n).wordAfter_pad, fp.wordAfter_pad, fp']; rfl⟩
    (IsotopyMove.curlRight_word o fs cs) (by omega)
  have s₃ := IsotopyMove.between (n := A₁.sum + n + A₂.sum) (c := 0) (y := 0) []
    (u := rowWord a pw A₁ (levelMultiplicities w pw) ++
      (slotWord a x n m).map (PlanarPiece.move c))
    (N := c + m + A₂.sum)
    ⟨fits_append.2 ⟨(fp.pad n).pad _, by
        rw [(fp.pad n).wordAfter_pad, fp.wordAfter_pad, fp']; exact (fs.move c).pad _⟩, by
      rw [wordAfter_append, (fp.pad n).wordAfter_pad, fp.wordAfter_pad, fp']
      exact ((fs.move c).wordAfter_pad _).trans (by rw [fs.wordAfter_move, fs'])⟩
    (IsotopyMove.far (N := c + m + A₂.sum) (c := c) (x := 0) (y := 0) fm fq (by omega))
    (by omega)
  rw [show (A₁ ++ [n] ++ A₂).sum = A₁.sum + n + A₂.sum by simp [Nat.add_assoc], hrow]
  simp only [List.map_append, List.map_map, Function.comp_def, move_move, map_move_zero,
    Nat.zero_add, Nat.add_zero, List.append_assoc, List.nil_append, List.append_nil, fs',
    show (levelMultiplicities w pw).sum = c from rfl] at s₁ s₂ s₃ ⊢
  exact (s₁.trans (s₂.trans s₃)).symm

/-- **A curl becomes one below the junction.** -/
theorem isNarrowRegion_curl (hδ : -1 ≤ δ) :
    IsNarrowRegion k a δ (pw ++ [x] ++ qw)
      (([([x], Piece.cup x, []), ([], Piece.cross x x o, [TangleStrand.reverse x]),
        ([x], Piece.cap (TangleStrand.reverse x), [])] : List (TangleLayer r)).map
          (Layer.whisker pw qw))
      (pw ++ [x] ++ qw) := by
  set M : List (TangleLayer r) := [([x], Piece.cup x, []),
    ([], Piece.cross x x o, [TangleStrand.reverse x]),
    ([x], Piece.cap (TangleStrand.reverse x), [])]
  have hM : ∀ w : Option (Fin r) → ℕ, cabledWord w (M.map (Layer.whisker pw qw)) =
      (curlRight o (w x.1)).map (PlanarPiece.move (cabledWidth w pw)) := fun w => by
    simp [M, cabledWord, cabledPiece, curlRight, Layer.whisker, TangleStrand.reverse,
      Piece.cup, Piece.cross, Piece.cap, List.map_map, Function.comp_def]
  intro w w' A D hA hA' hD hD'
  obtain ⟨_, A₂, rfl, hl, hA₂⟩ := isWidened_append_iff.1 hA
  obtain ⟨A₁, _, rfl, hA₁, hn⟩ := isWidened_append_iff.1 hl
  obtain ⟨n, _, hx, hnil, rfl⟩ := List.forall₂_cons_left_iff.1 hn
  obtain rfl := List.forall₂_nil_left_iff.1 hnil
  obtain ⟨_, B₂, e, hl', hB₂⟩ := isWidened_append_iff.1 hA'
  obtain ⟨rfl, rfl⟩ := List.append_inj e (hl.length_eq.symm.trans hl'.length_eq)
  obtain ⟨B₁, _, e₀, hB₁, hn'⟩ := isWidened_append_iff.1 hl'
  obtain ⟨n', _, hx', hnil, rfl⟩ := List.forall₂_cons_left_iff.1 hn'
  obtain rfl := List.forall₂_nil_left_iff.1 hnil
  obtain ⟨rfl, e'⟩ := List.append_inj e₀ (hA₁.length_eq.symm.trans hB₁.length_eq)
  obtain rfl : n = n' := List.singleton_inj.1 e'
  have e₁ : ∀ (w : Option (Fin r) → ℕ), IsWidened a w pw A₁ →
      (n = w x.1 ∨ (n = w x.1 + 2 ∧ a ≤ w x.1)) → IsWidened a w qw A₂ →
      IsotopyMove (A₁ ++ [n] ++ A₂).sum
        (narrowWord a w (pw ++ [x] ++ qw) (M.map (Layer.whisker pw qw)) (pw ++ [x] ++ qw)
          (A₁ ++ [n] ++ A₂) D)
        ((curlRight o n).map (PlanarPiece.move A₁.sum) ++
          narrowWord a w (pw ++ [x] ++ qw) [] (pw ++ [x] ++ qw) (A₁ ++ [n] ++ A₂) D) := by
    intro w h₁ hn h₂
    simpa [narrowWord, hM, cabledWord, List.append_assoc] using
      (isotopyMove_curlRight_rowWord o h₁ hn h₂).append
        (rowWord a (pw ++ [x] ++ qw) (levelMultiplicities w (pw ++ [x] ++ qw)) D)
  have hu := isShiftedCrossings_curlRight (k := k) o n A₁.sum A₂.sum
  rw [show A₁.sum + n + A₂.sum = (A₁ ++ [n] ++ A₂).sum by simp [Nat.add_assoc]] at hu
  exact ((isNarrowRegion_nil hδ hA hA' hD hD').prepend_shiftedCrossings hu).of_move
    (e₁ w hA₁ hx hA₂) (e₁ w' hB₁ hx' hB₂)

/-! ### The moves -/

/-- One layer. -/
theorem isNarrowRegion_singleton (hδ : -1 ≤ δ) (l : TangleLayer r) :
    IsNarrowRegion k a δ (l.dom TangleStrand.reverse PEmpty.elim) [l]
      (l.cod TangleStrand.reverse PEmpty.elim) := by
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  · exact isNarrowRegion_capsCups hδ (S₁ := [_]) (S₂ := []) ⟨rfl, rfl⟩
      (fun l hl => ⟨x, by rw [List.mem_singleton.1 hl]; rfl⟩) (by simp)
  · exact isNarrowRegion_capsCups hδ (S₁ := []) (S₂ := [_]) ⟨rfl, rfl⟩ (by simp)
      (fun l hl => ⟨x, by rw [List.mem_singleton.1 hl]; rfl⟩)
  · exact (isNarrowRegion_nil hδ).cons_cross

/-- Two layers, not a cup followed by a cap. -/
theorem isNarrowRegion_pair (hδ : -1 ≤ δ) {l₁ l₂ : TangleLayer r}
    (hw : l₁.cod TangleStrand.reverse PEmpty.elim = l₂.dom TangleStrand.reverse PEmpty.elim)
    (hne : ∀ x y, l₁.2.1 = Piece.cup x → l₂.2.1 ≠ Piece.cap y) :
    IsNarrowRegion k a δ (l₁.dom TangleStrand.reverse PEmpty.elim) [l₁, l₂]
      (l₂.cod TangleStrand.reverse PEmpty.elim) := by
  have h₁ := isNarrowRegion_singleton (k := k) (a := a) hδ l₁
  have h₂ := isNarrowRegion_singleton (k := k) (a := a) hδ l₂
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l₁
  · exact f.elim
  · obtain ⟨p₂, f | x₂ | x₂ | ⟨x₂, y₂, o₂⟩, q₂⟩ := l₂
    · exact f.elim
    · exact isNarrowRegion_capsCups hδ (S₁ := [_, _]) (S₂ := []) ⟨rfl, hw, rfl⟩
        (List.forall_mem_cons.2 ⟨⟨_, rfl⟩, List.forall_mem_singleton.2 ⟨_, rfl⟩⟩) (by simp)
    · exact isNarrowRegion_capsCups hδ (S₁ := [_]) (S₂ := [_]) ⟨rfl, hw, rfl⟩
        (List.forall_mem_singleton.2 ⟨_, rfl⟩) (List.forall_mem_singleton.2 ⟨_, rfl⟩)
    · exact (hw ▸ h₁).append_cross ⟨rfl, hw⟩
  · obtain ⟨p₂, f | x₂ | x₂ | ⟨x₂, y₂, o₂⟩, q₂⟩ := l₂
    · exact f.elim
    · exact (hne x x₂ rfl rfl).elim
    · exact isNarrowRegion_capsCups hδ (S₁ := []) (S₂ := [_, _]) ⟨rfl, hw, rfl⟩ (by simp)
        (List.forall_mem_cons.2 ⟨⟨_, rfl⟩, List.forall_mem_singleton.2 ⟨_, rfl⟩⟩)
    · exact (hw ▸ h₁).append_cross ⟨rfl, hw⟩
  · refine IsNarrowRegion.cons_cross ?_
    rw [← hw] at h₂
    exact h₂

variable {R R' : List (TangleLayer r)}

/-- **One side of the region of a move is narrow.** -/
theorem IsMoveRegion.exists_isNarrowRegion (h : IsMoveRegion P R R' Q) (hδ : -1 ≤ δ) :
    ∃ S, (S = R ∨ S = R') ∧ IsNarrowRegion k a δ P S Q := by
  have single : ∀ {L : List (TangleLayer r)}, L.length = 1 →
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q →
        IsNarrowRegion k a δ P L Q := by
    intro L hL hP
    obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 hL
    obtain ⟨rfl, rfl⟩ := hP
    exact isNarrowRegion_singleton hδ l
  have pair : ∀ {l₁ l₂ : TangleLayer r},
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P [l₁, l₂] Q →
        (∀ x y, l₁.2.1 = Piece.cup x → l₂.2.1 ≠ Piece.cap y) →
          IsNarrowRegion k a δ P [l₁, l₂] Q := by
    intro l₁ l₂ hP hne
    obtain ⟨rfl, hw, rfl⟩ := hP
    exact isNarrowRegion_pair hδ hw hne
  obtain ⟨E, F, M, M', p, q, hm, rfl, rfl, hP, hP', ⟨hM', rfl, rfl⟩ | ⟨rfl, hl⟩⟩ := h
  swap
  · exact ⟨_, Or.inr rfl, single (by simpa using hl) hP'⟩
  simp only [List.nil_append, List.append_nil] at hP hP' ⊢
  rcases hm with (⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
    ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | ⟨-, f, -⟩) |
    ⟨x, o, rfl, rfl⟩
  all_goals first
    | exact f.elim
    | exact absurd rfl hM'
    | simp only [List.map_cons, List.map_nil] at hP hP'
  · by_cases hgh : ∃ x y, g = Piece.cup x ∧ h = Piece.cap y
    · obtain ⟨x, y, rfl, rfl⟩ := hgh
      exact ⟨_, Or.inr rfl, pair hP' fun x' y' e => by
        simp [Layer.whisker, Piece.cup, Piece.cap] at e⟩
    · exact ⟨_, Or.inl rfl, pair hP fun x y e e' => hgh ⟨x, y, e, e'⟩⟩
  · exact ⟨_, Or.inl rfl, pair hP fun x' y' e => by
      simp [Layer.whisker, Piece.cup, Piece.cross] at e⟩
  · exact ⟨_, Or.inl rfl, pair hP fun x' y' _ e => by
      simp [Layer.whisker, Piece.cap, Piece.cross] at e⟩
  · obtain ⟨rfl, hw, hw₂, rfl⟩ := hP
    refine ⟨_, Or.inl rfl, IsNarrowRegion.cons_cross ?_⟩
    have h := isNarrowRegion_pair (k := k) (a := a) hδ hw₂ fun _ _ e => by
      simp [Layer.whisker, Piece.cup, Piece.cross] at e
    rw [← hw] at h
    exact h
  · obtain ⟨e, -, -, rfl⟩ := hP
    refine ⟨_, Or.inl rfl, ?_⟩
    rw [e]
    simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cup, Piece.cap,
      TangleStrand.reverse] using
      isNarrowRegion_curl (k := k) (a := a) (pw := p) (qw := q) (x := x) (o := o) hδ

/-- **The regions of moves are narrow**: two markings of either side between common caps below
and common cups above give a spanned pair in every degree from `-1` on. -/
theorem IsMoveRegion.isSpannedPair_narrow (h : IsMoveRegion P R R' Q) (hδ : -1 ≤ δ)
    (hA : IsTurnRow a P A (levelMultiplicities w P))
    (hA' : IsTurnRow a P A (levelMultiplicities w' P))
    (hD : IsTurnRow a Q (levelMultiplicities w Q) D)
    (hD' : IsTurnRow a Q (levelMultiplicities w' Q) D)
    (hle : List.Forall₂ (· ≤ ·) (levelMultiplicities w P) A)
    (hle' : List.Forall₂ (· ≤ ·) (levelMultiplicities w' P) A)
    (hge : List.Forall₂ (· ≤ ·) (levelMultiplicities w Q) D)
    (hge' : List.Forall₂ (· ≤ ·) (levelMultiplicities w' Q) D)
    {S S' : List (TangleLayer r)} (hS : S = R ∨ S = R') (hS' : S' = R ∨ S' = R') :
    IsSpannedPair k δ A.sum (narrowWord a w P S Q A D) (narrowWord a w' P S' Q A D) := by
  obtain ⟨S₀, hS₀, hn⟩ := h.exists_isNarrowRegion (k := k) (a := a) hδ
  obtain ⟨hP, hP'⟩ : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P R Q ∧
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P R' Q := by
    obtain ⟨E, F, M, M', p, q, -, -, -, h₁, h₂, -⟩ := h
    exact ⟨h₁, h₂⟩
  have move : ∀ (v : Option (Fin r) → ℕ), IsTurnRow a P A (levelMultiplicities v P) →
      ∀ {T : List (TangleLayer r)}, (T = R ∨ T = R') →
        IsotopyMove A.sum (narrowWord a v P T Q A D) (narrowWord a v P S₀ Q A D) := by
    intro v hv T hT
    obtain ⟨f, f'⟩ := fits_rowWord hv
    have e := isotopyMove_cabledWord_tangleStep v h.tangleStep hP
    have e' : IsotopyMove (cabledWidth v P) (cabledWord v T) (cabledWord v S₀) := by
      rcases hT with rfl | rfl <;> rcases hS₀ with rfl | rfl
      exacts [.refl _ _, e, e.symm, .refl _ _]
    exact (IsotopyMove.append_left f (f'.symm ▸ e')).append _
  exact (hn (isWidened_of_isRow_below hA hle) (isWidened_of_isRow_below hA' hle')
    (isWidened_of_isRow_above hD hge) (isWidened_of_isRow_above hD' hge')).of_move
    (move w hA hS) (move w' hA' hS')

end FoamCat

end
