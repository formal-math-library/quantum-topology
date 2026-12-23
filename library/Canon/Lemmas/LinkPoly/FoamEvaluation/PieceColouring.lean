/-
Colourings of webs on the pieces of a resolution.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWeb

/-!
# Colourings on pieces

A colouring of the web of thicknesses `g` on the pieces of a resolution is the same as a set of
`g x` pigments at every piece `x`, each pigment conserved at every point.  Adding one pigment
along a change of the thicknesses keeps the conservation, so such a colouring changes whenever the
pigment is there to be taken away and absent where it is added.

* `GlFoam.DrawnDiagram.IsPieceColouring`: these sets of pigments.
* `GlFoam.DrawnDiagram.webColour`: the sets of a colouring of the web.
* `GlFoam.DrawnDiagram.IsPigmentChange`: a change by one pigment.
* `GlFoam.DrawnDiagram.exists_pigmentChange`: it exists.
-/

namespace GlFoam

namespace DrawnDiagram

variable (D : DrawnDiagram) {N : ℕ}

open Classical in
/-- Sets of `g x` pigments at the pieces, each pigment conserved at every point. -/
structure IsPieceColouring (g : D.Piece → ℕ) (κ : D.Piece → Finset (Fin N)) : Prop where
  /-- As many pigments as the thickness. -/
  card : ∀ x, (κ x).card = g x
  /-- What comes in goes out. -/
  flow : ∀ p i, ∑ x, (if i ∈ κ x then (1 : ℤ) else 0) *
    ((if D.pieceHead x = p then 1 else 0) - if D.pieceTail x = p then 1 else 0) = 0

open Classical in
/-- The pigments `κ'` are `κ` with `a` added along the change of thickness from `g` to `g'`. -/
def IsPigmentChange (a : Fin N) (g g' : D.Piece → ℕ) (κ κ' : D.Piece → Finset (Fin N)) : Prop :=
  ∀ x i, (if i ∈ κ' x then (1 : ℤ) else 0) = (if i ∈ κ x then 1 else 0) +
    if a = i then (g' x : ℤ) - g x else 0

open Classical in
/-- The pigments on the pieces of a colouring of a web of thicknesses. -/
noncomputable def webColour (g : D.Piece → ℕ) (γ : Fin (D.pieceSupport g).card → Finset (Fin N))
    (x : D.Piece) : Finset (Fin N) :=
  if h : ∃ e, D.supportAt g e = x then γ h.choose else ∅

variable {D} {r r' : D.State} {g g' : D.Piece → ℕ} {a : Fin N}
  {κ κ' κ'' : D.Piece → Finset (Fin N)}

/-- The pigments of the piece of a segment. -/
theorem webColour_supportAt (γ : Fin (D.pieceSupport g).card → Finset (Fin N))
    (e : Fin (D.pieceSupport g).card) : D.webColour g γ (D.supportAt g e) = γ e := by
  have h : ∃ e', D.supportAt g e' = D.supportAt g e := ⟨e, rfl⟩
  rw [webColour, dif_pos h]
  exact congrArg γ (supportAt_injective h.choose_spec)

/-- A piece without thickness has no pigment. -/
theorem webColour_of_absent (γ : Fin (D.pieceSupport g).card → Finset (Fin N)) {x : D.Piece}
    (hx : g x = 0) : D.webColour g γ x = ∅ :=
  dif_neg fun ⟨e, he⟩ => thickness_supportAt e (he ▸ hx)

/-- The segments are read back from the pieces. -/
theorem webColour_injective : Function.Injective (D.webColour (N := N) g) := fun γ γ' h =>
  funext fun e => by rw [← webColour_supportAt γ e, h, webColour_supportAt]

/-- For a resolution these are its pigments on pieces. -/
theorem webColour_pieceThickness (r : D.State)
    (γ : Fin (D.resolution r).numEdges → Finset (Fin N)) :
    D.webColour (D.pieceThickness r) γ = D.pieceColour r γ := by
  funext x
  by_cases hx : D.pieceThickness r x = 0
  · rw [webColour_of_absent (g := D.pieceThickness r) γ hx, D.pieceColour_of_absent γ hx]
  · obtain ⟨e, rfl⟩ := D.exists_pieceAt hx
    rw [D.pieceColour_pieceAt γ e]
    exact webColour_supportAt (g := D.pieceThickness r) γ e

/-- Pigments on pieces come from the segments. -/
theorem IsPieceColouring.webColour_comp (hκ : D.IsPieceColouring g κ) :
    D.webColour g (fun e => κ (D.supportAt g e)) = κ := by
  funext x
  by_cases hx : g x = 0
  · rw [webColour_of_absent _ hx, eq_comm, ← Finset.card_eq_zero, hκ.card, hx]
  · obtain ⟨e, rfl⟩ := exists_supportAt hx
    exact webColour_supportAt _ e

open Classical in
/-- Colourings of the web are the colourings on pieces. -/
theorem isPieceColouring_webColour_iff (h : D.IsThinning r g)
    {γ : Fin (D.pieceSupport g).card → Finset (Fin N)} :
    D.IsPieceColouring g (D.webColour g γ) ↔ (D.pieceWeb h).IsColouring γ := by
  have hflow : ∀ p i, (∑ e, (if i ∈ γ e then (1 : ℤ) else 0) *
      ((if (D.pieceWeb h).head e = p then 1 else 0) -
        if (D.pieceWeb h).tail e = p then 1 else 0)) =
      ∑ x, (if i ∈ D.webColour g γ x then (1 : ℤ) else 0) *
        ((if D.pieceHead x = p then 1 else 0) - if D.pieceTail x = p then 1 else 0) := by
    intro p i
    rw [← sum_supportAt (g := g) (fun x => (if i ∈ D.webColour g γ x then (1 : ℤ) else 0) *
      ((if D.pieceHead x = p then 1 else 0) - if D.pieceTail x = p then 1 else 0))
      fun x hx => by simp [webColour_of_absent γ hx]]
    refine Finset.sum_congr rfl fun e _ => ?_
    show _ = (if i ∈ D.webColour g γ (D.supportAt g e) then (1 : ℤ) else 0) * _
    rw [webColour_supportAt γ e]
    rfl
  refine Iff.trans ?_ PlaneWeb.isColouring_iff_sum.symm
  constructor
  · intro hγ
    refine ⟨fun e => ?_, fun p i => (hflow p i).trans (hγ.flow p i)⟩
    rw [← webColour_supportAt γ e]
    exact hγ.card _
  · rintro ⟨hcard, hsum⟩
    refine ⟨fun x => ?_, fun p i => (hflow p i).symm.trans (hsum p i)⟩
    by_cases hx : g x = 0
    · rw [webColour_of_absent γ hx, hx, Finset.card_empty]
    · obtain ⟨e, rfl⟩ := exists_supportAt hx
      exact (congrArg Finset.card (webColour_supportAt γ e)).trans (hcard e)

/-- Pigments on pieces form a colouring of the web. -/
theorem IsPieceColouring.exists_colouring (hκ : D.IsPieceColouring g κ) (h : D.IsThinning r g) :
    ∃ γ : Fin (D.pieceWeb h).numEdges → Finset (Fin N),
      (D.pieceWeb h).IsColouring γ ∧ D.webColour g γ = κ :=
  ⟨fun e => κ (D.supportAt g e),
    (isPieceColouring_webColour_iff h).1 (hκ.webColour_comp.symm ▸ hκ), hκ.webColour_comp⟩

/-- A piece without thickness has no pigment. -/
theorem IsPieceColouring.eq_empty (hκ : D.IsPieceColouring g κ) {x : D.Piece} (hx : g x = 0) :
    κ x = ∅ :=
  Finset.card_eq_zero.1 ((hκ.card x).trans hx)

/-- Where no thickness changes, no pigment changes. -/
theorem IsPigmentChange.eq_of_eq (h : D.IsPigmentChange a g g' κ κ') {x : D.Piece}
    (hx : g' x = g x) : κ' x = κ x := by
  ext i
  have := h x i
  rw [hx, sub_self] at this
  split_ifs at this <;> simp_all

/-- Between resolutions such a change is a step of the pigment. -/
theorem isPigmentChange_pieceThickness_iff :
    D.IsPigmentChange a (D.pieceThickness r) (D.pieceThickness r') κ κ' ↔
      D.IsColourStep a r r' κ κ' :=
  Iff.rfl

/-- The change is determined by the pigment. -/
theorem IsPigmentChange.unique (h : D.IsPigmentChange a g g' κ κ')
    (h' : D.IsPigmentChange a g g' κ κ'') : κ' = κ'' := by
  funext x
  ext i
  have := (h x i).trans (h' x i).symm
  split_ifs at this <;> simp_all

/-- A change read backwards. -/
theorem IsPigmentChange.symm (h : D.IsPigmentChange a g g' κ κ') :
    D.IsPigmentChange a g' g κ' κ := fun x i => by
  have := h x i
  split_ifs at this ⊢ <;> omega

/-- Where the thickness rises by one the pigment is new, and then present. -/
theorem IsPigmentChange.of_succ (h : D.IsPigmentChange a g g' κ κ') {x : D.Piece}
    (hx : g' x = g x + 1) : a ∉ κ x ∧ κ' x = insert a (κ x) := by
  have ha : a ∉ κ x ∧ a ∈ κ' x := by
    have := h x a
    rw [hx] at this
    split_ifs at this with h1 h2 <;> first | exact ⟨h2, h1⟩ | omega
  refine ⟨ha.1, Finset.ext fun i => ?_⟩
  have := h x i
  by_cases hi : a = i
  · subst hi
    simp [ha.2]
  · rw [if_neg hi, add_zero] at this
    rw [Finset.mem_insert]
    split_ifs at this <;> simp_all [Ne.symm hi]

/-- A pigment that is there where the thickness falls by one and absent where it rises by one
gives a change. -/
theorem exists_pigmentChange (h : D.IsThinning r g) (h' : D.IsThinning r' g')
    (hκ : D.IsPieceColouring g κ) (a : Fin N)
    (ha : ∀ x, g' x = g x ∨ (g' x = g x + 1 ∧ a ∉ κ x) ∨ (g x = g' x + 1 ∧ a ∈ κ x)) :
    ∃ κ', D.IsPieceColouring g' κ' ∧ D.IsPigmentChange a g g' κ κ' := by
  classical
  let κ' : D.Piece → Finset (Fin N) := fun x =>
    if g' x = g x + 1 then insert a (κ x) else if g x = g' x + 1 then (κ x).erase a else κ x
  have hstep : D.IsPigmentChange a g g' κ κ' := by
    intro x i
    rcases ha x with e | ⟨e, hn⟩ | ⟨e, hn⟩
    · simp [κ', e]
    · simp only [κ', if_pos e, e, Finset.mem_insert]
      by_cases hi : a = i
      · subst hi
        simp [hn]
      · simp [hi, Ne.symm hi]
    · simp only [κ', if_neg (show ¬g' x = g x + 1 by omega), if_pos e, Finset.mem_erase]
      by_cases hi : a = i
      · subst hi
        simp [hn, e]
      · simp [hi, Ne.symm hi]
  refine ⟨κ', ⟨fun x => ?_, fun p i => ?_⟩, hstep⟩
  · rcases ha x with e | ⟨e, hn⟩ | ⟨e, hn⟩
    · simp [κ', e, hκ.card]
    · simp [κ', e, Finset.card_insert_of_notMem hn, hκ.card]
    · simp only [κ', if_neg (show ¬g' x = g x + 1 by omega), if_pos e]
      rw [Finset.card_erase_of_mem hn, hκ.card]
      omega
  · simp only [hstep _ i, add_mul, Finset.sum_add_distrib, hκ.flow p i, zero_add]
    by_cases hi : a = i
    · simp only [if_pos hi, sub_mul, Finset.sum_sub_distrib, h'.flow p, h.flow p, sub_self]
    · simp [hi]

end DrawnDiagram

end GlFoam
