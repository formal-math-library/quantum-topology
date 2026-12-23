/-
Colourings of resolutions as colours on the pieces of a diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsWeb
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneStep

/-!
# Pigments on the pieces

A colouring of a resolution gives pigments to all possible pieces of the diagram, none to those
that are absent.  A step at a crossing that moves the pigment `a` changes the indicator of each
pigment by that of `a` times the change of thickness.  As two crossings have no piece in common,
two such steps can be taken in either order.

* `GlFoam.PlaneWeb.isColouring_iff_sum`: colourings as conserved indicators.
* `GlFoam.DrawnDiagram.IsColourStep`: the change of the pigments in a step.
* `GlFoam.DrawnDiagram.isColourStep_exchange`: steps at two crossings in the other order.
-/

namespace GlFoam

namespace PlaneWeb

variable {Γ : PlaneWeb} {N : ℕ} {γ : Fin Γ.numEdges → Finset (Fin N)}

open Classical in
/-- Pigments as many as the thicknesses form a colouring if and only if each is conserved. -/
theorem isColouring_iff_sum : Γ.IsColouring γ ↔ (∀ e, (γ e).card = Γ.thickness e) ∧
    ∀ p i, ∑ e, (if i ∈ γ e then (1 : ℤ) else 0) *
      ((if Γ.head e = p then 1 else 0) - if Γ.tail e = p then 1 else 0) = 0 := by
  have key : ∀ p i, ∑ e, (if i ∈ γ e then (1 : ℤ) else 0) *
      ((if Γ.head e = p then 1 else 0) - if Γ.tail e = p then 1 else 0) =
      ((Finset.univ.filter fun e => Γ.head e = p ∧ i ∈ γ e).card : ℤ) -
        (Finset.univ.filter fun e => Γ.tail e = p ∧ i ∈ γ e).card := by
    intro p i
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.card_filter]
    push_cast
    congr 1 <;> exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp_all
  constructor
  · rintro ⟨hcard, hin, hout, hiff⟩
    refine ⟨hcard, fun p i => ?_⟩
    have h1 : (Finset.univ.filter fun e => Γ.head e = p ∧ i ∈ γ e).card ≤ 1 :=
      Finset.card_le_one.2 fun e he e' he' => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he he'
        by_contra hne
        exact Finset.disjoint_left.1 (hin e e' hne (he.1.trans he'.1.symm)) he.2 he'.2
    have h2 : (Finset.univ.filter fun e => Γ.tail e = p ∧ i ∈ γ e).card ≤ 1 :=
      Finset.card_le_one.2 fun e he e' he' => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he he'
        by_contra hne
        exact Finset.disjoint_left.1 (hout e e' hne (he.1.trans he'.1.symm)) he.2 he'.2
    have h3 : 0 < (Finset.univ.filter fun e => Γ.head e = p ∧ i ∈ γ e).card ↔
        0 < (Finset.univ.filter fun e => Γ.tail e = p ∧ i ∈ γ e).card := by
      simp only [Finset.card_pos, Finset.filter_nonempty_iff, Finset.mem_univ, true_and]
      exact hiff p i
    rw [key]
    omega
  · rintro ⟨hcard, hsum⟩
    have heq : ∀ p i, (Finset.univ.filter fun e => Γ.head e = p ∧ i ∈ γ e).card =
        (Finset.univ.filter fun e => Γ.tail e = p ∧ i ∈ γ e).card := fun p i => by
      have := hsum p i
      rw [key] at this
      omega
    have hdeg : ∀ p i, (Finset.univ.filter fun e => Γ.head e = p ∧ i ∈ γ e).card ≤ 1 := by
      intro p i
      have hle : (Finset.univ.filter fun e => Γ.head e = p ∧ i ∈ γ e).card +
          (Finset.univ.filter fun e => Γ.tail e = p ∧ i ∈ γ e).card ≤
          (Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p).card := by
        rw [← Finset.card_union_of_disjoint]
        · exact Finset.card_le_card fun e => by simp; tauto
        · rw [Finset.disjoint_filter]
          exact fun e _ h h' => Γ.tail_ne_head e (h'.1.trans h.1.symm)
      by_cases hp : p ∈ Set.range Γ.tail ∪ Set.range Γ.head
      · have h3 := Γ.degree p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h3
        have := heq p i
        omega
      · simp only [Set.mem_union, Set.mem_range, not_or, not_exists] at hp
        simp [hp.2]
    refine ⟨hcard, fun e e' hne he => ?_, fun e e' hne he => ?_, fun p i => ?_⟩
    · refine Finset.disjoint_left.2 fun i hi hi' => hne ?_
      exact Finset.card_le_one.1 (hdeg (Γ.head e) i) _ (by simp [hi]) _ (by simp [hi', he.symm])
    · refine Finset.disjoint_left.2 fun i hi hi' => hne ?_
      exact Finset.card_le_one.1 (heq (Γ.tail e) i ▸ hdeg (Γ.tail e) i) _
        (by simp [hi]) _ (by simp [hi', he.symm])
    · simpa [Finset.filter_nonempty_iff, Finset.card_pos] using
        (by rw [heq p i] : (0 < (Finset.univ.filter fun e => Γ.head e = p ∧ i ∈ γ e).card) ↔
          0 < (Finset.univ.filter fun e => Γ.tail e = p ∧ i ∈ γ e).card)

end PlaneWeb

namespace DrawnDiagram

variable (D : DrawnDiagram) {N : ℕ} {r r₁ r₂ r' : D.State}

open Classical in
/-- The pigments of a piece in a coloured resolution, none if it is absent. -/
noncomputable def pieceColour (r : D.State) (γ : Fin (D.resolution r).numEdges → Finset (Fin N))
    (x : D.Piece) : Finset (Fin N) :=
  if h : ∃ e, D.pieceAt r e = x then γ h.choose else ∅

/-- The pigments of the piece of a segment. -/
theorem pieceColour_pieceAt (γ : Fin (D.resolution r).numEdges → Finset (Fin N))
    (e : Fin (D.resolution r).numEdges) : D.pieceColour r γ (D.pieceAt r e) = γ e := by
  have h : ∃ e', D.pieceAt r e' = D.pieceAt r e := ⟨e, rfl⟩
  rw [pieceColour, dif_pos h]
  exact congrArg γ (D.pieceAt_injective r h.choose_spec)

/-- A piece present in a resolution is the piece of a segment. -/
theorem exists_pieceAt {x : D.Piece} (hx : D.pieceThickness r x ≠ 0) :
    ∃ e, D.pieceAt r e = x := by
  have hm : D.pieceNumber x ∈ D.present r := by simpa [present] using hx
  obtain ⟨e, he⟩ : D.pieceNumber x ∈ Set.range ((D.present r).orderEmbOfFin rfl) := by
    rwa [Finset.range_orderEmbOfFin]
  exact ⟨e, by rw [pieceAt, he, Equiv.symm_apply_apply]⟩

/-- An absent piece has no pigment. -/
theorem pieceColour_of_absent (γ : Fin (D.resolution r).numEdges → Finset (Fin N)) {x : D.Piece}
    (hx : D.pieceThickness r x = 0) : D.pieceColour r γ x = ∅ :=
  dif_neg fun ⟨e, he⟩ => D.pieceThickness_pieceAt r e (he.symm ▸ hx)

/-- Pigments on pieces, as many as the thicknesses, come from the segments. -/
theorem pieceColour_comp {g : D.Piece → Finset (Fin N)}
    (hg : ∀ x, (g x).card = D.pieceThickness r x) :
    D.pieceColour r (fun e => g (D.pieceAt r e)) = g := by
  funext x
  by_cases hx : D.pieceThickness r x = 0
  · rw [D.pieceColour_of_absent _ hx, eq_comm, ← Finset.card_eq_zero, hg, hx]
  · obtain ⟨e, rfl⟩ := D.exists_pieceAt hx
    exact D.pieceColour_pieceAt _ e

/-- The segments of a colouring read back from its pieces. -/
theorem pieceColour_injective : Function.Injective (D.pieceColour (N := N) r) := fun γ γ' h =>
  funext fun e => by rw [← D.pieceColour_pieceAt γ e, h, D.pieceColour_pieceAt]

/-- A sum over segments of a function that vanishes off the pieces present. -/
theorem sum_segments {M : Type*} [AddCommMonoid M] (F : D.Piece → M)
    (hF : ∀ x, D.pieceThickness r x = 0 → F x = 0) :
    ∑ e : Fin (D.resolution r).numEdges, F (D.pieceAt r e) = ∑ x, F x :=
  Fintype.sum_of_injective (D.pieceAt r) (D.pieceAt_injective r) _ _
    (fun x hx => hF x (by_contra fun h => hx (D.exists_pieceAt h))) fun _ => rfl

open Classical in
/-- Pigments on the pieces are a colouring of the resolution if they are conserved. -/
theorem isColouring_pieces_iff {g : D.Piece → Finset (Fin N)}
    (hg : ∀ x, (g x).card = D.pieceThickness r x) :
    (D.resolution r).IsColouring (fun e => g (D.pieceAt r e)) ↔
      ∀ p i, ∑ x, (if i ∈ g x then (1 : ℤ) else 0) *
        ((if D.pieceHead x = p then 1 else 0) - if D.pieceTail x = p then 1 else 0) = 0 := by
  rw [PlaneWeb.isColouring_iff_sum]
  refine (and_iff_right fun e => hg _).trans (forall_congr' fun p => forall_congr' fun i => ?_)
  rw [← D.sum_segments (r := r) (fun x => (if i ∈ g x then (1 : ℤ) else 0) *
    ((if D.pieceHead x = p then 1 else 0) - if D.pieceTail x = p then 1 else 0)) fun x hx => by
      rw [Finset.card_eq_zero.1 ((hg x).trans hx)]
      simp]
  exact Iff.rfl

/-- The pigments of the pieces of a colouring are as many as the thicknesses. -/
theorem card_pieceColour {γ : Fin (D.resolution r).numEdges → Finset (Fin N)}
    (hγ : ∀ e, (γ e).card = (D.resolution r).thickness e) (x : D.Piece) :
    (D.pieceColour r γ x).card = D.pieceThickness r x := by
  by_cases hx : D.pieceThickness r x = 0
  · rw [D.pieceColour_of_absent _ hx, hx, Finset.card_empty]
  · obtain ⟨e, rfl⟩ := D.exists_pieceAt hx
    exact (congrArg Finset.card (D.pieceColour_pieceAt γ e)).trans (hγ e)

open Classical in
/-- The pigments `g'` of a resolution `r'` are those of `r` changed by the step of the pigment
`a`: it takes on the changes of thickness. -/
def IsColourStep (a : Fin N) (r r' : D.State) (g g' : D.Piece → Finset (Fin N)) : Prop :=
  ∀ x i, (if i ∈ g' x then (1 : ℤ) else 0) = (if i ∈ g x then 1 else 0) +
    if a = i then (D.pieceThickness r' x : ℤ) - D.pieceThickness r x else 0

open Classical in
/-- A step keeps the numbers of pigments right. -/
theorem IsColourStep.card {D : DrawnDiagram} {r r' : D.State} {a : Fin N}
    {g g' : D.Piece → Finset (Fin N)}
    (h : D.IsColourStep a r r' g g') (hg : ∀ x, (g x).card = D.pieceThickness r x) (x : D.Piece) :
    (g' x).card = D.pieceThickness r' x := by
  have := Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => h x i
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_ite_eq, Finset.mem_univ, if_true, hg] at this
  omega

/-- Where no thickness changes, no pigment changes. -/
theorem IsColourStep.eq_of_thickness_eq {D : DrawnDiagram} {r r' : D.State} {a : Fin N}
    {g g' : D.Piece → Finset (Fin N)}
    (h : D.IsColourStep a r r' g g') {x : D.Piece}
    (hx : D.pieceThickness r' x = D.pieceThickness r x) : g' x = g x := by
  ext i
  have := h x i
  rw [hx, sub_self] at this
  split_ifs at this <;> simp_all

/-- The thickness of a segment of the diagram does not depend on the resolution. -/
theorem pieceThickness_inl (r : D.State) (e : Fin D.numEdges) :
    D.pieceThickness r (.inl e) = open Classical in if D.IsPlain e then D.colour e else 0 :=
  rfl

/-- The thickness of a piece depends only on the choice at its crossing. -/
theorem pieceThickness_congr {x : D.Piece} (h : ∀ c k, x = .inr (c, k) → r c = r' c) :
    D.pieceThickness r x = D.pieceThickness r' x := by
  rcases x with e | ⟨c, k⟩
  · exact (D.pieceThickness_inl r e).trans (D.pieceThickness_inl r' e).symm
  · simp [pieceThickness, rung, h c k rfl]

/-- A change at one crossing changes the thickness only of its pieces. -/
theorem exists_inr_of_thickness_ne {c : Fin D.numCrossings} (hne : ∀ e, e ≠ c → r' e = r e)
    {x : D.Piece} (hx : D.pieceThickness r' x ≠ D.pieceThickness r x) : ∃ k, x = .inr (c, k) := by
  by_contra h
  exact hx (D.pieceThickness_congr fun e k hk => hne e fun he => h ⟨k, he ▸ hk⟩)

open Classical in
/-- The pigments in the middle of two steps taken in the other order: those after both steps
where the second acts, those before both elsewhere. -/
noncomputable def exchangedColour (d : Fin D.numCrossings) (g g'' : D.Piece → Finset (Fin N))
    (x : D.Piece) : Finset (Fin N) :=
  if ∃ k, x = .inr (d, k) then g'' x else g x

variable {c d : Fin D.numCrossings} {a b : Fin N} {g g₁ g'' : D.Piece → Finset (Fin N)}

/-- Two steps at different crossings give the same pigments in the other order. -/
theorem isColourStep_exchange (hcd : c ≠ d) (h₁ : ∀ e, e ≠ c → r₁ e = r e)
    (h₁' : ∀ e, e ≠ d → r' e = r₁ e) (h₂ : ∀ e, e ≠ d → r₂ e = r e) (h₂d : r₂ d = r' d)
    (s₁ : D.IsColourStep a r r₁ g g₁) (s₂ : D.IsColourStep b r₁ r' g₁ g'') :
    D.IsColourStep b r r₂ g (D.exchangedColour d g g'') ∧
      D.IsColourStep a r₂ r' (D.exchangedColour d g g'') g'' := by
  have key : ∀ x, ((∃ k, x = .inr (d, k)) → D.pieceThickness r₁ x = D.pieceThickness r x ∧
      D.pieceThickness r₂ x = D.pieceThickness r' x) ∧
      ((¬∃ k, x = .inr (d, k)) → D.pieceThickness r' x = D.pieceThickness r₁ x ∧
        D.pieceThickness r₂ x = D.pieceThickness r x) := by
    refine fun x => ⟨?_, fun hx => ⟨?_, ?_⟩⟩
    · rintro ⟨k, rfl⟩
      exact ⟨D.pieceThickness_congr fun e l he => by
          simp only [Sum.inr.injEq, Prod.mk.injEq] at he
          exact he.1 ▸ h₁ d hcd.symm,
        D.pieceThickness_congr fun e l he => by
          simp only [Sum.inr.injEq, Prod.mk.injEq] at he
          exact he.1 ▸ h₂d⟩
    · by_contra h
      exact hx (D.exists_inr_of_thickness_ne h₁' h)
    · by_contra h
      exact hx (D.exists_inr_of_thickness_ne h₂ h)
  constructor <;> intro x i <;> by_cases hx : ∃ k, x = Sum.inr (d, k)
  all_goals simp only [exchangedColour, if_pos, if_neg, hx, not_false_eq_true]
  · obtain ⟨e1, e2⟩ := (key x).1 hx
    rw [e2, ← e1, ← s₁.eq_of_thickness_eq e1]
    exact s₂ x i
  · obtain ⟨-, e2⟩ := (key x).2 hx
    simp [e2]
  · obtain ⟨-, e2⟩ := (key x).1 hx
    simp [e2]
  · obtain ⟨e1, e2⟩ := (key x).2 hx
    rw [e2, e1, s₂.eq_of_thickness_eq e1]
    exact s₁ x i

open Classical in
/-- The pigments in the other order are linear in those of the three given resolutions. -/
theorem sum_exchangedColour (hcd : c ≠ d) (h₁ : ∀ e, e ≠ c → r₁ e = r e)
    (h₁' : ∀ e, e ≠ d → r' e = r₁ e) (s₁ : D.IsColourStep a r r₁ g g₁)
    (s₂ : D.IsColourStep b r₁ r' g₁ g'') (w : D.Piece → ℤ) (i : Fin N) :
    (∑ x, (if i ∈ D.exchangedColour d g g'' x then (1 : ℤ) else 0) * w x) =
      (∑ x, (if i ∈ g x then (1 : ℤ) else 0) * w x) +
        (∑ x, (if i ∈ g'' x then (1 : ℤ) else 0) * w x) -
          ∑ x, (if i ∈ g₁ x then (1 : ℤ) else 0) * w x := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : ∃ k, x = Sum.inr (d, k)
  · have e : g₁ x = g x := s₁.eq_of_thickness_eq (D.pieceThickness_congr fun e l he => by
      obtain ⟨k, rfl⟩ := hx
      simp only [Sum.inr.injEq, Prod.mk.injEq] at he
      exact he.1 ▸ h₁ d hcd.symm)
    simp [exchangedColour, hx, e]
  · have e : g'' x = g₁ x := s₂.eq_of_thickness_eq (by_contra fun h =>
      hx (D.exists_inr_of_thickness_ne h₁' h))
    simp [exchangedColour, hx, e]

end DrawnDiagram

end GlFoam
