/-
The facets along the singular curves of a closed foam.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovCorners

/-!
# Facets along singular curves

Numbering the regions of space around a closed foam modulo three labels its facets so that three
labels meet at every singular edge, in the order of the left-hand rule.  So the same three facets
meet all along a singular curve, in the same cyclic order.

## Main results

* `KhovanovFoam.IsComplex.facetOf_eq`: the facets along a singular curve are told by their
  labels.
-/

namespace KhovanovFoam

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation

variable {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}

/-- A colouring for which the three colours at a singular edge follow each other in the order
`0`, `2`, `1` of the left-hand rule, and the three sides along a singular edge have such an
order. -/
structure IsLabelling (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ) (l : Fin T → Fin 3) : Prop where
  isColouring : IsColouring vertex l
  turn_eq : ∀ s s' s'', IsBinding vertex s → IsTurn vertex s s' s'' →
    l s'.1 = l s.1 + 2 ∧ l s''.1 = l s.1 + 1
  exists_turn : ∀ s, IsBinding vertex s → ∃ s' s'', IsTurn vertex s s' s''

/-- A colouring is constant on facets. -/
theorem IsColouring.eq_of_facetOf_eq {c : Fin T → Fin 3} (h : IsColouring vertex c) {t t' : Fin T}
    (he : facetOf vertex t = facetOf vertex t') : c t = c t' := by
  have := Quot.eqvGen_exact he
  induction this with
  | rel a b hab =>
    obtain ⟨hne, k, k', hk, hr⟩ := hab
    exact ((h (a, k) (b, k') (fun e => hne (congrArg Prod.fst e)) hk.symm).1 hr).symm
  | refl a => rfl
  | symm a b _ ih => exact (ih (Quot.eqvGen_sound ‹_›)).symm
  | trans a b c _ _ ih1 ih2 =>
    exact (ih1 (Quot.eqvGen_sound ‹_›)).trans (ih2 (Quot.eqvGen_sound ‹_›))

/-- Two sides along one singular edge with the same colour are the same. -/
theorem IsColouring.eq_of_isBinding {c : Fin T → Fin 3} (h : IsColouring vertex c)
    {s s' : Fin T × Fin 3} (he : edge vertex s' = edge vertex s) (hs : IsBinding vertex s)
    (hcol : c s'.1 = c s.1) : s' = s := by
  by_contra hne
  exact (h s s' (Ne.symm hne) he).2 hs hcol

theorem facetOf_opposite {s : Fin T × Fin 3} (hs : IsRegular vertex s) :
    facetOf vertex (opposite vertex s).1 = facetOf vertex s.1 := by
  obtain ⟨h1, h2, -⟩ := opposite_spec hs
  by_cases ht : (opposite vertex s).1 = s.1
  · rw [ht]
  · exact (Quot.sound ⟨fun e => ht e.symm, s.2, (opposite vertex s).2, h2.symm, hs⟩).symm

namespace IsComplex

variable (h : IsComplex vertex) (hc : ∀ s, ¬ IsBoundary vertex s)
include h hc

/-- A facet that has a side along the singular edge ending at a vertex has one along a singular
edge that starts there. -/
theorem exists_starting {s : Fin T × Fin 3} (hs : IsBinding vertex s) :
    ∃ r, IsBinding vertex r ∧ tail vertex r = head vertex s ∧
      facetOf vertex r.1 = facetOf vertex s.1 := by
  classical
  have key := h.card_ending_eq_card_starting hc (Finset.univ.filter fun q =>
    head vertex q = head vertex s ∧ facetOf vertex q.1 = facetOf vertex s.1) (fun q hq => by
      have h1 : head vertex (opposite vertex (q.1, q.2 + 1)) = head vertex q := h.head_opposite hq
      have h2 : facetOf vertex (opposite vertex (q.1, q.2 + 1)).1 = facetOf vertex q.1 :=
        facetOf_opposite hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1, h2])
  have hpos : 0 < ((Finset.univ.filter fun q : Fin T × Fin 3 => head vertex q = head vertex s ∧
      facetOf vertex q.1 = facetOf vertex s.1).filter fun q => IsBinding vertex q).card :=
    Finset.card_pos.2 ⟨s, by simp [hs]⟩
  rw [key] at hpos
  obtain ⟨q, hq⟩ := Finset.card_pos.1 hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
  exact ⟨(q.1, q.2 + 1), hq.2, hq.1.1, hq.1.2⟩

/-- A facet that has a side along the singular edge starting at a vertex has one along a singular
edge that ends there. -/
theorem exists_ending {s : Fin T × Fin 3} (hs : IsBinding vertex s) :
    ∃ r, IsBinding vertex r ∧ head vertex r = tail vertex s ∧
      facetOf vertex r.1 = facetOf vertex s.1 := by
  classical
  have key := h.card_ending_eq_card_starting hc (Finset.univ.filter fun q =>
    head vertex q = tail vertex s ∧ facetOf vertex q.1 = facetOf vertex s.1) (fun q hq => by
      have h1 : head vertex (opposite vertex (q.1, q.2 + 1)) = head vertex q := h.head_opposite hq
      have h2 : facetOf vertex (opposite vertex (q.1, q.2 + 1)).1 = facetOf vertex q.1 :=
        facetOf_opposite hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1, h2])
  have e : ((s.1, s.2 + 2 + 1) : Fin T × Fin 3) = s := by
    rw [add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero]
  have hpos : 0 < ((Finset.univ.filter fun q : Fin T × Fin 3 => head vertex q = tail vertex s ∧
      facetOf vertex q.1 = facetOf vertex s.1).filter fun q =>
        IsBinding vertex (q.1, q.2 + 1)).card :=
    Finset.card_pos.2 ⟨(s.1, s.2 + 2), by
      have e' : head vertex (s.1, s.2 + 2) = tail vertex s := congrArg (tail vertex) e
      simp [e, e', hs]⟩
  rw [← key] at hpos
  obtain ⟨q, hq⟩ := Finset.card_pos.1 hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
  exact ⟨q, hq.2, hq.1.1, hq.1.2⟩

/-- Where two singular edges meet, a facet at the one is a facet at the other. -/
theorem exists_of_singularMeet {s r : {s // IsBinding vertex s}} (hsr : SingularMeet vertex s r)
    {s' : Fin T × Fin 3} (hs' : edge vertex s' = edge vertex s.1) :
    ∃ r', edge vertex r' = edge vertex r.1 ∧ facetOf vertex r'.1 = facetOf vertex s'.1 := by
  have hb : IsBinding vertex s' := (isBinding_congr hs').2 s.2
  have ht := h.singular_parallel s.1 s' hs' s.2
  have hh := h.head_eq_of_isBinding hs' s.2
  obtain ⟨v, hv, hv'⟩ := hsr
  rw [edge, Sym2.mem_iff] at hv hv'
  rcases hv with rfl | rfl <;> rcases hv' with e | e
  · exact ⟨s', by rw [edge, edge, ht, hh, e, h.singular_out _ _ s.2 r.2 e], rfl⟩
  · obtain ⟨q, hq, hq', hf⟩ := h.exists_ending hc hb
    have e' : head vertex q = head vertex r.1 := by rw [hq', ht, e]
    exact ⟨q, by rw [edge, edge, e', h.singular_in _ _ hq r.2 e'], hf⟩
  · obtain ⟨q, hq, hq', hf⟩ := h.exists_starting hc hb
    have e' : tail vertex q = tail vertex r.1 := by rw [hq', hh, e]
    exact ⟨q, by rw [edge, edge, e', h.singular_out _ _ hq r.2 e'], hf⟩
  · exact ⟨s', by rw [edge, edge, ht, hh, e, h.singular_in _ _ s.2 r.2 e], rfl⟩

/-- A facet at one edge of a singular curve is a facet at every edge of it. -/
theorem exists_facetOf_eq {s r : {s // IsBinding vertex s}}
    (hsr : (Quot.mk _ s : SingularCurve vertex) = Quot.mk _ r) {s' : Fin T × Fin 3}
    (hs' : edge vertex s' = edge vertex s.1) :
    ∃ r', edge vertex r' = edge vertex r.1 ∧ facetOf vertex r'.1 = facetOf vertex s'.1 := by
  have key : ∀ s r : {s // IsBinding vertex s}, Relation.EqvGen (SingularMeet vertex) s r →
      (∀ s', edge vertex s' = edge vertex s.1 →
        ∃ r', edge vertex r' = edge vertex r.1 ∧ facetOf vertex r'.1 = facetOf vertex s'.1) ∧
      ∀ s', edge vertex s' = edge vertex r.1 →
        ∃ r', edge vertex r' = edge vertex s.1 ∧ facetOf vertex r'.1 = facetOf vertex s'.1 := by
    intro s r hg
    induction hg with
    | rel a b hab =>
      exact ⟨fun s' => h.exists_of_singularMeet hc hab,
        fun s' => h.exists_of_singularMeet hc (hab.imp fun _ => And.symm)⟩
    | refl a => exact ⟨fun s' hs' => ⟨s', hs', rfl⟩, fun s' hs' => ⟨s', hs', rfl⟩⟩
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 =>
      refine ⟨fun s' hs' => ?_, fun s' hs' => ?_⟩
      · obtain ⟨r, hr, hf⟩ := ih1.1 s' hs'
        obtain ⟨q, hq, hf'⟩ := ih2.1 r hr
        exact ⟨q, hq, hf'.trans hf⟩
      · obtain ⟨r, hr, hf⟩ := ih2.2 s' hs'
        obtain ⟨q, hq, hf'⟩ := ih1.2 r hr
        exact ⟨q, hq, hf'.trans hf⟩
  exact (key s r (Quot.eqvGen_exact hsr)).1 s' hs'

/-- Triangles with the same label at the edges of one singular curve lie in one facet. -/
theorem facetOf_eq {l : Fin T → Fin 3} (hl : IsColouring vertex l) {s r : {s // IsBinding vertex s}}
    (hsr : (Quot.mk _ s : SingularCurve vertex) = Quot.mk _ r) {s' r' : Fin T × Fin 3}
    (hs' : edge vertex s' = edge vertex s.1) (hr' : edge vertex r' = edge vertex r.1)
    (he : l s'.1 = l r'.1) : facetOf vertex s'.1 = facetOf vertex r'.1 := by
  obtain ⟨q, hq, hf⟩ := h.exists_facetOf_eq hc hsr hs'
  rw [← hf, hl.eq_of_isBinding (hq.trans hr'.symm) ((isBinding_congr hr').2 r.2)
    ((hl.eq_of_facetOf_eq hf).trans he)]

end IsComplex

end KhovanovFoam
