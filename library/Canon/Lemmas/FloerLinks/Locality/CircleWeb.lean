/-
Webs of thickness one without vertices, by their circles.
-/
import Canon.Lemmas.FloerLinks.Locality.Joined

/-!
# Webs of circles

A web of thickness one without vertices is some circles.  Its colourings give each circle one
pigment, and each choice of pigments for the circles is a colouring.

## Main definitions

* `FloerLinks.Locality.IsCircleWeb`: the circles of the web are named by a function.
* `FloerLinks.Locality.circleColouring`: the colouring by pigments of the circles.
* `FloerLinks.Locality.circleDots`: a monomial in the dots of the circles.

## Main results

* `FloerLinks.Locality.IsCircleWeb.isColouring_iff`: the colourings.
-/

noncomputable section

open GlFoam GlFoam.FoamBetween FoamCat MvPolynomial
open FloerLinks.RootValue

namespace FloerLinks.Locality

variable {N k : ℕ} {Γ : PlaneWeb} {circle : Fin Γ.numEdges → Fin k}

/-- The web has thickness one and no vertices, and two segments have one name just if one can go
from the first to the second along segments that follow each other; every name occurs. -/
structure IsCircleWeb (Γ : PlaneWeb) {k : ℕ} (circle : Fin Γ.numEdges → Fin k) : Prop where
  /-- All segments have thickness one. -/
  thin : ∀ e, Γ.thickness e = 1
  /-- No point is a vertex. -/
  not_vertex : ∀ p, ¬ Γ.IsVertex p
  /-- Every name occurs. -/
  surjective : Function.Surjective circle
  /-- Following segments have one name. -/
  circle_next : ∀ e e', Γ.head e = Γ.tail e' → circle e = circle e'
  /-- Segments of one name follow each other. -/
  reaches : ∀ e e', circle e = circle e' →
    Relation.ReflTransGen (fun x y => Γ.head x = Γ.tail y) e e'

/-- The labelling that gives each circle a pigment. -/
def circleColouring (circle : Fin Γ.numEdges → Fin k) (c : Fin k → Fin N) :
    Fin Γ.numEdges → Finset (Fin N) :=
  fun e => {c (circle e)}

/-- The product of powers of the dots on one segment of each circle. -/
def circleDots (rep : Fin k → Fin Γ.numEdges) (e : Fin k → ℕ)
    (γ : Fin Γ.numEdges → Finset (Fin N)) : RatFunInt N :=
  algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N) (∏ j, (∑ i ∈ γ (rep j), X i) ^ e j)

namespace IsCircleWeb

variable (h : IsCircleWeb Γ circle)
include h

/-- A point of the web is on two segments. -/
theorem card_segmentsThrough {p : ℝ × ℝ} {e : Fin Γ.numEdges} (he : e ∈ Γ.segmentsThrough p) :
    (Γ.segmentsThrough p).card = 2 := by
  refine (PlaneWeb.card_segmentsThrough he).resolve_right fun h3 => h.not_vertex p ?_
  rw [PlaneWeb.IsVertex, ← h3]
  congr 1

/-- At most one segment ends at a point, and at most one starts there. -/
theorem injective_ends : Function.Injective Γ.head ∧ Function.Injective Γ.tail := by
  have key : ∀ {p : ℝ × ℝ} {e e' : Fin Γ.numEdges}, e ∈ Γ.segmentsThrough p →
      e' ∈ Γ.segmentsThrough p → e ≠ e' →
      (Γ.tail e = p ∧ Γ.head e' = p) ∨ (Γ.head e = p ∧ Γ.tail e' = p) :=
    fun {p e e'} he he' hne => by
    obtain ⟨f, hA, -, hends, -⟩ := PlaneWeb.exists_opposite he (h.card_segmentsThrough he)
    rw [hA] at he'
    obtain rfl : e' = f := by simpa [Ne.symm hne] using he'
    exact hends
  refine ⟨fun e e' he => by_contra fun hne => ?_, fun e e' he => by_contra fun hne => ?_⟩
  · rcases key (PlaneWeb.mem_segmentsThrough.2 (.inr he)) (PlaneWeb.mem_segmentsThrough.2
      (.inr rfl)) hne with ⟨q, -⟩ | ⟨-, q⟩
    exacts [Γ.tail_ne_head e (q.trans he.symm), Γ.tail_ne_head e' q]
  · rcases key (PlaneWeb.mem_segmentsThrough.2 (.inl he)) (PlaneWeb.mem_segmentsThrough.2
      (.inl rfl)) hne with ⟨-, q⟩ | ⟨q, -⟩
    exacts [Γ.tail_ne_head e' q.symm, Γ.tail_ne_head e (he.trans q.symm)]

/-- A colouring carries one pigment from a segment to the next. -/
theorem colour_next {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ)
    {e e' : Fin Γ.numEdges} (he : Γ.head e = Γ.tail e') : γ e = γ e' :=
  colour_eq_of_head_eq_tail (h.not_vertex _) hγ he

/-- **The colourings are the choices of a pigment for each circle.** -/
theorem isColouring_iff {γ : Fin Γ.numEdges → Finset (Fin N)} :
    Γ.IsColouring γ ↔ ∃ c, γ = circleColouring circle c := by
  constructor
  · intro hγ
    have h1 : ∀ e, ∃ a, γ e = {a} := fun e => Finset.card_eq_one.1 ((hγ.1 e).trans (h.thin e))
    choose a ha using h1
    choose rep hrep using h.surjective
    refine ⟨fun j => a (rep j), funext fun e => ?_⟩
    suffices hh : ∀ e', Relation.ReflTransGen (fun x y => Γ.head x = Γ.tail y)
      (rep (circle e)) e' →
        γ (rep (circle e)) = γ e' by
      rw [circleColouring, ← ha]
      exact (hh e (h.reaches _ _ (hrep _))).symm
    intro e' he'
    induction he' with
    | refl => rfl
    | tail _ hxy ih => exact ih.trans (h.colour_next hγ hxy)
  · rintro ⟨c, rfl⟩
    obtain ⟨hh, ht⟩ := h.injective_ends
    refine ⟨fun e => (Finset.card_singleton _).trans (h.thin e).symm,
      fun e e' hne he => absurd (hh he) hne, fun e e' hne he => absurd (ht he) hne,
      fun p i => ⟨?_, ?_⟩⟩
    · rintro ⟨e, rfl, hi⟩
      obtain ⟨f, hf⟩ := exists_tail_eq_head e
      exact ⟨f, hf, by rwa [circleColouring, ← h.circle_next e f hf.symm]⟩
    · rintro ⟨e, rfl, hi⟩
      obtain ⟨f, hf⟩ := exists_head_eq_tail e
      exact ⟨f, hf, by rwa [circleColouring, h.circle_next f e hf]⟩

end IsCircleWeb

end FloerLinks.Locality

end
