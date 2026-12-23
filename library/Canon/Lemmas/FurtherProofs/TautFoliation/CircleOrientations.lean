/-
The signs of the generators of a diagram for two orientations of its circles.
-/
import Canon.Lemmas.FloerAnalysis.BDC.CodeOrientation
import Canon.Lemmas.FloerAnalysis.HAT.CodeDarts

/-!
# Orientations of the circles of a diagram

A generator has one point on each circle of a diagram.  So if some circles turn round, the signs of
all generators change by one common factor.

## Main results

* `FurtherProofs.TautFoliation.exists_prod_crossingSign_eq`.
-/

open FloerAnalysis FloerAnalysis.BDC HeegaardFloer

namespace FurtherProofs.TautFoliation

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {s s' : Fin m × ZMod 4 → ℤˣ}

/-- A function of the ends which goes on over arcs and crossings depends only on the circle. -/
private theorem eq_of_circ_eq (hc : CodeDarts.IsDartCode edge circ) {t : Fin m × ZMod 4 → ℤˣ}
    (h1 : ∀ d, t (edge d) = t d) (h2 : ∀ p j, t (p, j + 2) = t (p, j)) (j : ZMod 4) {p q : Fin m}
    (h : circ (p, CodeDarts.endColour (p, j)) = circ (q, CodeDarts.endColour (p, j))) :
    t (p, j) = t (q, j) := by
  obtain ⟨k, hk⟩ := hc.exists_iterate (p, j) q h.symm
  have h3 (k : ℕ) : t ((fun e => ((edge e).1, (edge e).2 + 2))^[k] (p, j)) = t (p, j) ∧
      CodeDarts.endColour ((fun e => ((edge e).1, (edge e).2 + 2))^[k] (p, j)) =
        CodeDarts.endColour (p, j) := by
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(h2 _ _).trans ((h1 _).trans ih.1), .trans (by
        have : ∀ j : ZMod 4, decide (j + 2 = 1 ∨ j + 2 = 3) = decide (j = 1 ∨ j = 3) := by decide
        exact this _) ((hc.colour_edge _).trans ih.2)⟩
  obtain ⟨h4, h5⟩ := h3 k
  generalize (fun e => ((edge e).1, (edge e).2 + 2))^[k] (p, j) = e at hk h4 h5
  obtain ⟨r, l⟩ := e
  obtain rfl : r = q := hk
  have h6 : ∀ j l : ZMod 4, decide (l = 1 ∨ l = 3) = decide (j = 1 ∨ j = 3) →
      l = j ∨ l = j + 2 := by decide
  obtain rfl | rfl := h6 j l h5
  · exact h4.symm
  · exact h4.symm.trans (h2 _ _)

/-- A product over the points of a generator of factors which depend only on the circle. -/
private theorem prod_eq_prod {x y : Finset (Fin m)} (hx : IsGenerator circ x)
    (hy : IsGenerator circ y) (b : Bool) {f : Fin m → ℤˣ}
    (hf : ∀ p q, circ (p, b) = circ (q, b) → f p = f q) : ∏ p ∈ x, f p = ∏ p ∈ y, f p := by
  rw [← Finset.prod_fiberwise x fun p => circ (p, b),
    ← Finset.prod_fiberwise y fun p => circ (p, b)]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (hx b i)
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 (hy b i)
  rw [hp, hq, Finset.prod_singleton, Finset.prod_singleton]
  exact hf p q ((Finset.mem_filter.1 (hp ▸ Finset.mem_singleton_self p)).2.trans
    (Finset.mem_filter.1 (hq ▸ Finset.mem_singleton_self q)).2.symm)

/-- **Two orientations of the circles** give the same signs of the generators up to one factor. -/
theorem exists_prod_crossingSign_eq (hc : CodeDarts.IsDartCode edge circ)
    (hs : IsEndOrientation edge s) (hs' : IsEndOrientation edge s') :
    ∃ κ : ℤˣ, ∀ x, IsGenerator circ x →
      ∏ p ∈ x, crossingSign s' p = κ * ∏ p ∈ x, crossingSign s p := by
  let t (j : ZMod 4) (p : Fin m) := s' (p, j) * s (p, j)
  have h (j : ZMod 4) (p q : Fin m)
      (h : circ (p, CodeDarts.endColour (p, j)) = circ (q, CodeDarts.endColour (p, j))) :
      t j p = t j q :=
    eq_of_circ_eq hc (t := fun d => s' d * s d)
      (fun d => by rw [hs.neg_edge, hs'.neg_edge, neg_mul_neg])
      (fun p j => by rw [hs.neg_opposite, hs'.neg_opposite, neg_mul_neg]) j h
  have h1 (p) : crossingSign s' p = t 0 p * t 1 p * crossingSign s p := by
    simp only [crossingSign, t]
    rw [mul_mul_mul_comm (s' _), mul_assoc, Int.units_mul_self, mul_one]
  by_cases hg : ∃ y, IsGenerator circ y
  · obtain ⟨y, hy⟩ := hg
    refine ⟨(∏ p ∈ y, t 0 p) * ∏ p ∈ y, t 1 p, fun x hx => ?_⟩
    rw [Finset.prod_congr rfl fun p _ => h1 p, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      prod_eq_prod hx hy false (h 0), prod_eq_prod hx hy true (h 1)]
  · exact ⟨1, fun x hx => (hg ⟨x, hx⟩).elim⟩

end FurtherProofs.TautFoliation
