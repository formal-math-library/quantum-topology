import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Cochains on a simplex with arbitrary vertices

Cochains are functions of all tuples of vertices.  A cochain whose coboundary vanishes on degenerate
simplices agrees there with a coboundary, and a cocycle that vanishes on the image of a map of
vertices is the coboundary of its prism.
-/

namespace FurtherProofs.EmergentFermions

variable {ι A : Type} [AddCommGroup A]

/-- The coboundary of a cochain of degree two. -/
def deltaTwo (k : ι → ι → ι → A) (a b c d : ι) : A := k b c d - k a c d + k a b d - k a b c

/-- The coboundary of a cochain of degree three. -/
def deltaThree (k : ι → ι → ι → ι → A) (a b c d e : ι) : A :=
  k b c d e - k a c d e + k a b d e - k a b c e + k a b c d

/-- The coboundary of a cochain of degree four. -/
def deltaFour (k : ι → ι → ι → ι → ι → A) (a b c d e f : ι) : A :=
  k b c d e f - k a c d e f + k a b d e f - k a b c e f + k a b c d f - k a b c d e

/-- A cochain of degree two whose coboundary agrees with a given cochain of degree three on
degenerate simplices. -/
def fillThree (c : ι → ι → ι → ι → A) (p q r : ι) : A := c q q q r - c p q q q

theorem deltaTwo_fillThree {c : ι → ι → ι → ι → A}
    (h : ∀ p q r s, deltaThree c p p q r s = 0 ∧ deltaThree c p q q r s = 0 ∧
      deltaThree c p q r r s = 0 ∧ deltaThree c p q r s s = 0) (p q r : ι) :
    deltaTwo (fillThree c) p p q r = c p p q r ∧ deltaTwo (fillThree c) p q q r = c p q q r ∧
      deltaTwo (fillThree c) p q r r = c p q r r := by
  have h1 := (h p p q r).1
  have h2 := (h p q q r).2.1
  have h3 := (h p q r r).2.2.1
  have h4 := (h q q q q).1
  simp only [deltaTwo, fillThree, deltaThree] at *
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (norm := module) -h1
  · linear_combination (norm := module) h2 - (2 : ℤ) • h4
  · linear_combination (norm := module) -h3

/-- A cochain of degree three whose coboundary agrees with a given cochain of degree four on
degenerate simplices. -/
def fillFour (f : ι → ι → ι → ι → ι → A) (p q r s : ι) : A :=
  f p p p p p - f q q q q q + f q q q r s - f p q q q s + f p q r r r - f q q q r r + f p q q q r

theorem deltaThree_fillFour {f : ι → ι → ι → ι → ι → A}
    (h : ∀ p q r s t, deltaFour f p p q r s t = 0 ∧ deltaFour f p q q r s t = 0 ∧
      deltaFour f p q r r s t = 0 ∧ deltaFour f p q r s s t = 0 ∧ deltaFour f p q r s t t = 0)
    (p q r s : ι) :
    deltaThree (fillFour f) p p q r s = f p p q r s ∧
      deltaThree (fillFour f) p q q r s = f p q q r s ∧
      deltaThree (fillFour f) p q r r s = f p q r r s ∧
      deltaThree (fillFour f) p q r s s = f p q r s s := by
  have h1 := (h p p q r s).1
  have h2 := (h p p r r r).1
  have h3 := (h p q q q r).2.1
  have h4 := (h p q q q s).2.1
  have h5 := (h p q q r r).2.1
  have h6 := (h p q q r s).2.1
  have h7 := (h p q r r r).2.1
  have h8 := (h p q r r r).2.2.1
  have h9 := (h p q r r s).2.2.1
  have h10 := (h p q r s s).2.2.2.1
  simp only [deltaThree, fillFour, deltaFour] at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (norm := module) -h1 + h2
  · linear_combination (norm := module) (2 : ℤ) • h3 - (2 : ℤ) • h4 - h5 + h6 + h7
  · linear_combination (norm := module) (2 : ℤ) • h8 - h9
  · linear_combination (norm := module) h10

/-! ### Prisms -/

variable (P : ι → ι)

/-- The prism of a cochain of degree two over a map of vertices. -/
def prismTwo (c : ι → ι → ι → A) (a b : ι) : A := c (P a) a b - c (P a) (P b) b

/-- The prism of a cochain of degree three over a map of vertices. -/
def prismThree (c : ι → ι → ι → ι → A) (a b d : ι) : A :=
  c (P a) a b d - c (P a) (P b) b d + c (P a) (P b) (P d) d

/-- The prism of a cochain of degree four over a map of vertices. -/
def prismFour (c : ι → ι → ι → ι → ι → A) (a b d e : ι) : A :=
  c (P a) a b d e - c (P a) (P b) b d e + c (P a) (P b) (P d) d e - c (P a) (P b) (P d) (P e) e

theorem delta_prismTwo {c : ι → ι → ι → A} (h : ∀ p q r s, deltaTwo c p q r s = 0)
    (h' : ∀ p q r, c (P p) (P q) (P r) = 0) (p q r : ι) :
    prismTwo P c q r - prismTwo P c p r + prismTwo P c p q = c p q r := by
  have h1 := h (P p) p q r
  have h2 := h (P p) (P q) q r
  have h3 := h (P p) (P q) (P r) r
  have h4 := h' p q r
  simp only [deltaTwo, prismTwo] at *
  linear_combination (norm := module) -h1 + h2 - h3 - h4

theorem deltaTwo_prismThree {c : ι → ι → ι → ι → A} (h : ∀ p q r s t, deltaThree c p q r s t = 0)
    (h' : ∀ p q r s, c (P p) (P q) (P r) (P s) = 0) (p q r s : ι) :
    deltaTwo (prismThree P c) p q r s = c p q r s := by
  have h1 := h (P p) p q r s
  have h2 := h (P p) (P q) q r s
  have h3 := h (P p) (P q) (P r) r s
  have h4 := h (P p) (P q) (P r) (P s) s
  have h5 := h' p q r s
  simp only [deltaTwo, deltaThree, prismThree] at *
  linear_combination (norm := module) -h1 + h2 - h3 + h4 - h5

theorem deltaThree_prismFour {c : ι → ι → ι → ι → ι → A}
    (h : ∀ p q r s t u, deltaFour c p q r s t u = 0)
    (h' : ∀ p q r s t, c (P p) (P q) (P r) (P s) (P t) = 0) (p q r s t : ι) :
    deltaThree (prismFour P c) p q r s t = c p q r s t := by
  have h1 := h (P p) p q r s t
  have h2 := h (P p) (P q) q r s t
  have h3 := h (P p) (P q) (P r) r s t
  have h4 := h (P p) (P q) (P r) (P s) s t
  have h5 := h (P p) (P q) (P r) (P s) (P t) t
  have h6 := h' p q r s t
  simp only [deltaThree, deltaFour, prismFour] at *
  linear_combination (norm := module) -h1 + h2 - h3 + h4 - h5 - h6

end FurtherProofs.EmergentFermions
