import Canon.KLR.StendhalDiagram
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Stendhal diagrams drawn in the strip

A Stendhal diagram as a picture: finitely many curves in the strip `ℝ × [0, 1]`, each running from
the bottom to the top without turning back, so that a curve is given by its horizontal coordinate
at each height. The pictures are taken up to isotopy of the strip.

## Main definitions

* `KLR.StendhalPicture lam ν`: the pictures with red weights `lam` and black labels `ν`.
* `KLR.StendhalPicture.Isotopic`: isotopy of pictures.
* `KLR.StendhalPicture.triple P y`: the Stendhal triple read along the line at height `y`.
* `KLR.StendhalPicture.IsViolated`: at some height the leftmost strand is black.
-/

universe u

open scoped Topology

namespace KLR

open KLRAlgebra (Seq)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The curves `f` and `g`, given by their horizontal coordinates at each height, cross at the
height `y` strictly between the bottom and the top: they change sides there. -/
def StendhalPicture.Crosses (f g : C(unitInterval, ℝ)) (y : unitInterval) : Prop :=
  0 < y ∧ y < 1 ∧
    ((∀ᶠ z in 𝓝[<] y, f z < g z) ∧ (∀ᶠ z in 𝓝[>] y, g z < f z) ∨
      (∀ᶠ z in 𝓝[<] y, g z < f z) ∧ (∀ᶠ z in 𝓝[>] y, f z < g z))

/-- A **Stendhal diagram drawn in the strip** `ℝ × [0, 1]`, with red strands labelled from the left
by the weights `lam = (λ₁, …, λ_ℓ)` and with black strands labelled by the elements of `ν`. The
strands are curves from the bottom to the top that never turn back; the strand `s` meets the line
at height `y` in the point with the horizontal coordinate `curve s y`. The red strands
`Sum.inl m` never meet each other and are numbered from the left; the black strands `Sum.inr a`
are numbered from the left along the bottom, and carry dots. Where two strands meet, they cross,
no third strand passes through the point and there is no dot. -/
structure StendhalPicture (lam : Fin l → I → ℕ) (ν : Multiset I) where
  /-- The labels of the black strands. -/
  label : Seq ν
  /-- The horizontal coordinate of a strand at each height. -/
  curve : Fin l ⊕ Fin (Multiset.card ν) → C(unitInterval, ℝ)
  /-- The heights of the dots on a black strand. -/
  dots : Fin (Multiset.card ν) → Finset unitInterval
  /-- Red strands do not meet, and they are numbered from the left. -/
  red_lt : ∀ {m m' : Fin l}, m < m' → ∀ y, curve (Sum.inl m) y < curve (Sum.inl m') y
  /-- Black strands are numbered from the left along the bottom. -/
  black_lt : ∀ {a b : Fin (Multiset.card ν)}, a < b → curve (Sum.inr a) 0 < curve (Sum.inr b) 0
  /-- Strands that meet cross. -/
  crosses : ∀ {s t}, s ≠ t → ∀ {y}, curve s y = curve t y →
    StendhalPicture.Crosses (curve s) (curve t) y
  /-- At most two strands pass through a point. -/
  eq_or_eq : ∀ {s t r y}, s ≠ t → curve s y = curve t y → curve r y = curve s y → r = s ∨ r = t
  /-- A dot lies between the bottom and the top, on no other strand. -/
  dot_free : ∀ {a y}, y ∈ dots a → 0 < y ∧ y < 1 ∧
    ∀ s, s ≠ Sum.inr a → curve s y ≠ curve (Sum.inr a) y

namespace StendhalPicture

/-- The strip `ℝ × [0, 1]`, with the height as the second coordinate. -/
abbrev Strip : Type := ℝ × unitInterval

/-- The points of a strand. -/
def points (P : StendhalPicture lam ν) (s : Fin l ⊕ Fin (Multiset.card ν)) : Set Strip :=
  {p | p.1 = P.curve s p.2}

/-- The dots on a black strand. -/
def dotPoints (P : StendhalPicture lam ν) (a : Fin (Multiset.card ν)) : Set Strip :=
  {p | p.2 ∈ P.dots a ∧ p.1 = P.curve (Sum.inr a) p.2}

/-- The homeomorphism `φ` of the strip takes the picture `P` to the picture `P'`: strands to
strands and dots to dots. -/
structure IsImage (φ : Strip ≃ₜ Strip) (P P' : StendhalPicture lam ν) : Prop where
  /-- The labels are the same. -/
  label_eq : P'.label = P.label
  /-- Strands go to strands. -/
  image_points : ∀ s, φ '' P.points s = P'.points s
  /-- Dots go to dots. -/
  image_dotPoints : ∀ a, φ '' P.dotPoints a = P'.dotPoints a

/-- Two pictures are **isotopic** when an isotopy of the strip, a continuous family of
homeomorphisms that starts with the identity, takes one to the other and shows a Stendhal diagram
at every moment. -/
def Isotopic (P P' : StendhalPicture lam ν) : Prop :=
  ∃ φ : unitInterval → Strip ≃ₜ Strip,
    Continuous (fun p : unitInterval × Strip => φ p.1 p.2) ∧ φ 0 = Homeomorph.refl Strip ∧
      (∀ t, ∃ E : StendhalPicture lam ν, IsImage (φ t) P E) ∧ IsImage (φ 1) P P'

/-- The Stendhal triple read along the horizontal line at height `y`: the labels of the black
strands from the left, and for each red strand the number of black strands on its left. -/
noncomputable def triple (P : StendhalPicture lam ν) (y : unitInterval) : StendhalTriple lam ν where
  seq := ⟨P.label ∘ Tuple.sort fun a => P.curve (Sum.inr a) y, by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
    exact P.label.2⟩
  kappa :=
    { toFun := fun m => ⟨(Finset.univ.filter fun a =>
          P.curve (Sum.inr a) y < P.curve (Sum.inl m) y).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))⟩
      monotone' := fun m m' h => by
        rcases h.eq_or_lt with rfl | h
        · exact le_rfl
        · exact Fin.mk_le_mk.2 (Finset.card_le_card (Finset.monotone_filter_right _
            fun a _ ha => ha.trans (P.red_lt h y))) }

/-- A picture is **violated** when at some height its leftmost strand is black. -/
def IsViolated (P : StendhalPicture lam ν) : Prop :=
  ∃ (a : Fin (Multiset.card ν)) (y : unitInterval),
    ∀ s, s ≠ Sum.inr a → P.curve (Sum.inr a) y < P.curve s y

end StendhalPicture

end KLR
