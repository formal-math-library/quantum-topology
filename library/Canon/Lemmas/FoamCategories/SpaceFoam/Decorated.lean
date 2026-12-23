/-
Scanned foams and their pictures with names.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Corners
import Canon.Lemmas.FoamCategories.SpaceFoam.Motion
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Places

/-!
# Scanned foams and their pictures with names

A foam that is read as a picture is scanned upwards.  The crossings and dots get the names of their
places in a second foam, of which the first one is seen through a motion of the plane.

## Main definitions

* `FoamCat.SpaceFoam.IsScan`: a foam that is read as a picture, with its nodes.
* `FoamCat.SpaceFoam.corners`: the crossings and dots of a foam.
* `FoamCat.SpaceFoam.decorate`: the picture of a foam with names.
* `FoamCat.SpaceFoam.IsColourField`: colourings of the plane about a foam.
* `FoamCat.SpaceFoam.LevelCarries`: colourings of one picture that are carried to another one.
-/

open Set Filter Topology FurtherNotions.PlanarIsotopy

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι : Type} (κ : ι → ℕ × ℕ × ℕ) (F : SpaceFoam ι)

/-- The foam `F` is read as the picture `D` that starts from the word `x`, and its nodes are `z 0`,
`z 1`, … -/
structure IsScan (x : List ℕ) (D : List Layer) (z : ℕ → ℂ) (a b : ℕ → ℕ) : Prop where
  isScanned : IsScanned F.trace z D.length a b
  dom : ∀ k (hk : k < D.length), a k = D[k].2.1.dom.length
  cod : ∀ k (hk : k < D.length), b k = D[k].2.1.cod.length
  isNodeAt : ∀ k (hk : k < D.length), F.IsNodeAt κ (z k) D[k].2.1
  leftCount_eq : ∀ k (hk : k < D.length), leftCount F.trace (z k) = D[k].1.length
  abs_im_lt : ∀ k < D.length, |(z k).im| < 1
  isSlice : ∀ t ∈ Icc (-1 : ℝ) 1, (∀ k < D.length, (z k).im ≠ t) →
    F.IsSlice univ t (level x D (storey z D.length t))
  isSlice_left : ∀ k (hk : k < D.length), F.IsSlice (Iio (z k).re) (z k).im D[k].1
  isSlice_right : ∀ k (hk : k < D.length), F.IsSlice (Ioi (z k).re) (z k).im D[k].2.2

/-- The crossings and dots of a foam. -/
def corners : Set ℂ :=
  {q | (∃ i, F.dot i = q) ∨ ∃ i j, i ≠ j ∧ F.gap i q = 0 ∧ F.gap j q = 0}

/-- The crossings and dots are discs. -/
def Node.IsDisc : Node → Prop
  | .cross _ _ => True
  | .dot _ _ _ => True
  | _ => False

/-- The number of the marked point at the lower left of a node. -/
def turns (q : ℂ) : Node → ℕ
  | .cross i j => F.quarter q i j
  | _ => 0

/-- The picture `D` of the foam `F` with the nodes `z`, which get the names `ν`. -/
def decorate (ν : ℂ → ℂ) (z : ℕ → ℂ) (D : List Layer) : List (Layer × ℂ × ℕ) :=
  D.mapIdx fun k l => (l, ν (z k), F.turns (z k) l.2.1)

/-- The function `h` is locally constant on the seams and dots and on their complement, away from
the crossings and dots.  Around the crossing and the dot with the name `i` it has the colours `d i`
and `e i`. -/
structure IsColourField {K : Type*} (ν : ℂ → ℂ) (d e : ℂ → ℕ → K) (h : ℂ → K) : Prop where
  isField : IsField F.trace F.corners h
  isAround : ∀ i j q, i < j → F.gap i q = 0 → F.gap j q = 0 →
    IsAround (F.gap i) (F.gap j) q h (d (ν q)) (e (ν q))
  dot : ∀ i, ∀ᶠ q in 𝓝[≠] F.dot i, h q = d (ν (F.dot i)) 0

variable {κ F}

theorem map_fst_decorate (ν : ℂ → ℂ) (z : ℕ → ℂ) (D : List Layer) :
    (F.decorate ν z D).map Prod.fst = D := by
  refine List.ext_getElem (by simp [decorate]) fun k hk hk' => ?_
  simp [decorate]

theorem length_decorate (ν : ℂ → ℂ) (z : ℕ → ℂ) (D : List Layer) :
    (F.decorate ν z D).length = D.length := by
  simp [decorate]

/-- A foam that is read as a picture can be scanned. -/
theorem IsLeftDirected.exists_isScan {N : ℕ} {x y : List ℕ} {D : List Layer}
    (hF : F.IsLeftDirected κ N) (h : F.Reads κ (-1) x D 1 y) : ∃ z a b, F.IsScan κ x D z a b := by
  obtain ⟨z, a, b, h₁, h₂, h₃⟩ := hF.exists_isScanned h
  exact ⟨z, a, b, h₁, fun k hk => (h₂ k hk).1, fun k hk => (h₂ k hk).2.1,
    fun k hk => (h₂ k hk).2.2.1, fun k hk => (h₂ k hk).2.2.2.1, fun k hk => (h₂ k hk).2.2.2.2.1, h₃,
    fun k hk => (h₂ k hk).2.2.2.2.2.1, fun k hk => (h₂ k hk).2.2.2.2.2.2⟩

/-- Every colouring of the levels of the picture `E` gives one of the levels of `E'`, with the same
colours at the discs, at the bottom and at the top, such that the strands related by `Q` and their
sides have the same colours; and every strand of `E'` is related to one of `E`. Both pictures start
from the word `x`. -/
structure LevelCarries {ι : Type} (x : List ℕ) (E E' : List (Layer × ι × ℕ))
    (Q : ℕ × ℕ → ℕ × ℕ → Prop) : Prop where
  exists_place : ∀ k' ≤ E'.length, ∀ t' < (level x (E'.map Prod.fst) k').length,
    ∃ k ≤ E.length, ∃ t < (level x (E.map Prod.fst) k).length, Q (k, t) (k', t')
  exists_colouring : ∀ {K : Type} {d e : ι → ℕ → K} {Φ : ℕ → ℕ → Prop → K},
    IsLevelColouring E d e Φ → ∃ Φ', IsLevelColouring E' d e Φ' ∧ Φ' 0 = Φ 0 ∧
      Φ' E'.length = Φ E.length ∧ ∀ q q', Q q q' → view Φ' q' = view Φ q

end FoamCat.SpaceFoam
