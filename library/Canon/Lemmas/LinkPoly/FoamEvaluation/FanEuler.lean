/-
The Euler characteristics of unions of fans.
-/
import Canon.LinkPoly.FoamEvaluation.Evaluation
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Ring

/-!
# Unions of fans

A union of fans has as Euler characteristic the number of its centres and corners less that of
its rims.

* `GlFoam.eulerChar_fans`: unions of fans of four triangles.
* `GlFoam.pairEuler`: the Euler characteristic of a set of pairs of points.
-/

namespace GlFoam

open Triangulation

/-- The Euler characteristic of a union of fans of four triangles. -/
theorem eulerChar_fans {α ι : Type} [DecidableEq α] [DecidableEq ι] {T : ℕ}
    (vertex : Fin T → Fin 3 → α) (fan : ι → Fin 4 → Fin T) (corner : ι → Fin 4 → α)
    (centre : ι → α) (I : Finset ι)
    (hv : ∀ i ∈ I, ∀ j, vertex (fan i j) = ![corner i j, corner i (j + 1), centre i])
    (hfan : ∀ i ∈ I, ∀ i' ∈ I, ∀ j j', fan i j = fan i' j' → i = i' ∧ j = j')
    (hcentre : ∀ i ∈ I, ∀ i' ∈ I, centre i = centre i' → i = i')
    (hne : ∀ i ∈ I, ∀ i' ∈ I, ∀ j, centre i ≠ corner i' j)
    (hcor : ∀ i ∈ I, Function.Injective (corner i)) :
    eulerChar vertex ((I ×ˢ Finset.univ).image fun x => fan x.1 x.2) =
      I.card + ((I.biUnion fun i => Finset.univ.image (corner i)).card : ℤ) -
        (I.biUnion fun i => Finset.univ.image fun j => s(corner i j, corner i (j + 1))).card := by
  set A := (I ×ˢ Finset.univ).image fun x : ι × Fin 4 => fan x.1 x.2 with hA
  have hV : (A ×ˢ Finset.univ).image (fun s => tail vertex s) =
      I.image centre ∪ I.biUnion fun i => Finset.univ.image (corner i) := by
    ext v
    simp only [hA, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_union, Finset.mem_biUnion, true_and, Prod.exists]
    constructor
    · rintro ⟨t, k, ⟨i, j, hi, rfl⟩, rfl⟩
      simp only [tail, hv i hi]
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      exacts [Or.inr ⟨i, hi, j, rfl⟩, Or.inr ⟨i, hi, j + 1, rfl⟩, Or.inl ⟨i, hi, rfl⟩]
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, j, rfl⟩)
      exacts [⟨_, 2, ⟨i, 0, hi, rfl⟩, by simp [tail, hv i hi]⟩,
        ⟨_, 0, ⟨i, j, hi, rfl⟩, by simp [tail, hv i hi]⟩]
  have hE : (A ×ˢ Finset.univ).image (fun s => edge vertex s) =
      (I.biUnion fun i => Finset.univ.image fun j => s(corner i j, corner i (j + 1))) ∪
        (I ×ˢ Finset.univ).image fun x => s(corner x.1 x.2, centre x.1) := by
    ext v
    simp only [hA, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_union, Finset.mem_biUnion, true_and, Prod.exists]
    constructor
    · rintro ⟨t, k, ⟨i, j, hi, rfl⟩, rfl⟩
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      exacts [Or.inl ⟨i, hi, j, by simp [edge, tail, head, hv i hi]⟩,
        Or.inr ⟨i, j + 1, hi, by simp [edge, tail, head, hv i hi]⟩,
        Or.inr ⟨i, j, hi, by simp [edge, tail, head, hv i hi, Sym2.eq_swap]⟩]
    · rintro (⟨i, hi, j, rfl⟩ | ⟨i, j, hi, rfl⟩)
      exacts [⟨_, 0, ⟨i, j, hi, rfl⟩, by simp [edge, tail, head, hv i hi]⟩,
        ⟨_, 2, ⟨i, j, hi, rfl⟩, by simp [edge, tail, head, hv i hi, Sym2.eq_swap]⟩]
  have hT : A.card = I.card * 4 := by
    rw [hA, Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rintro ⟨i, j⟩ hi ⟨i', j'⟩ hi' e
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hi hi'
    obtain ⟨rfl, rfl⟩ := hfan i hi.1 i' hi'.1 j j' e
    rfl
  unfold eulerChar
  rw [hV, hE, hT, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_image_of_injOn hcentre, Finset.card_image_of_injOn, Finset.card_product,
    Finset.card_univ, Fintype.card_fin]
  · push_cast; ring
  · rintro ⟨i, j⟩ hi ⟨i', j'⟩ hi' e
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hi hi'
    rcases Sym2.eq_iff.1 e with ⟨e₁, e₂⟩ | ⟨e₁, -⟩
    · obtain rfl := hcentre i hi.1 i' hi'.1 e₂
      obtain rfl := hcor i hi.1 e₁
      rfl
    · exact absurd e₁.symm (hne i' hi'.1 i hi.1 j)
  · simp only [Finset.disjoint_left, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_product, and_true, Prod.exists, not_exists, not_and]
    rintro _ ⟨i, hi, j, rfl⟩ i' j' hi' e
    rcases Sym2.eq_iff.1 e with ⟨-, e'⟩ | ⟨-, e'⟩ <;> exact hne i' hi' i hi _ e'
  · simp only [Finset.disjoint_left, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, not_exists, not_and]
    rintro _ ⟨i, hi, rfl⟩ i' hi' j e
    exact hne i hi i' hi' j e.symm

section Pairs

variable {β : Type} [DecidableEq β]

/-- The points of a set of pairs. -/
def pairEnds (U : Finset (Sym2 β)) : Finset β :=
  U.biUnion Sym2.toFinset

/-- The Euler characteristic of a set of pairs as a graph. -/
def pairEuler (U : Finset (Sym2 β)) : ℤ :=
  ((pairEnds U).card : ℤ) - U.card

/-- A point of a set of pairs. -/
theorem mem_pairEnds {U : Finset (Sym2 β)} {x : β} : x ∈ pairEnds U ↔ ∃ e ∈ U, x ∈ e := by
  simp [pairEnds, Sym2.mem_toFinset]

/-- The points of two sets of pairs. -/
theorem pairEnds_union (U U' : Finset (Sym2 β)) : pairEnds (U ∪ U') = pairEnds U ∪ pairEnds U' :=
  Finset.union_biUnion

/-- The points of the sides of a polygon are its corners. -/
theorem pairEnds_sides {n : ℕ} [NeZero n] (P : Fin n → β) :
    pairEnds (Finset.univ.image fun k => s(P k, P (k + 1))) = Finset.univ.image P := by
  ext x
  simp only [mem_pairEnds, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, hx⟩
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    exacts [⟨k, rfl⟩, ⟨k + 1, rfl⟩]
  · rintro ⟨k, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, by simp⟩

end Pairs

end GlFoam
