/-
The boundary of a set of tetrahedra at a vertex of a complex.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.Mates
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Sectors at an edge

A sector of the edge `e` at `v` is a tetrahedron of the set `X` listed with `v` first and the
other end of `e` third; it looks at the side opposite to its second vertex. The signs of the
listings of all sectors cancel in pairs, so those of the sectors that look out of `X` add up to
zero: where at most two look out, none or two do, with opposite signs.

## Main definitions and results

* `SpineCalculus.TetComplex.sectors`, `SpineCalculus.TetComplex.cutSectors`.
* `SpineCalculus.TetComplex.IsSplitSet`: at most two sectors of an edge look out.
* `SpineCalculus.TetComplex.IsSplitSet.exists_opposite`: the other sector that looks out.
-/

open scoped Classical
open Finset

noncomputable section

namespace SpineCalculus

namespace TetComplex

variable (K : TetComplex) (v : K.Vertex) (X : Finset K.Tet)

/-- The sectors of `X` at the edge `e` seen from `v`. -/
def sectors (e : K.Edge) : Finset (K.Tet × Equiv.Perm (Fin 4)) :=
  univ.filter fun p => p.1 ∈ X ∧ K.vertex p.1 (p.2 0) = v ∧ K.edge p.1 (p.2 0) (p.2 2) = e

/-- The sectors that look out of `X`. -/
def cutSectors (e : K.Edge) : Finset (K.Tet × Equiv.Perm (Fin 4)) :=
  (K.sectors v X e).filter fun p => (K.mate (p.1, p.2 1)).1 ∉ X

variable {K v X}

/-- Membership among the sectors. -/
theorem mem_sectors {e : K.Edge} {p : K.Tet × Equiv.Perm (Fin 4)} :
    p ∈ K.sectors v X e ↔
      p.1 ∈ X ∧ K.vertex p.1 (p.2 0) = v ∧ K.edge p.1 (p.2 0) (p.2 2) = e := by
  simp [sectors]

/-- Membership among the sectors that look out. -/
theorem mem_cutSectors {e : K.Edge} {p : K.Tet × Equiv.Perm (Fin 4)} :
    p ∈ K.cutSectors v X e ↔
      (p.1 ∈ X ∧ K.vertex p.1 (p.2 0) = v ∧ K.edge p.1 (p.2 0) (p.2 2) = e) ∧
        (K.mate (p.1, p.2 1)).1 ∉ X := by
  simp [cutSectors, sectors]

/-- The sector on the other side of the face that a sector looks at. -/
def acrossSector (p : K.Tet × Equiv.Perm (Fin 4)) : K.Tet × Equiv.Perm (Fin 4) :=
  ((K.mate (p.1, p.2 1)).1, K.gluing (p.1, p.2 1) * p.2)

/-- Crossing a face twice comes back. -/
theorem acrossSector_acrossSector (p : K.Tet × Equiv.Perm (Fin 4)) :
    acrossSector (acrossSector p) = p := by
  have hy : ((K.mate (p.1, p.2 1)).1, (K.gluing (p.1, p.2 1) * p.2) 1) = K.mate (p.1, p.2 1) :=
    Prod.ext rfl (K.gluing_apex _)
  simp only [acrossSector, hy, K.mate_mate, ← mul_assoc, K.gluing_mate_mul, one_mul]

/-- The signs of the sectors that look out add up to zero. -/
theorem sum_sign_cutSectors (e : K.Edge) :
    ∑ p ∈ K.cutSectors v X e, (Equiv.Perm.sign p.2 : ℤ) = 0 := by
  have hall : ∑ p ∈ K.sectors v X e, (Equiv.Perm.sign p.2 : ℤ) = 0 := by
    refine sum_involution (fun p _ => (p.1, p.2 * Equiv.swap 1 3)) ?_ ?_ ?_ ?_
    · intro p _; simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']
    · intro p _ _ h
      have := congrArg (fun q => q.2 1) h
      simp at this
    · intro p hp
      simpa [mem_sectors, Equiv.swap_apply_of_ne_of_ne] using mem_sectors.1 hp
    · intro p _; simp [mul_assoc]
  have hinner : ∑ p ∈ (K.sectors v X e).filter (fun p => (K.mate (p.1, p.2 1)).1 ∈ X),
      (Equiv.Perm.sign p.2 : ℤ) = 0 := by
    refine sum_involution (fun p _ => acrossSector p) ?_ ?_ ?_ ?_
    · intro p _
      simp [acrossSector, Equiv.Perm.sign_mul, K.sign_gluing]
    · intro p _ _ h
      exact K.mate_fst_ne (p.1, p.2 1) (congrArg Prod.fst h : (acrossSector p).1 = p.1)
    · intro p hp
      obtain ⟨hp, hout⟩ := mem_filter.1 hp
      obtain ⟨hX, hv, he⟩ := mem_sectors.1 hp
      have hρ := K.vertex_gluing (p.1, p.2 1)
      have h01 : p.2 0 ≠ p.2 1 := p.2.injective.ne (by decide)
      have h21 : p.2 2 ≠ p.2 1 := p.2.injective.ne (by decide)
      refine mem_filter.2 ⟨mem_sectors.2 ⟨hout, (hρ _ h01).1.trans hv,
        ((hρ _ h21).2 _ h01 (p.2.injective.ne (by decide))).trans he⟩, ?_⟩
      show (K.mate ((K.mate (p.1, p.2 1)).1, (K.gluing (p.1, p.2 1) * p.2) 1)).1 ∈ X
      rw [Equiv.Perm.mul_apply, K.gluing_apex (p.1, p.2 1), Prod.mk.eta, K.mate_mate]
      exact hX
    · intro p _; exact acrossSector_acrossSector p
  rw [← sum_filter_add_sum_filter_not _ (fun p => (K.mate (p.1, p.2 1)).1 ∈ X), hinner,
    zero_add] at hall
  exact hall

variable (K v X)

/-- A set of tetrahedra at `v` out of which at most two sectors look at each edge there. -/
structure IsSplitSet : Prop where
  /-- All tetrahedra of the set are at `v`. -/
  mem_star : ∀ u ∈ X, ∃ i, K.vertex u i = v
  /-- At most two sectors of an edge look out. -/
  card_le : ∀ e, (K.cutSectors v X e).card ≤ 2

variable {K v X}

/-- A sector that looks out has exactly one partner, of the opposite sign. -/
theorem IsSplitSet.exists_opposite (hX : K.IsSplitSet v X) {e : K.Edge}
    {p : K.Tet × Equiv.Perm (Fin 4)} (hp : p ∈ K.cutSectors v X e) :
    ∃ q ∈ K.cutSectors v X e, q ≠ p ∧ Equiv.Perm.sign q.2 = -Equiv.Perm.sign p.2 := by
  have hsum := sum_sign_cutSectors (v := v) (X := X) e
  rw [← add_sum_erase _ _ hp] at hsum
  have hle : ((K.cutSectors v X e).erase p).card ≤ 1 := by
    rw [card_erase_of_mem hp]
    have := hX.card_le e
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h | h
  · rw [card_eq_zero.1 h, sum_empty, add_zero] at hsum
    exact absurd hsum (Units.ne_zero _)
  · obtain ⟨q, hq⟩ := card_eq_one.1 h
    rw [hq, sum_singleton] at hsum
    have hq' : q ∈ (K.cutSectors v X e).erase p := hq ▸ mem_singleton_self q
    exact ⟨q, (mem_erase.1 hq').2, (mem_erase.1 hq').1, Units.ext (by
      rw [Units.val_neg]; omega)⟩

end TetComplex

end SpineCalculus

end
