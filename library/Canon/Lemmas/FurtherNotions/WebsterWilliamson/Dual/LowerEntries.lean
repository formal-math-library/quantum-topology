import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.EntryThom
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.Frames
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Decompositions into lines with the same flags

The matrices that relate two decompositions of the strands of a web into lines have entries below
the diagonal, for any order of the lines. If these vanish, then the two decompositions have the same
flags. So the first columns of the matrices of the vertices vanish for the one if and only if they
do for the other.

## Main definitions

* `WebsterWilliamson.Web.lowerEntries W ρ`: the entries below the diagonal.
* `WebsterWilliamson.Web.IsInitial ρ E`: the entries in `E` are those of first columns.

## Main results

* `FurtherNotions.WebsterWilliamson.isUnion_firstLines`,
  `FurtherNotions.WebsterWilliamson.isUnion_secondLines`: the zeros of first columns for the two
  decompositions, if the flags are the same.
-/

open Matrix WebsterWilliamson Web

noncomputable section

namespace WebsterWilliamson.Web

variable {N : ℕ} (W : Web N) (ρ : W.Edge → Fin N → ℕ)

/-- The entries below the diagonal of the matrices of an edge, for an order of the lines. -/
def lowerEntries (x : W.Edge) : Set (Fin N × Fin N) :=
  {p | W.edge x p.1 = W.edge x p.2 ∧ ρ x p.2 < ρ x p.1}

/-- A set of entries of the matrices of the vertices consists of the first columns of blocks. -/
def IsInitial (E : W.Vertex → Set (Fin N × Fin N)) : Prop :=
  ∀ a i j i' j', (i, j) ∈ E a → W.edge (W.left a) i = W.edge (W.left a) i' →
    W.edge (W.right a) j' = W.edge (W.right a) j → ρ (W.right a) j' ≤ ρ (W.right a) j →
      (i', j') ∈ E a

variable {W ρ} {E : W.Vertex → Set (Fin N × Fin N)} (hE : W.IsInitial ρ E) {k : Type} [CommRing k]
  {A : Type} [CommRing A] [Algebra k A]

include hE in
theorem entryIdeal_smul_le_sup (g : (W.stack k).Group A) (x : (W.stack k).Points A) {J : Ideal A}
    (hJ : ∀ y, ∀ p ∈ W.lowerEntries ρ y, (W.group A g y)⁻¹.1.1 p.1 p.2 ∈ J) :
    entryIdeal E (g • x) ≤ entryIdeal E x ⊔ J := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨a, ⟨i, j⟩, hij, rfl⟩
  let h := W.group A g (W.left a)
  let h' := (W.group A g (W.right a))⁻¹
  change (h.1.1 * (W.points A x a).1.1 * h'.1.1) i j ∈ entryIdeal E x ⊔ J
  simp only [mul_apply, Finset.sum_mul]
  refine Ideal.sum_mem _ fun j' _ ↦ Ideal.sum_mem _ fun i' _ ↦ ?_
  by_cases hi : W.edge (W.left a) i = W.edge (W.left a) i'
  · by_cases hj : W.edge (W.right a) j' = W.edge (W.right a) j
    · obtain hlt | hle := lt_or_ge (ρ (W.right a) j) (ρ (W.right a) j')
      · exact Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (hJ _ (j', j) ⟨hj, hlt⟩))
      · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_sup_left
          (Ideal.subset_span ⟨a, _, hE a i j i' j' hij hi hj hle, rfl⟩)))
    · rw [h'.2 j' j hj, mul_zero]
      exact zero_mem _
  · rw [h.2 i i' hi, zero_mul, zero_mul]
    exact zero_mem _

variable (ρ) in
/-- The lower entries of the matrices that relate the two decompositions into lines. -/
def lowerIdeal (z : (W.framed.flags.stack k).Points A) : Ideal A :=
  entryIdeal (W := W.framed.flags) (Sum.elim (fun _ ↦ ∅) (W.lowerEntries ρ)) z

theorem entryIdeal_framed (E : W.Vertex → Set (Fin N × Fin N))
    (z : (W.framed.flags.stack k).Points A) :
    entryIdeal (W := W.framed.flags) (Sum.elim E (W.lowerEntries ρ)) z =
      entryIdeal E ((W.fromFlags.map k).onPoints ((W.firstLines.map k).onPoints z)) ⊔
        lowerIdeal ρ z := by
  refine (congrArg Ideal.span (Set.ext fun c ↦ ?_)).trans (Ideal.span_union _ _)
  constructor
  · rintro ⟨a | x, p, hp, rfl⟩
    exacts [.inl ⟨a, p, hp, rfl⟩, .inr ⟨.inr x, p, hp, rfl⟩]
  · rintro (⟨a, p, hp, rfl⟩ | ⟨a | x, p, hp, rfl⟩)
    exacts [⟨.inl a, p, hp, rfl⟩, hp.elim, ⟨.inr x, p, hp, rfl⟩]

theorem mem_lowerIdeal (z : (W.framed.flags.stack k).Points A) (x : W.Edge) {p : Fin N × Fin N}
    (hp : p ∈ W.lowerEntries ρ x) : (W.group A (frame z) x).1.1 p.1 p.2 ∈ lowerIdeal ρ z :=
  Ideal.subset_span ⟨.inr x, p, hp, rfl⟩

include hE in
theorem entryIdeal_secondPoint_le (z : (W.framed.flags.stack k).Points A) :
    entryIdeal E (secondPoint z) ≤
      entryIdeal (W := W.framed.flags) (Sum.elim E (W.lowerEntries ρ)) z := by
  rw [entryIdeal_framed]
  refine entryIdeal_smul_le_sup hE _ _ fun y p hp ↦ ?_
  rw [map_inv, Pi.inv_apply, inv_inv]
  exact mem_lowerIdeal z y hp

include hE in
theorem entryIdeal_firstLines_le {K : Type} [Field K] [Algebra k K]
    (z : (W.framed.flags.stack k).Points K) (hz : lowerIdeal ρ z = ⊥) :
    entryIdeal E ((W.fromFlags.map k).onPoints ((W.firstLines.map k).onPoints z)) ≤
      entryIdeal E (secondPoint z) := by
  have h := entryIdeal_smul_le_sup hE (frame z) (secondPoint z) (J := ⊥) fun y p hp ↦ ?_
  · rw [secondPoint, smul_inv_smul, sup_bot_eq] at h
    exact h
  let g := (W.group K (frame z) y).1
  have hg : BlockTriangular g.1 (ρ y) := fun i j hij ↦ by
    by_cases h : W.edge y i = W.edge y j
    · exact (Submodule.mem_bot K).1 (hz ▸ mem_lowerIdeal z y (p := (i, j)) ⟨h, hij⟩)
    · exact (W.group K (frame z) y).2 i j h
  have h := blockTriangular_inv_of_blockTriangular hg hp.2
  rw [← coe_units_inv] at h
  exact h

end WebsterWilliamson.Web

namespace FurtherNotions.WebsterWilliamson

variable {N : ℕ} {W : Web N} {ρ : W.Edge → Fin N → ℕ} {E : W.Vertex → Set (Fin N × Fin N)}
  {k : Type} [Field k]

/-- The points where the entries in a set have no common zero. -/
theorem mem_entryOpen_iff {A : Type} [CommRing A] [Algebra k A] (y : (W.flags.stack k).Points A) :
    y ∈ (entryOpen E k).1 A ↔ entryIdeal E ((W.fromFlags.map k).onPoints y) = ⊤ := .rfl

/-- The zeros of some entries, where the matrices of the edges are triangular. -/
theorem isUnion_firstLines :
    IsUnion (entryOpen (W := W.framed) (Sum.elim E (W.lowerEntries ρ)) k)
      (openPreimage (W.firstLines.map k) (entryOpen E k))
        (entryOpen (W := W.framed) (Sum.elim (fun _ ↦ ∅) (W.lowerEntries ρ)) k) where
  left_le A _ _ z h := by
    have h : (W.firstLines.map k).onPoints z ∈ (entryOpen E k).1 A := h
    exact (entryIdeal_framed E z).trans (top_le_iff.1
      (((mem_entryOpen_iff _).1 h).ge.trans le_sup_left))
  right_le A _ _ z h := (entryIdeal_framed E z).trans (top_le_iff.1 (h.ge.trans le_sup_right))
  mem_or_mem K _ _ z h := by
    obtain h' | h' := Ideal.eq_bot_or_top (lowerIdeal ρ z)
    · have h₁ : (W.firstLines.map k).onPoints z ∈ (entryOpen E k).1 K :=
        (mem_entryOpen_iff _).2 ((sup_bot_eq _).symm.trans
          ((congrArg _ h'.symm).trans ((entryIdeal_framed E z).symm.trans h)))
      exact .inl h₁
    · exact .inr h'

/-- The zeros of some entries, where the matrices of the edges are triangular, for the second
decomposition. -/
theorem isUnion_secondLines (hE : W.IsInitial ρ E) :
    IsUnion (entryOpen (W := W.framed) (Sum.elim E (W.lowerEntries ρ)) k)
      (openPreimage (W.secondLines k) (entryOpen E k))
        (entryOpen (W := W.framed) (Sum.elim (fun _ ↦ ∅) (W.lowerEntries ρ)) k) where
  left_le A _ _ z h := by
    have h : (W.secondLines k).onPoints z ∈ (entryOpen E k).1 A := h
    exact top_le_iff.1 (((mem_entryOpen_iff _).1 h).ge.trans (entryIdeal_secondPoint_le hE z))
  right_le := (isUnion_firstLines (E := E)).right_le
  mem_or_mem K _ _ z h := by
    obtain h' | h' := Ideal.eq_bot_or_top (lowerIdeal ρ z)
    · have h₂ := (h.symm.trans (entryIdeal_framed E z)).le
      rw [h', sup_bot_eq] at h₂
      have h₁ : (W.secondLines k).onPoints z ∈ (entryOpen E k).1 K :=
        (mem_entryOpen_iff _).2 (top_le_iff.1 (h₂.trans (entryIdeal_firstLines_le hE z h')))
      exact .inl h₁
    · exact .inr h'

end FurtherNotions.WebsterWilliamson
