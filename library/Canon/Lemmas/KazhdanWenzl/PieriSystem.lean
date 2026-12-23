import Canon.Lemmas.BoxRule.YoungDiagram
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Preadditive.HomOrthogonal

/-!
# Pieri systems

The reconstruction of a tensor category with the fusion rules of `SL_n` uses of the category
only the rule for tensoring a simple object with the vector object `X`, on either side. This
file states that rule as a structure on a linear monoidal category, level by level: the simple
constituents of the `m`-th tensor power of `X` are labelled by a type `I m`, and tensoring with
`X` moves from level `m` to level `m + 1` along a relation `edge`.

* `KazhdanWenzl.PieriSystem`: the structure.
* `KazhdanWenzl.YDn`, `KazhdanWenzl.YDn.edge`: the labels and the relation of `SL_n`, Young
  diagrams with `m` boxes and at most `n` rows, and inclusion of diagrams.

Within one level the objects are pairwise non-isomorphic, which fails across levels for
`SL_n` (a diagram and the same diagram with a column of length `n` added label isomorphic
objects); this is why the structure is graded.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe v u

/-- A Pieri system for an object `X` of a `k`-linear monoidal category, with labels `I m` at
level `m` and the relation `edge` between consecutive levels: objects `T m i` with scalar
endomorphisms, nonzero and without nonzero morphisms between different objects of one level;
one label at level `0`, whose object is the unit; and for every label `i` of level `m`
decompositions of `T m i ⊗ X` and of `X ⊗ T m i` into the objects `T (m + 1) j` with
`edge m i j`, each once, given by inclusions and projections. -/
structure PieriSystem (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] (X : C) (I : ℕ → Type) [∀ m, Fintype (I m)]
    (edge : ∀ m, I m → I (m + 1) → Prop) where
  /-- The object with label `i` at level `m`. -/
  T : ∀ m, I m → C
  /-- Different objects of one level have no nonzero morphisms between them. -/
  orth : ∀ m, HomOrthogonal (T m)
  /-- Endomorphisms of the objects are scalars. -/
  scalar : ∀ m i (f : T m i ⟶ T m i), ∃ c : k, f = c • 𝟙 (T m i)
  /-- The objects are not zero. -/
  ne_zero : ∀ m i, 𝟙 (T m i) ≠ 0
  /-- The label of level `0`. -/
  root : I 0
  /-- There is only one label of level `0`. -/
  root_unique : ∀ i : I 0, i = root
  /-- The object of level `0` is the unit object. -/
  unitIso : T 0 root ≅ 𝟙_ C
  /-- The inclusion of `T (m + 1) j` into `T m i ⊗ X`. -/
  inclR : ∀ {m} (i : I m) (j : I (m + 1)), T (m + 1) j ⟶ T m i ⊗ X
  /-- The projection of `T m i ⊗ X` onto `T (m + 1) j`. -/
  projR : ∀ {m} (i : I m) (j : I (m + 1)), T m i ⊗ X ⟶ T (m + 1) j
  /-- Along an edge the inclusion is a section of the projection. -/
  inclR_projR : ∀ {m} (i : I m) (j : I (m + 1)), edge m i j → inclR i j ≫ projR i j = 𝟙 _
  /-- Off the edges the inclusion is zero. -/
  inclR_eq_zero : ∀ {m} (i : I m) (j : I (m + 1)), ¬ edge m i j → inclR i j = 0
  /-- Off the edges the projection is zero. -/
  projR_eq_zero : ∀ {m} (i : I m) (j : I (m + 1)), ¬ edge m i j → projR i j = 0
  /-- `T m i ⊗ X` is the direct sum of the `T (m + 1) j` along the edges from `i`. -/
  sum_projR_inclR : ∀ {m} (i : I m), ∑ j, projR i j ≫ inclR i j = 𝟙 (T m i ⊗ X)
  /-- The inclusion of `T (m + 1) j` into `X ⊗ T m i`. -/
  inclL : ∀ {m} (i : I m) (j : I (m + 1)), T (m + 1) j ⟶ X ⊗ T m i
  /-- The projection of `X ⊗ T m i` onto `T (m + 1) j`. -/
  projL : ∀ {m} (i : I m) (j : I (m + 1)), X ⊗ T m i ⟶ T (m + 1) j
  /-- Along an edge the inclusion is a section of the projection. -/
  inclL_projL : ∀ {m} (i : I m) (j : I (m + 1)), edge m i j → inclL i j ≫ projL i j = 𝟙 _
  /-- Off the edges the inclusion is zero. -/
  inclL_eq_zero : ∀ {m} (i : I m) (j : I (m + 1)), ¬ edge m i j → inclL i j = 0
  /-- Off the edges the projection is zero. -/
  projL_eq_zero : ∀ {m} (i : I m) (j : I (m + 1)), ¬ edge m i j → projL i j = 0
  /-- `X ⊗ T m i` is the direct sum of the `T (m + 1) j` along the edges from `i`. -/
  sum_projL_inclL : ∀ {m} (i : I m), ∑ j, projL i j ≫ inclL i j = 𝟙 (X ⊗ T m i)

/-- The Young diagrams with `m` boxes and at most `n` rows: the labels of the simple
constituents of the `m`-th tensor power of the vector representation of `SL_n`. -/
def YDn (n m : ℕ) : Type :=
  {l : YoungDiagram // l.card = m ∧ l.colLen 0 ≤ n}

/-- There are finitely many Young diagrams with `m` boxes and at most `n` rows. -/
instance YDn.finite (n m : ℕ) : Finite (YDn n m) := by
  have h := YoungDiagram.finite_setOf_cells_subset (Finset.range m ×ˢ Finset.range m)
  have := h.to_subtype
  refine Finite.of_injective
    (fun l : YDn n m => (⟨l.1, fun c hc => ?_⟩ :
      {ν : YoungDiagram | ν.cells ⊆ Finset.range m ×ˢ Finset.range m})) fun l l' hll' => ?_
  · obtain ⟨i, j⟩ := c
    rw [YoungDiagram.mem_cells] at hc
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, ← l.2.1]
    exact ⟨YoungDiagram.fst_lt_card_of_mem hc, YoungDiagram.snd_lt_card_of_mem hc⟩
  · exact Subtype.ext (Subtype.mk.inj hll')

/-- The finite type of Young diagrams with `m` boxes and at most `n` rows. -/
noncomputable instance YDn.fintype (n m : ℕ) : Fintype (YDn n m) :=
  Fintype.ofFinite _

/-- The relation between consecutive levels of Young diagrams: inclusion, which for diagrams
with `m` and `m + 1` boxes means that the second is the first with one box added. -/
def YDn.edge (n m : ℕ) (l : YDn n m) (l' : YDn n (m + 1)) : Prop :=
  l.1 ≤ l'.1

end KazhdanWenzl
