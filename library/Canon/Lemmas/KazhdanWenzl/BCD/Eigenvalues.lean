/-
The three eigenvalues of the braiding of a generating object with itself.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Transfer

/-!
# The three eigenvalues of a braiding

* `TubaWenzl.HasEigenvalues`: the braiding of `X` with itself acts by `a`, `b`, `c` on the
  constituents `Y`, `Z`, `𝟙` of `X ⊗ X`.
* `TubaWenzl.HasEigenvalues.unique`, `TubaWenzl.HasEigenvalues.of_iso`: the scalars are
  determined, and isomorphic objects have the same.
* `TubaWenzl.permissibleOrthogonal`, `TubaWenzl.permissibleSymplectic`: the diagrams of the
  simple representations of the orthogonal and of the symplectic group.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace TubaWenzl

universe w v u

/-- The diagrams of the orthogonal group of `N × N` matrices: at most `N` boxes in the first two
columns. -/
def permissibleOrthogonal (N : ℕ) : Set YoungDiagram :=
  {μ | μ.colLen 0 + μ.colLen 1 ≤ N}

/-- The diagrams of the symplectic group of `2N × 2N` matrices: at most `N` rows. -/
def permissibleSymplectic (N : ℕ) : Set YoungDiagram :=
  {μ | μ.colLen 0 ≤ N}

/-- The diagram of two boxes in one row. -/
abbrev twoRow : YoungDiagram :=
  YoungDiagram.ofRowLens [2] (by decide)

/-- The diagram of two boxes in one column. -/
abbrev twoCol : YoungDiagram :=
  YoungDiagram.ofRowLens [1, 1] (by decide)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The braiding of `X` with itself acts by `a` on `Y`, by `b` on `Z` and by `c` on the unit
object, all three having nonzero morphisms to `X ⊗ X`. -/
def HasEigenvalues (X Y Z : C) (a b c : k) : Prop :=
  (Nontrivial (Y ⟶ X ⊗ X) ∧ rSymbol k X X Y = a • LinearMap.id) ∧
    (Nontrivial (Z ⟶ X ⊗ X) ∧ rSymbol k X X Z = b • LinearMap.id) ∧
      Nontrivial (𝟙_ C ⟶ X ⊗ X) ∧ rSymbol k X X (𝟙_ C) = c • LinearMap.id

/-- A braiding symbol on a non-trivial space is scalar for one scalar only. -/
theorem eq_of_rSymbol_eq {X Y : C} [Nontrivial (Y ⟶ X ⊗ X)] {a b : k}
    (ha : rSymbol k X X Y = a • LinearMap.id) (hb : rSymbol k X X Y = b • LinearMap.id) :
    a = b := by
  obtain ⟨f, hf⟩ := exists_ne (0 : Y ⟶ X ⊗ X)
  refine smul_left_injective k hf ?_
  simpa using LinearMap.congr_fun (ha.symm.trans hb) f

/-- The three eigenvalues are determined. -/
theorem HasEigenvalues.unique {X Y Z : C} {a b c a' b' c' : k} (h : HasEigenvalues X Y Z a b c)
    (h' : HasEigenvalues X Y Z a' b' c') : a = a' ∧ b = b' ∧ c = c' :=
  ⟨have := h.1.1; eq_of_rSymbol_eq h.1.2 h'.1.2,
    have := h.2.1.1; eq_of_rSymbol_eq h.2.1.2 h'.2.1.2,
    have := h.2.2.1; eq_of_rSymbol_eq h.2.2.2 h'.2.2.2⟩

/-- Isomorphic objects have the same eigenvalues. -/
theorem HasEigenvalues.of_iso {X Y Z X' Y' Z' : C} {a b c : k} (h : HasEigenvalues X Y Z a b c)
    (e : X ≅ X') (f : Y ≅ Y') (g : Z ≅ Z') : HasEigenvalues X' Y' Z' a b c :=
  ⟨⟨nontrivial_hom_tensor_self_of_iso e f h.1.1, rSymbol_eq_smul_id_of_iso e f h.1.2⟩,
    ⟨nontrivial_hom_tensor_self_of_iso e g h.2.1.1, rSymbol_eq_smul_id_of_iso e g h.2.1.2⟩,
    nontrivial_hom_tensor_self_of_iso e (Iso.refl _) h.2.2.1,
    rSymbol_eq_smul_id_of_iso e (Iso.refl _) h.2.2.2⟩

end TubaWenzl
