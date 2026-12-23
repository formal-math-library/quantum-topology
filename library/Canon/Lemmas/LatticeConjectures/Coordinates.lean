/-
Named clauses of the coordinates of a braided category.
-/
import Canon.FusionTheory.Coordinates

/-!
# The clauses of coordinates of a braided category

When a braided fusion theory gives the coordinates of a category for the objects `S a`, these
objects are simple, one in each class, with scalar endomorphisms, the vacuum goes to the unit
object and the twist acts by the topological spins. The lemmas below name these clauses, and
`exists_bases` the bases of the splittings, so that proofs need not know their order.

## Main results

* `LatticeConjectures.Coordinates.exists_label_iso`: every simple object is one of the
  `S a` up to isomorphism.
* `LatticeConjectures.Coordinates.exists_bases`: the bases with the F-symbols and the
  exchanges as their matrices.
-/

open CategoryTheory MonoidalCategory TensorCat FusionTheory

namespace LatticeConjectures.Coordinates

universe v u

variable {M : Type*} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}

/-- The objects of the labels are simple. -/
theorem simple (h : B.IsCoordinatesOf θ S) (a : M) : Simple (S a) :=
  h.2.2.2.2.1 a

/-- Two labels with isomorphic objects are equal. -/
theorem eq_of_iso (h : B.IsCoordinatesOf θ S) : ∀ a b, Nonempty (S a ≅ S b) → a = b :=
  h.2.2.2.2.2.1

/-- Every simple object is isomorphic to the object of a label. -/
theorem exists_label_iso (h : B.IsCoordinatesOf θ S) :
    ∀ X : C, Simple X → ∃ a, Nonempty (X ≅ S a) :=
  h.2.2.2.2.2.2.1

/-- The endomorphisms of the object of a label are scalars. -/
theorem finrank_end (h : B.IsCoordinatesOf θ S) (a : M) :
    Module.finrank ℂ (S a ⟶ S a) = 1 :=
  h.2.2.2.2.2.2.2.1 a

/-- The vacuum goes to the unit object. -/
theorem nonempty_vacuum_iso (h : B.IsCoordinatesOf θ S) : Nonempty (S T.one ≅ 𝟙_ C) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, unit, -⟩ := h
  exact ⟨unit⟩

/-- The twist of the object of a label is the topological spin of the label. -/
theorem twist_app (h : B.IsCoordinatesOf θ S) (a : M) :
    θ.hom.app (S a) = T.topologicalSpin B a • 𝟙 (S a) :=
  h.2.2.2.2.2.2.2.2.2.1 a

/-- The bases of the splittings, in which the associator and the braiding have the matrices
`T.F` and `B.R`. -/
theorem exists_bases (h : B.IsCoordinatesOf θ S) :
    ∃ e : ∀ a b c, Module.Basis (T.V a b c) ℂ (S c ⟶ S a ⊗ S b),
      (∀ a b c u (l : Σ p, T.V a b p × T.V p c u),
        e l.1 c u l.2.2 ≫ (e a b l.1 l.2.1 ▷ S c) ≫ (α_ (S a) (S b) (S c)).hom =
          ∑ r : Σ q, T.V a q u × T.V b c q,
            T.F a b c u l r • (e a r.1 u r.2.1 ≫ (S a ◁ e b c r.1 r.2.2))) ∧
      ∀ a b c (ψ : T.V a b c),
        e a b c ψ ≫ (β_ (S a) (S b)).hom = ∑ ψ', B.R a b c ψ ψ' • e b a c ψ' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, e, -, -, hF, hR⟩ := h
  exact ⟨e, hF, hR⟩

end LatticeConjectures.Coordinates
