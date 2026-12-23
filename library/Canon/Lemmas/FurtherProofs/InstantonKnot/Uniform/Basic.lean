/-
Growth classes of constants.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.DerivBound
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Topology.Algebra.Algebra

/-!
# Growth classes

Estimates for infinitely many objects hold with constants that depend on the object.  A growth class
is a set of such families of constants which is closed under sums and products and contains with a
family all smaller ones: a subalgebra that is a lower set.  An example are the sequences that grow
at most like powers of a given one.

## Main definitions

* `FurtherProofs.InstantonKnot.growthSigma D κ`: the constants of finitely many objects over each
  index.
* `FurtherProofs.InstantonKnot.HasUniformDerivs D n f`: functions whose derivatives have bounds in
  the growth class `D`.
-/

open scoped ContDiff NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Λ : Type*}

/-- The families of constants with two indices that are bounded by families in `D` with the first
one. -/
def growthSigma (D : Subalgebra ℝ≥0 (Λ → ℝ≥0)) (κ : Λ → Type*) :
    Subalgebra ℝ≥0 ((Σ α, κ α) → ℝ≥0) where
  carrier := {d | ∃ C ∈ D, ∀ i, d i ≤ C i.1}
  mul_mem' := fun ⟨C, hC, h⟩ ⟨C', hC', h'⟩ => ⟨C * C', D.mul_mem hC hC', fun i =>
    mul_le_mul' (h i) (h' i)⟩
  add_mem' := fun ⟨C, hC, h⟩ ⟨C', hC', h'⟩ => ⟨C + C', D.add_mem hC hC', fun i =>
    add_le_add (h i) (h' i)⟩
  algebraMap_mem' r := ⟨algebraMap _ _ r, D.algebraMap_mem r, fun _ => le_rfl⟩

variable {D : Subalgebra ℝ≥0 (Λ → ℝ≥0)} {κ : Λ → Type*}

theorem isLowerSet_growthSigma : IsLowerSet (growthSigma D κ : Set ((Σ α, κ α) → ℝ≥0)) :=
  fun _ _ hab ⟨C, hC, h⟩ => ⟨C, hC, fun i => (hab i).trans (h i)⟩

/-- The functions `f α` have derivatives up to the order `n`, with bounds in the growth
class `D`. -/
def HasUniformDerivs (D : Subalgebra ℝ≥0 (Λ → ℝ≥0)) {X Y : Λ → Type*}
    [∀ α, NormedAddCommGroup (X α)] [∀ α, NormedSpace ℝ (X α)] [∀ α, NormedAddCommGroup (Y α)]
    [∀ α, NormedSpace ℝ (Y α)] (n : ℕ) (f : ∀ α, X α → Y α) : Prop :=
  ∃ C ∈ D, ∀ α, IsDerivBound n (f α) (C α)

end FurtherProofs.InstantonKnot
