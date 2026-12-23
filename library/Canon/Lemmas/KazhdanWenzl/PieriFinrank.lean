import Canon.Lemmas.KazhdanWenzl.PieriModule

/-!
# The dimension of the endomorphism algebra of a tensor power of a Pieri system

Let `P` be a Pieri system for an object `X`. The endomorphism algebra of the `m`-th tensor power
of `X` is the product of the algebras of linear endomorphisms of the modules of the labels of
level `m` (`P.action_bijective`), and the module of a label has the inclusions along the paths
to that label as a basis (`P.inclBasis`). Hence:

* `P.endEquiv m`: the linear equivalence of the endomorphism algebra with the product of the
  spaces of linear endomorphisms of the modules of the labels;
* `P.finite_end_lpow`: the endomorphism algebra of a tensor power is finite-dimensional;
* `P.finrank_end_lpow`: its dimension is the sum of the squares of the numbers of paths to the
  labels of its level.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe w v u

namespace PieriSystem

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] {X : C} {I : ℕ → Type}
  [∀ m, Fintype (I m)] {edge : ∀ m, I m → I (m + 1) → Prop} (P : PieriSystem k X I edge)

/-- The endomorphism algebra of the `m`-th tensor power, as a vector space, is the product of
the spaces of linear endomorphisms of the modules of the labels of level `m`. -/
noncomputable def endEquiv (m : ℕ) :
    End (lpow X m) ≃ₗ[k] ∀ i : I m, Module.End k (P.T m i ⟶ lpow X m) :=
  LinearEquiv.ofBijective
    (SimpleFamily.action k (End (lpow X m)) fun i : I m => P.T m i ⟶ lpow X m).toLinearMap
    (P.action_bijective m)

/-- The module of a label is finite-dimensional: the inclusions along the paths span it. -/
theorem finite_hom_lpow (m : ℕ) (i : I m) : Module.Finite k (P.T m i ⟶ lpow X m) :=
  Module.Finite.of_basis (P.inclBasis m i)

/-- The dimension of the module of a label is the number of paths to the label. -/
theorem finrank_hom_lpow (m : ℕ) (i : I m) :
    Module.finrank k (P.T m i ⟶ lpow X m) = Fintype.card (PieriPath edge m i) :=
  Module.finrank_eq_card_basis (P.inclBasis m i)

include P in
/-- The endomorphism algebra of a tensor power of the object of a Pieri system is
finite-dimensional. -/
theorem finite_end_lpow (m : ℕ) : Module.Finite k (End (lpow X m)) := by
  have : ∀ i : I m, Module.Finite k (P.T m i ⟶ lpow X m) := P.finite_hom_lpow m
  exact Module.Finite.equiv (P.endEquiv m).symm

include P in
/-- **The dimension of the endomorphism algebra of a tensor power** is the sum of the squares
of the numbers of paths to the labels of its level. -/
theorem finrank_end_lpow (m : ℕ) :
    Module.finrank k (End (lpow X m)) = ∑ i : I m, Fintype.card (PieriPath edge m i) ^ 2 := by
  have : ∀ i : I m, Module.Finite k (P.T m i ⟶ lpow X m) := P.finite_hom_lpow m
  rw [(P.endEquiv m).finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.finrank_linearMap, P.finrank_hom_lpow, sq]

end PieriSystem

end KazhdanWenzl
