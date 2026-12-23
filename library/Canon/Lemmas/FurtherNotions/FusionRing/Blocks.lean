/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.FusionRing.OuterTensor
import Canon.Lemmas.FurtherNotions.FusionRing.ThreePoints
import Canon.Lemmas.FurtherProofs.LevelVacua.IsomorphicModules
import Canon.Lemmas.FurtherProofs.LevelVacua.OfDatum

/-!
# The fusion numbers of a semisimple group

A compact simply connected group has simple factors, with the Lie algebras `g j`, and a level `k j`
for each factor.  Its representations of level `k` are the outer tensor products of the integrable
modules of the factors.  The fusion numbers are the dimensions of the conformal blocks of three
representations at three points of the sphere.

## Main definitions

* `FurtherNotions.FusionRing.productRep`: the representation of a tuple of weights.
* `FurtherNotions.FusionRing.fusionNumber`: the dimension of the conformal blocks.

## Main results

* `FurtherNotions.FusionRing.finrank_conformalBlocks_eq_fusionNumber`: all integrable modules of the
  same highest weights have these numbers.
* `FurtherNotions.FusionRing.fusionNumber_eq_prod`: the fusion numbers in terms of the factors.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open CFT LieAlgebra Module FarTopology.ConformalBlocks

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherNotions.FusionRing

variable {J : Type*} [Fintype J] [DecidableEq J] {I g : J → Type} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] [∀ j, LieRing (g j)] [∀ j, LieAlgebra ℂ (g j)]
  [∀ j, FiniteDimensional ℂ (g j)] [∀ j, IsSimple ℂ (g j)] (A : ∀ j, AffineDatum (I j) (g j))
  (k : J → ℕ)

/-- The representation `V_x` of a tuple `x` of weights of the levels `k j`: the outer tensor product
of the integrable modules of highest weight `x j`. -/
def productRep (x : ∀ j, (A j).Label (k j)) : AffineLaurent.LevelModule
    (productForm_lieInvariant (fun j => (k j : ℂ)) fun j => (A j).form_inv)
    (productForm_isSymm (fun j => (k j : ℂ)) fun j => (A j).form_symm) (1 : ℂ)
    (⨂[ℂ] j, (A j).integrableModule (k j) (x j)) :=
  outerTensor fun j => (A j).integrableRep (k j) (x j)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] (P : InsertionData X (Fin 3))

/-- The dimension of the space of conformal blocks of `V_x`, `V_y` and `V_(z*)` at three points,
where `z*` is the weight of the dual representation of `V_z`. -/
def fusionNumber (x y z : ∀ j, (A j).Label (k j)) : ℕ :=
  finrank ℂ (conformalBlocks P fun i =>
    productRep A k (![x, y, fun j => (A j).dualLabel (k j) (z j)] i))

variable {A k}

/-- **The fusion numbers do not depend on the modules**: they are those of the outer tensor products
of any integrable modules of the same highest weights. -/
theorem finrank_conformalBlocks_eq_fusionNumber {x y z : ∀ j, (A j).Label (k j)}
    {M : Fin 3 → J → Type} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module ℂ (M i j)]
    {ρ : ∀ i j, (A j).LevelModule (k j : ℂ) (M i j)} {v : ∀ i j, M i j}
    (h : ∀ i j, (A j).IsIntegrable (ρ i j)
      (fun a => ((![x j, y j, (A j).dualLabel (k j) (z j)] i).1 a : ℂ)) (v i j)) :
    finrank ℂ (conformalBlocks P fun i => outerTensor (ρ i)) = fusionNumber A k P x y z := by
  let lab : Fin 3 → ∀ j, (A j).Label (k j) := ![x, y, fun j => (A j).dualLabel (k j) (z j)]
  have hi : ∀ i j, ![x j, y j, (A j).dualLabel (k j) (z j)] i = lab i j := fun i j => by
    fin_cases i <;> rfl
  have key : ∀ i j, ∃ F : (A j).integrableModule (k j) (lab i j) ≃ₗ[ℂ] M i j,
      ∀ u m, F (((A j).integrableRep (k j) (lab i j)).toLieHom u m) = (ρ i j).toLieHom u (F m) :=
    fun i j => by
      obtain ⟨F, -, hF⟩ := ((A j).isIntegrable_integrableVector (k j) (lab i j)).exists_equiv
        (hi i j ▸ h i j)
      exact ⟨F, hF⟩
  choose F hF using key
  refine (finrank_conformalBlocks_outerTensor ρ P).trans (Eq.trans (Finset.prod_congr rfl
    fun j _ => ?_) (finrank_conformalBlocks_outerTensor
      (fun i j => (A j).integrableRep (k j) (lab i j)) P).symm)
  obtain ⟨e⟩ := nonempty_conformalBlocks_equiv P (fun i => F i j) fun i => hF i j
  exact e.finrank_eq

/-- **The fusion numbers of a product** are the products of those of the factors. -/
theorem fusionNumber_eq_prod (hA : ∀ j i, 0 < (A j).comark i) (hX : Surface.IsOfType X 0 0 0)
    (x y z : ∀ j, (A j).Label (k j)) : fusionNumber A k P x y z = ∏ j, finrank ℂ
      (AffineDatum.fusionForms (topAction ((A j).integrableRep (k j) (x j))) (y j) (z j)) := by
  refine (finrank_conformalBlocks_outerTensor (fun i j => (A j).integrableRep (k j)
    ((![x, y, fun j => (A j).dualLabel (k j) (z j)] : Fin 3 → ∀ j, (A j).Label (k j)) i j))
      P).trans (Finset.prod_congr rfl fun j _ => ?_)
  refine Eq.trans ?_ (finrank_conformalBlocks_fin_three ((A j).levelData (k j) (hA j)) hX P
    (x j) (y j) (z j))
  refine congrArg (fun lab : Fin 3 → (A j).Label (k j) =>
    finrank ℂ (conformalBlocks P fun i => (A j).integrableRep (k j) (lab i))) (funext fun i => ?_)
  fin_cases i <;> rfl

end FurtherNotions.FusionRing
