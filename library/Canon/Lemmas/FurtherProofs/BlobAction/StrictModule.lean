/-
The total complex of a simplicial complex with a strict action of a simplicial monoid.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.TotalAction
import Canon.Lemmas.FurtherProofs.BlobAction.TotalRetraction
import Canon.StatementNotions.SimplicialMonoidChains

/-!
# Modules over the chains of a simplicial monoid

Let a simplicial monoid `E` act strictly on a simplicial complex of modules `M`.  Then the total
complex of `M` is a strict module over the chain algebra of `E`, a vertex of `E` acts on `M₀` as
before, and `M₀` is equivalent to the total complex when the degeneracies are equivalences.

## Main definitions

* `FurtherProofs.BlobAction.StrictAction E M`: strict actions.
* `FurtherProofs.BlobAction.StrictAction.total`: the action of the chain algebra.

## Main results

* `FurtherProofs.BlobAction.StrictAction.total_assoc`,
  `FurtherProofs.BlobAction.StrictAction.pairing_total_vertex`,
  `FurtherProofs.BlobAction.StrictAction.total_naturality`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open StatementNotions.ChainPairing StatementNotions.SimplicialMonoid
open FieldTheoryResults.BlobAction (pairing)
open scoped MonObj

universe v u

noncomputable section

namespace FurtherProofs.BlobAction

variable {R : Type (max v u)} [CommRing R]

/-- A **strict action** of a simplicial monoid on a simplicial complex of modules. -/
structure StrictAction (E : SimplicialObject MonCat.{v})
    (M : SimplicialObject (ChainComplex (ModuleCat.{max v u} R) ℕ)) where
  /-- The action of the simplices of one dimension. -/
  act : ∀ n : SimplexCategoryᵒᵖ, E.obj n →* End (M.obj n)
  /-- The action commutes with the simplicial operators. -/
  act_map : ∀ {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (σ : E.obj m),
    act m σ ≫ M.map θ = M.map θ ≫ act n (E.map θ σ)

namespace StrictAction

variable {E : SimplicialObject MonCat.{v}}
  {M : SimplicialObject (ChainComplex (ModuleCat.{max v u} R) ℕ)} (α : StrictAction E M)

/-- The action of the simplices. -/
def simplexAction : SimplexAction (simplices.{v, u}.obj E) M where
  act n σ := α.act n σ.down
  act_map θ σ := α.act_map θ σ.down

/-- The action of the chain algebra on the total complex. -/
def total : ((chainAlgebra.{v, u} R).obj E).X ⊗ BlobAction.total M ⟶ BlobAction.total M :=
  totalAction α.simplexAction

theorem total_assoc : μ[((chainAlgebra.{v, u} R).obj E).X] ▷ BlobAction.total M ≫ α.total =
    (α_ _ _ _).hom ≫ _ ◁ α.total ≫ α.total :=
  (congrArg (· ▷ _ ≫ _) (pontryaginProduct_eq R E)).trans
    (totalAction_assoc α.simplexAction _ (fun θ => simplices_map_mul E θ.op) fun _ σ τ =>
      map_mul (α.act _) σ.down τ.down)

/-- A vertex of the monoid acts on the vertices of `M` as before. -/
theorem pairing_total_vertex (f : E _⦋0⦌) {n : ℕ} (y : (M _⦋0⦌).X n) :
    pairing α.total (zero_add n) (simplexChain R (K := simplices.{v, u}.obj E) ⟨f⟩)
        ((pointIncl M).f n y) =
      (pointIncl M).f n ((α.act _ f).f n y) := by
  refine (pairing_totalAction_vertex α.simplexAction _ _).trans ?_
  refine congr(ModuleCat.Hom.hom (HomologicalComplex.Hom.f
    $(pointIncl_mapTotal M (vertexAct α.simplexAction ⟨f⟩)) n) y).trans ?_
  exact congr(ModuleCat.Hom.hom (HomologicalComplex.Hom.f
    ($(vertexAct_zero α.simplexAction ⟨f⟩) ≫ pointIncl M) n) y)

/-- Maps of simplicial complexes that respect strict actions respect the actions of the chain
algebras. -/
theorem total_naturality {E' : SimplicialObject MonCat.{v}}
    {M' : SimplicialObject (ChainComplex (ModuleCat.{max v u} R) ℕ)} (α' : StrictAction E' M')
    (φ : E ⟶ E') (f : M ⟶ M')
    (H : ∀ n (σ : E.obj n), α.act n σ ≫ f.app n = f.app n ≫ α'.act n (φ.app n σ)) :
    α.total ≫ mapTotal f = (((chainAlgebra.{v, u} R).map φ).hom ⊗ₘ mapTotal f) ≫ α'.total :=
  totalAction_naturality (simplices.map φ) f fun n σ => H n σ.down

end StrictAction

end FurtherProofs.BlobAction

end
