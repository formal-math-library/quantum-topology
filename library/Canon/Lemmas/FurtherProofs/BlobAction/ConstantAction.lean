/-
Actions of a simplicial monoid on a complex in which only the vertices matter.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.ModuleTransfer
import Canon.Lemmas.FurtherProofs.BlobAction.StrictModule
import Canon.StatementNotions.CoherentAction

/-!
# Actions on constant simplicial complexes

Let a simplicial monoid act on a complex `B` such that all vertices of a simplex act in the same
way; in other words it acts strictly on the constant simplicial complex `B`.  Then its chain algebra
acts on `B`, up to coherent homotopy, and the vertices act as before.

## Main definitions

* `FurtherProofs.BlobAction.StrictAction.IsAction`: the actions of the chain algebra.

## Main results

* `FurtherProofs.BlobAction.StrictAction.exists_isAction`,
  `FurtherProofs.BlobAction.StrictAction.IsAction.isCoherentAction`,
  `FurtherProofs.BlobAction.StrictAction.IsAction.naturality`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open StatementNotions.ChainPairing StatementNotions.SimplicialMonoid
open FieldTheoryResults.BlobAction (transferredAction)
open _root_.BlobAction (restrictLeft)
open scoped MonObj

universe v u

noncomputable section

namespace FurtherProofs.BlobAction

section

variable {R : Type u} [CommRing R] (B : ChainComplex (ModuleCat.{u} R) ℕ)

/-- The constant simplicial complex. -/
abbrev constantComplex : SimplicialObject (ChainComplex (ModuleCat.{u} R) ℕ) :=
  (Functor.const _).obj B

/-- A complex is equivalent to the total complex of the constant simplicial complex. -/
theorem exists_homotopyEquiv_constantComplex :
    ∃ φ : HomotopyEquiv B (total (constantComplex B)), φ.hom = pointIncl (constantComplex B) :=
  exists_homotopyEquiv_total (M := constantComplex B) fun _ =>
    ⟨𝟙 B, ⟨Homotopy.ofEq (Category.comp_id _)⟩⟩

end

namespace StrictAction

variable {R : Type (max v u)} [CommRing R] {E E' : SimplicialObject MonCat.{v}}
  {B B' : ChainComplex (ModuleCat.{max v u} R) ℕ} (α : StrictAction E (constantComplex B))
  (α' : StrictAction E' (constantComplex B'))

/-- Actions of the chain algebra on `B` that come from the total complex of the constant simplicial
complex. -/
def IsAction (e : ((chainAlgebra.{v, u} R).obj E).X ⊗ B ⟶ B) : Prop :=
  ∃ φ : HomotopyEquiv B (BlobAction.total (constantComplex B)),
    φ.hom = pointIncl (constantComplex B) ∧
      Nonempty (Homotopy e (transferredAction α.total φ.hom φ.inv))

/-- **The action**, with the given values on the vertices. -/
theorem exists_isAction : ∃ e, α.IsAction e ∧ ∀ g : E _⦋0⦌,
    restrictLeft e (simplexChain R (K := simplices.{v, u}.obj E) ⟨g⟩) = α.act _ g := by
  obtain ⟨φ, hφ⟩ := exists_homotopyEquiv_constantComplex B
  let : MonObj ((simplices.{v, u}.obj E).chainComplex (ModuleCat.of R R)) :=
    ((chainAlgebra.{v, u} R).obj E).mon
  obtain ⟨e, he, hv, -⟩ := _root_.BlobAction.exists_action_of_homotopyEquiv
    (K := simplices.{v, u}.obj E) α.total α.total_assoc φ (fun g => α.act _ g.down) fun g => by
      rw [hφ]
      refine ⟨Homotopy.ofEq ?_⟩
      ext n y
      exact (α.pairing_total_vertex g.down y).symm
  exact ⟨e, ⟨φ, hφ, he⟩, fun g => hv ⟨g⟩⟩

variable {α α'}

/-- An action is associative up to coherent homotopy. -/
theorem IsAction.isCoherentAction {e : ((chainAlgebra.{v, u} R).obj E).X ⊗ B ⟶ B}
    (h : α.IsAction e) : Nonempty (Homotopy (μ ▷ B ≫ e) ((α_ _ _ _).hom ≫ _ ◁ e ≫ e)) ∧
      PLBlob.IsCoherentAction e := by
  obtain ⟨φ, -, ⟨he⟩⟩ := h
  exact _root_.BlobAction.exists_aInfinityModule_of_homotopy_transferredAction α.total α.total_assoc
    φ.homotopyInvHomId e he

/-- **Naturality** of the action. -/
theorem IsAction.naturality {e e'} (h : α.IsAction e) (h' : α'.IsAction e') (θ : E ⟶ E')
    (f : B ⟶ B') (H : ∀ n (σ : E.obj n), α.act n σ ≫ f = f ≫ α'.act n (θ.app n σ)) :
    Nonempty (Homotopy ((((chainAlgebra.{v, u} R).map θ).hom ⊗ₘ f) ≫ e') (e ≫ f)) := by
  obtain ⟨φ, hφ, ⟨he⟩⟩ := h
  obtain ⟨φ', hφ', ⟨he'⟩⟩ := h'
  refine _root_.BlobAction.nonempty_homotopy_action_naturality α.total α'.total φ φ' _
    (mapTotal ((Functor.const _).map f)) f (Homotopy.ofEq ?_) (Homotopy.ofEq ?_) he he'
  · exact (α.total_naturality α' θ ((Functor.const _).map f) H).symm
  · rw [hφ, hφ']
    exact (pointIncl_mapTotal _ ((Functor.const _).map f)).symm

end StrictAction

end FurtherProofs.BlobAction

end
