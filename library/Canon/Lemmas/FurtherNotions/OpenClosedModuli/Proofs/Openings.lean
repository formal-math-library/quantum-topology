/-
Surfaces that turn intervals into circles and back, for cells and for families of surfaces at once.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.AnnuliUnion
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.AnnulusChains
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Annulus.Roof
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.OpenEnds
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.RoofUnions

/-!
# Openings of circles

An opening of a boundary type consists of annuli from intervals to its circles and of annuli from
these circles to intervals, for cells and for moduli spaces, whose composites come from one morphism
of the roof over both.

## Main definitions

* `FurtherNotions.OpenClosedModuli.RoofOpening`
* `FurtherNotions.OpenClosedModuli.RoofOpening.union`
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension ChainDGCategory
  DGSymmetricMonoidalCategory StatementNotions.OpenModuli
universe u
noncomputable section
namespace FurtherNotions.OpenClosedModuli
open CircleCap CircleCapping

/-- Surfaces that turn intervals into the incoming circles of `α`, and surfaces that turn these
circles into intervals, for the two open–closed categories, such that the composites come from one
morphism of the roof, up to a scalar. -/
structure RoofOpening (K : Type u) [Field K] [CharZero K] (d : ℤ) {L : Type u} (b : L)
    (α : OpenClosedBoundary L) where
  /-- The incoming intervals. -/
  source : OpenBoundary L
  /-- Those that become circles. -/
  rims : Set (Fin source.1.numOpen)
  /-- The cells from intervals to circles. -/
  cells : (⟨source.1⟩ : OpenClosed K d L) ⟶ ⟨α⟩
  isAnnuli : IsAnnuli b rims cells
  /-- The surfaces from intervals to circles. -/
  chain : (⟨source.1⟩ : OpenClosedChains K d L) ⟶ ⟨α⟩
  isAnnulusChain : IsAnnulusChain rims chain
  /-- The outgoing intervals. -/
  target : OpenBoundary L
  /-- Those that are new. -/
  targetRims : Set (Fin target.1.numOpen)
  /-- The cells from circles to intervals. -/
  capCells : (⟨α⟩ : OpenClosed K d L) ⟶ ⟨target.1⟩
  isCaps : IsCaps b targetRims α.numClosed capCells
  /-- The surfaces from circles to intervals. -/
  capChain : (⟨α⟩ : OpenClosedChains K d L) ⟶ ⟨target.1⟩
  isCapChain : IsCapChain targetRims capChain
  /-- The scalar. -/
  scalar : K
  scalar_ne_zero : scalar ≠ 0
  /-- The composite, over the roof. -/
  hom : roofObj K d source ⟶ roofObj K d target
  d_hom : ChainDGCategory.d _ _ hom = 0
  cells_comp : AreHomologous (R := K) (cellsOf hom) (cells ≫ capCells)
  chain_comp : AreHomologous (R := K) (chainsOf hom) ((scalar • chain) ≫ capChain)

namespace RoofOpening

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u} {b : L}
  {α α' : OpenClosedBoundary L} (O : RoofOpening K d b α) (O' : RoofOpening K d b α')

theorem cells_mem : closedDegZero _ O.cells :=
  ⟨O.isAnnuli.mem, O.isAnnuli.boundaryChain_eq_zero O.source.2⟩

theorem capCells_mem : O.capCells ∈ homDeg _ _ (-(α.numClosed * d)) := O.isCaps.mem

theorem d_capCells : ChainDGCategory.d _ _ O.capCells = 0 := O.isCaps.boundaryChain_eq_zero

theorem chain_mem : closedDegZero _ O.chain :=
  ⟨O.isAnnulusChain.mem, O.isAnnulusChain.boundary_eq_zero⟩

theorem smul_chain_mem : closedDegZero _ (O.scalar • O.chain) :=
  ⟨Submodule.smul_mem _ _ O.chain_mem.1, by rw [map_smul, O.chain_mem.2, smul_zero]⟩

theorem capChain_mem : O.capChain ∈ homDeg _ _ (-(α.numClosed * d)) := O.isCapChain.mem

theorem d_capChain : ChainDGCategory.d _ _ O.capChain = 0 := O.isCapChain.boundary_eq_zero

/-- Unions. -/
def union : RoofOpening K d b (α.union α') where
  source := O.source.union O'.source
  rims := unionRims O.rims O'.rims
  cells := unionCells O.cells O'.cells
  isAnnuli := O.isAnnuli.union O.source.2 O'.source.2 O'.isAnnuli
  chain := unionChains O.chain O'.chain
  isAnnulusChain := by
    have h := IsAnnulusChain.union O.isAnnulusChain O'.isAnnulusChain
    exact h
  target := O.target.union O'.target
  targetRims := unionRims O.targetRims O'.targetRims
  capCells := unionCells O.capCells O'.capCells
  isCaps := O.isCaps.union O'.isCaps
  capChain := unionChains O.capChain O'.capChain
  isCapChain := by
    have h := O.isCapChain.union O'.isCapChain
    exact h
  scalar := O.scalar * O'.scalar
  scalar_ne_zero := mul_ne_zero O.scalar_ne_zero O'.scalar_ne_zero
  hom := roofUnion O.hom O'.hom
  d_hom := d_roofUnion O.d_hom O'.d_hom
  cells_comp := by
    rw [cellsOf_roofUnion]
    exact O.cells_comp.tensorHom_comp O'.cells_comp (d_cellsOf O'.d_hom)
      O.cells_mem O.capCells_mem O.d_capCells
  chain_comp := by
    rw [chainsOf_roofUnion]
    exact areHomologous_unionChains O.chain_comp O'.chain_comp (d_chainsOf O'.d_hom)
      O.smul_chain_mem O.capChain_mem O.d_capChain

end RoofOpening

end FurtherNotions.OpenClosedModuli
