/-
A compact Riemann surface with marked points as a pointed curve on an unmarked surface.
-/
import Canon.Lemmas.ConformalBlock.Propagation.Reindex
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Existence
import Canon.Lemmas.FurtherProofs.StackVerlinde.Bridge.RealSurface

/-!
# Pointed Riemann surfaces as pointed curves

A compact connected Riemann surface with marked points and coordinates is a pointed curve on its
closed oriented surface without marked points, with the same conformal blocks.

## Main definitions

* `StackVerlinde.Bridge.unmarkedSurface S`: the surface without marked points.
* `StackVerlinde.Bridge.pointedCurve P`: the pointed curve.

## Main results

* `StackVerlinde.Bridge.nonempty_pointedCurve_equiv`: the conformal blocks agree.
-/

open BordismB FarTopology.ConformalBlocks CFT LieAlgebra

noncomputable section

namespace StackVerlinde.Bridge

variable (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]

/-- The closed oriented surface of a compact Riemann surface, without marked points. -/
def unmarkedSurface : MarkedSurface where
  surface := realSurface S
  points := ∅
  ray p := (Finset.notMem_empty _ p.2).elim
  lagrangian := (CurveGlueing.exists_isCupLagrangian (realSurface S)).choose
  isIntegralLagrangian := (CurveGlueing.exists_isCupLagrangian (realSurface S)).choose_spec

instance : IsEmpty (unmarkedSurface S).points :=
  ⟨fun p => Finset.notMem_empty _ p.2⟩

variable {S} [ConnectedSpace S] {m : ℕ} [NeZero m]

/-- A Riemann surface with marked points as a pointed curve. -/
def pointedCurve (P : InsertionData S (Fin m)) : PointedCurve (unmarkedSurface S) m where
  complexStructure := complexStructure S
  insertion := P.reindex (Equiv.emptySum (unmarkedSurface S).points (Fin m))
  point_inl p := isEmptyElim p
  exists_point_mem x := ⟨Sum.inr 0, Set.eq_univ_iff_forall.1
    (PreconnectedSpace.connectedComponent_eq_univ (X := S) x) _⟩
  coord_ray p := isEmptyElim p

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {H : Fin m → Type*}
  [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]

open scoped Classical in
/-- **The conformal blocks** are those of the pointed curve. -/
theorem nonempty_pointedCurve_equiv (P : InsertionData S (Fin m))
    (ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i)) :
    Nonempty ((conformalRelations (pointedCurve P).insertion fun k =>
      ρ (Equiv.emptySum (unmarkedSurface S).points (Fin m) k)).dualAnnihilator ≃ₗ[ℂ]
        conformalBlocks P ρ) :=
  ⟨(exists_conformalBlocks_equiv_reindex ρ _ P).choose⟩

end StackVerlinde.Bridge
