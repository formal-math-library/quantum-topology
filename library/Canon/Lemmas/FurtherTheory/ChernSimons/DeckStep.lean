/-
The step of the four tori as an isomorphism of fields.
-/
import Canon.ChernSimons.Classical.Field
import Canon.Lemmas.ChernSimons.FiniteLevel.Slab
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# The step of the four tori as an isomorphism of fields

The bundle of four tori over the two-torus, with its flat connection, is a field on a surface, and
the step to the next torus is an automorphism of this field over the identity of the surface.

## Main definitions

* `FurtherTheory.DeckStep.slabField`
* `FurtherTheory.DeckStep.deckIso`, `FurtherTheory.DeckStep.deckBackIso`: the step and its inverse.
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff
open ChernSimons ChernSimons.FiniteLevel

noncomputable section

namespace FurtherTheory.DeckStep

attribute [local instance] FiniteLevel.charts FiniteLevel.lieGroup FiniteLevel.cyclicCharts
  FiniteLevel.isManifold_cyclic

/-- The four tori over the two-torus as a field on a surface. -/
@[reducible] def slabField : SurfaceField (𝓡 0) Gauge where
  surface := ⟨FlatTorus 2, FlatTorus.orientation 2⟩
  EQ := EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 2)
  HQ := ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 2))
  IQ := (𝓡 0).prod (𝓡 2)
  bundle := slab
  isSmooth := isSmooth_slab
  connection := 0
  isConnection := isConnection_slab

/-- The step to the next torus, over the identity of the surface. -/
@[reducible] def deckIso : slabField.Iso slabField where
  base := Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞
  preserves := Orientation.Preserves.id _
  map := deck
  mem_connectionMaps := ⟨contMDiff_deck, fun g q => deck_smul (op g) q,
    fun _ => ContinuousLinearMap.ext fun _ =>
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
  proj_map _ := rfl

/-- The step back, the inverse of the step. -/
@[reducible] def deckBackIso : slabField.Iso slabField where
  base := Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞
  preserves := Orientation.Preserves.id _
  map p := .of (p.pair.1 + -1, p.pair.2)
  mem_connectionMaps := ⟨(contMDiff_of_discreteTopology (f := fun n : ZMod 4 => n + -1)).prodMap
      (contMDiff_id : ContMDiff (𝓡 2) (𝓡 2) ∞ (id : FlatTorus 2 → FlatTorus 2)),
    fun _ _ => congrArg SlabTotal.of (Prod.ext (add_assoc _ _ _) rfl),
    fun _ => ContinuousLinearMap.ext fun _ =>
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
  proj_map _ := rfl

end FurtherTheory.DeckStep

end
