/-
The Walker–Wang ground space and the skein module of the manifold without points.
-/
import Canon.LatticeConjectures.PlaquetteCurves.CellulatedSpace
import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.Skein.RibbonSkein.Instance
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The case without darts

When the map has no darts it has no vertices, edges or curves, the cellulated space has no
points, there is one configuration, and both the ground space and the skein module are lines.

## Main results

* `LatticeConjectures.PlaquetteCurves.isEmpty_cellulatedSpace`: without darts there is no point.
* `LatticeConjectures.PlaquetteCurves.nonempty_groundSpace_equiv_skeinModule_of_isEmpty`: the
  ground space is the skein module when there are no darts.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB
open scoped Manifold ContDiff

namespace LatticeConjectures.PlaquetteCurves

universe u v w

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P : Type*}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Without darts the cellulated space has no point. -/
theorem isEmpty_cellulatedSpace [IsEmpty D] (L : PlaquetteCurves Γ P) :
    IsEmpty L.cellulatedSpace :=
  ⟨fun y => by
    obtain ⟨a⟩ := y
    exact isEmptyElim a.1.1.1.1⟩

variable {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The ground space is the skein module when there are no darts**: both are lines. -/
theorem nonempty_groundSpace_equiv_skeinModule_of_isEmpty [IsEmpty D] (T : FusionTheory M)
    (B : T.Braiding) (L : PlaquetteCurves Γ P)
    (b : {dir : E → D // Γ.IsBranching dir}) (θ : 𝟭 C ≅ 𝟭 C)
    {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (h : Y ≃ₜ L.cellulatedSpace) (o : Manifold.Orientation (𝓡 3) Y) :
    Nonempty (L.groundSpace T B b ≃ₗ[ℂ] RibbonSkein.skeinModule ℂ θ o) := by
  have : IsEmpty E := Γ.edge_surjective.isEmpty
  have : IsEmpty V := Γ.vert_surjective.isEmpty
  have : IsEmpty P := ⟨fun p => isEmptyElim (L.start p).1⟩
  have := L.isEmpty_cellulatedSpace
  have : IsEmpty Y := h.toEquiv.isEmpty
  have htop : L.groundSpace T B b = ⊤ := by
    rw [groundSpace, iInf_of_empty, iInf_of_empty, inf_top_eq]
  exact ⟨(((LinearEquiv.ofTop _ htop).trans (WithLp.linearEquiv 2 ℂ _)).trans
    (LinearEquiv.funUnique ((x : E ⊕ V) → T.SiteBasis Γ x) ℂ ℂ)).trans
      (RibbonSkein.skeinModule.equivOfIsEmpty ℂ θ o).symm⟩

end LatticeConjectures.PlaquetteCurves
