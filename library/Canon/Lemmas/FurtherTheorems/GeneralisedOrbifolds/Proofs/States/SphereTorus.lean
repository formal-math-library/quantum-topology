/-
The spaces of spheres and tori without points.
-/
import Canon.Homfly.GraphBasis.Proofs.Interface.PlainCobordism
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Pairs.Topology.Proofs.Fields
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Span.Proofs.Neck

/-!
# The spaces of the sphere and of a torus

A theory of a modular category gives the three-sphere a number other than zero.  So each piece of
the three-sphere has a vector other than zero.  Hence the space of the sphere is a line, and that of
a torus is not zero, whatever the Lagrangian.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_obj_ne_zero`: pieces of the three-sphere.
* `FurtherTheorems.GeneralisedOrbifolds.finrank_obj_sphere_eq_one`: the space of the sphere.
* `FurtherTheorems.GeneralisedOrbifolds.finrank_obj_torus_pos`: the space of a torus.
-/

open CategoryTheory MonoidalCategory DGGPR DefectTQFT
open AlgebraicTopology (singularCohomologyB)
open BordismB (ballClass capClass)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

/-- A torus has coordinates that preserve the orientation. -/
theorem exists_torusCoordinates_preserves {T : BordismB.ClosedOrientedManifold 2}
    (e : BordismB.TorusCoordinates T) : ∃ e : BordismB.TorusCoordinates T,
      T.orientation.Preserves (BordismB.circle.orientation.prod Surface.circleOrientation) e := by
  have := BordismB.connectedSpace_of_torusCoordinates e
  rcases Manifold.Orientation.preserves_or_neg_of_diffeomorph T.orientation
    (BordismB.circle.orientation.prod Surface.circleOrientation) e with h | h
  · exact ⟨e, h⟩
  · exact ⟨e.trans (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞),
      h.diffeomorph_trans (Manifold.Orientation.neg_preserves_iff.2
        (Manifold.Orientation.reverses_prod_swap_of_odd BordismB.circle.orientation
          Surface.circleOrientation (by simp)))⟩

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {r : k} (hθ : TensorCat.IsModular k θ) (hr : r ^ 2 = TensorCat.premodularDim k θ)
  (Z : RTTheory k θ r)

include hθ hr

/-- **The boundary of a piece of the three-sphere has a space other than zero.** -/
theorem exists_obj_ne_zero {E : BordismB.ExtendedSurface}
    {f : 𝟙_ (BordismB.ClosedOrientedManifold 2) ⟶ E.surface}
    {g : E.surface ⟶ 𝟙_ (BordismB.ClosedOrientedManifold 2)} (h : f ≫ g = ballClass ≫ capClass) :
    ∃ x : Z.obj (DecoratedSurface.ofExtended E), x ≠ 0 := by
  obtain ⟨V, rfl⟩ := BordismB.Hom.exists_rep f
  obtain ⟨W, rfl⟩ := BordismB.Hom.exists_rep g
  obtain ⟨j₁, j₂, hj⟩ :=
    BordismB.Hom.mk_comp_mk_eq_mk_iff.1 (h.trans BordismB.ballClass_comp_capClass)
  obtain ⟨β, hβ, -⟩ := E.isLagrangian
  let S : DecoratedSurface C := DecoratedSurface.ofExtended E
  let O : DecoratedSurface C := DecoratedSurface.empty
  let M : DecoratedCobordism O S := DecoratedCobordism.plain rfl rfl V 0
  let N : DecoratedCobordism S O := DecoratedCobordism.plain rfl rfl W 0
  let X : DecoratedCobordism O O := DecoratedCobordism.plain rfl rfl (BordismB.sphere 2)
    (0 + 0 - β.maslovIndexB (V.pushLagrangian O.lagrangian) E.lagrangian
      (W.pullLagrangian O.lagrangian))
  have hX : M.IsGluing N X := SkeinStructure.GraphBasis.isGluing_plain (A := O) (B := S) (T := O)
    rfl rfl rfl (W₁ := ⟨V, 0⟩) (W₂ := ⟨W, 0⟩) (X := ⟨BordismB.sphere 2, X.weight⟩)
    ⟨hj, β, hβ, rfl⟩
  refine ⟨fillingVector Z.map Z.unit M, fun h0 => closedValue_sphere_ne_zero hθ hr Z X.weight ?_⟩
  show Z.unit.inv.hom ((Z.unit.hom ≫ Z.map X).hom (1 : k)) = 0
  rw [show Z.map X = Z.map M ≫ Z.map N from Z.isGraphTQFT.1.map_comp M N X hX, ← Category.assoc]
  show Z.unit.inv.hom ((Z.map N).hom (fillingVector Z.map Z.unit M)) = 0
  rw [h0, map_zero, map_zero]

/-- **The space of the sphere is a line.** -/
theorem finrank_obj_sphere_eq_one
    {L : Submodule ℝ (singularCohomologyB ℝ (BordismB.ClosedOrientedManifold.sphere 2).carrier ℝ 1)}
    (hL : (BordismB.ClosedOrientedManifold.sphere 2).IsLagrangianB L) :
    Module.finrank k (Z.obj (DecoratedSurface.ofExtended
      ⟨BordismB.ClosedOrientedManifold.sphere 2, L, hL⟩)) = 1 := by
  have : Subsingleton (singularCohomologyB ℝ
      (BordismB.ClosedOrientedManifold.sphere 2).carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  obtain rfl : L = ⊥ := Subsingleton.elim _ _
  have := RT.finite_obj_of_isModular hθ hr Z
    (DecoratedSurface.ofExtended ⟨BordismB.ClosedOrientedManifold.sphere 2, ⊥, hL⟩)
  exact le_antisymm (finrank_obj_sphere_le_one hθ hr Z)
    (Module.finrank_pos_iff_exists_ne_zero.2 (exists_obj_ne_zero hθ hr Z (f := ballClass) rfl))

/-- **The space of a torus is not zero.** -/
theorem finrank_obj_torus_pos {E : BordismB.ExtendedSurface}
    (e : BordismB.TorusCoordinates E.surface) :
    0 < Module.finrank k (Z.obj (DecoratedSurface.ofExtended E)) := by
  obtain ⟨e, he⟩ := exists_torusCoordinates_preserves e
  have := RT.finite_obj_of_isModular hθ hr Z (DecoratedSurface.ofExtended E)
  exact Module.finrank_pos_iff_exists_ne_zero.2
    (exists_obj_ne_zero hθ hr Z (BordismB.exteriorClass_comp_solidClass e he))

end FurtherTheorems.GeneralisedOrbifolds
