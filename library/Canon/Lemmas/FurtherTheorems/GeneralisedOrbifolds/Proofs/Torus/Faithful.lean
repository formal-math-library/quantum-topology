/-
In a solid torus and in a ball the second map of a pair determines the first.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.Categorical
import Canon.DefectTQFT.Proofs.RT.AnyUniverse.Theory
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.ReductionOneFour
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.ReductionTurned
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.OneSystem
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.PairFields
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Torus.Ball
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Torus.BallBound
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Torus.RingBound
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.ListEnds
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# The second map of a pair determines the first

A solid torus and a ball have at most as many independent pairs as there are maps of the second
theory.  If every map of the second theory belongs to a pair, it belongs to one pair only.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_faithful_solidTorus`: the solid torus.
* `FurtherTheorems.GeneralisedOrbifolds.exists_faithful_sphere`: the ball.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set Module
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold
open BordismB (ballClass capClass)
open scoped Manifold

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-- A subspace of a product that covers the second factor, of at most its dimension, is the graph of
a map. -/
theorem eq_zero_of_finrank_le {k A B : Type*} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [Module.Finite k A] [Module.Finite k B]
    {L : Submodule k (A × B)} (h : finrank k L ≤ finrank k B) (hL : ∀ z, ∃ y, (y, z) ∈ L) {y : A}
    (hy : (y, 0) ∈ L) : y = 0 := by
  let f : L →ₗ[k] B := LinearMap.snd k A B ∘ₗ L.subtype
  have hf : Function.Surjective f := fun z => (hL z).elim fun y hy => ⟨⟨_, hy⟩, rfl⟩
  have h0 : (⟨(y, 0), hy⟩ : L) = 0 :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (h.antisymm (LinearMap.finrank_le_finrank_of_surjective hf))).2 hf (by simp [f])
  exact congrArg (fun x : L => x.1.1) h0

/-- The triangles in the twice reversed order. -/
theorem range_toSingular_reversedEnd_reversedEnd {P : BordismB.ClosedOrientedManifold 2}
    (τ : OrderedTriangulation P) {W : Type*} (g : P.carrier → W) :
    range (fun r : (reversedEnd (reversedEnd τ)).toTriangulation.Simplex 2 => g ∘ r.toSingular) =
      range fun r : τ.toTriangulation.Simplex 2 => g ∘ r.toSingular := by
  have h (σ : OrderedTriangulation P) :
      range (fun r : (reversedEnd σ).toTriangulation.Simplex 2 => g ∘ r.toSingular) =
        (· ∘ stdSimplex.map Fin.rev) ''
          range fun r : σ.toTriangulation.Simplex 2 => g ∘ r.toSingular :=
    (range_toSingular_reversedEnd σ g).trans (range_comp (· ∘ stdSimplex.map Fin.rev)
      fun r : σ.toTriangulation.Simplex 2 => g ∘ r.toSingular)
  rw [h, h, image_image]
  refine (image_congr fun f _ => funext fun q => congrArg f ?_).trans (image_id _)
  refine (stdSimplex.map_comp_apply _ _ _).trans ?_
  rw [Fin.rev_involutive.comp_self, stdSimplex.map_id_apply]

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ) (hD : D.IsSimple)
  (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) (D.sqrtDim r))

include hθ hr hD

/-- **A bordism with few independent pairs**: the second map of a pair determines the first. -/
theorem eq_zero_of_finrank_strandPairs_le {M N : BordismB.ClosedOrientedManifold 2}
    {V : BordismB M N} {a : ColouredSurface D.CrossingObject M}
    {b : ColouredSurface D.CrossingObject N}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} (hor : T.IsOriented V.orientation)
    (hglue : T.IsGlued)
    (hF : freeFaces T = endFaces V (reversedEnd a.triangulation) (reversedEnd b.triangulation))
    (hle : finrank k (Submodule.span k
      (strandPairs (S := a.marked) (S' := b.marked) (V := V) Z Z' 0 T)) ≤
        finrank k (Z'.obj a.marked) * finrank k (Z'.obj b.marked))
    (hspan : ∀ z, ∃ y, (y, z) ∈ Submodule.span k (bordismPairs Z Z' (BordismB.Hom.mk V) a b)) {y}
    (hy : (y, 0) ∈ Submodule.span k (bordismPairs Z Z' (BordismB.Hom.mk V) a b)) : y = 0 := by
  obtain ⟨-, hθ', -, hr', -⟩ := exists_structure hθ hr hD
  have hsub := Submodule.span_le.2 (bordismPairs_subset_span hθ hr hD Z Z' V hor hglue hF)
  have := RT.finite_obj_of_isModular hθ hr Z (strandSurface D a.marked)
  have := RT.finite_obj_of_isModular hθ hr Z (strandSurface D b.marked)
  have := RT.finite_obj_of_isModular hθ' hr' Z' a.marked
  have := RT.finite_obj_of_isModular hθ' hr' Z' b.marked
  have := Module.Finite.equiv (ModuleCat.homLinearEquiv (S := k)
    (M := Z.obj (strandSurface D a.marked)) (N := Z.obj (strandSurface D b.marked))).symm
  have := Module.Finite.equiv (ModuleCat.homLinearEquiv (S := k) (M := Z'.obj a.marked)
    (N := Z'.obj b.marked)).symm
  refine eq_zero_of_finrank_le (hle.trans (le_of_eq ?_))
    (fun z => (hspan z).imp fun y h => hsub h) (hsub hy)
  exact (Module.finrank_linearMap k k (Z'.obj a.marked) (Z'.obj b.marked)).symm.trans
    (ModuleCat.homLinearEquiv (S := k)).finrank_eq.symm

omit hθ hr hD in
/-- The empty surface has no marked points. -/
theorem marks_marked_empty {X : Type u}
    (o : ColouredSurface X (𝟙_ (BordismB.ClosedOrientedManifold 2))) : o.marked.marks = ∅ :=
  eq_empty_of_forall_notMem fun p =>
    isEmptyElim (α := (BordismB.ClosedOrientedManifold.empty 2).carrier) p.pt

variable (o : ColouredSurface D.CrossingObject (𝟙_ (BordismB.ClosedOrientedManifold 2)))

/-- **In a solid torus the second map of a pair determines the first**, for one triangulation of the
boundary, from which it is a bordism. -/
theorem exists_faithful_solidTorus {T : BordismB.ClosedOrientedManifold 2}
    (e : BordismB.TorusCoordinates T)
    (he : T.orientation.Preserves (BordismB.circle.orientation.prod Surface.circleOrientation) e)
    (hspan : ∀ (c : ColouredSurface D.CrossingObject T) (z : Z'.obj c.marked ⟶ Z'.obj o.marked),
      ∃ y, (y, z) ∈ Submodule.span k
        (bordismPairs Z Z' (BordismB.Hom.mk (BordismB.solidTorus e he).reverse) c o)) :
    ∃ τ : LagrangianTriangulation T, ∀ c : ColouredSurface D.CrossingObject T,
      c.toLagrangianTriangulation = τ → ∀ y, (y, 0) ∈ Submodule.span k
        (bordismPairs Z Z' (BordismB.Hom.mk (BordismB.solidTorus e he).reverse) c o) → y = 0 := by
  have (c : ColouredSurface D.CrossingObject T) : ConnectedSpace c.marked.surface.carrier :=
    BordismB.connectedSpace_of_torusCoordinates e
  obtain ⟨-, hθ', -, hr', -⟩ := exists_structure hθ hr hD
  have := hθ'.1.1
  obtain ⟨τ, R, t, i, j, hglue, hor, hF, hR, hside⟩ :=
    exists_isRing_solidTorus (e := e) (he := he) (reversedEnd o.triangulation)
  obtain ⟨σ⟩ := nonempty_lagrangianTriangulation.{max u v} T
  refine ⟨⟨σ.lagrangian, σ.isLagrangian, reversedEnd τ⟩, fun ⟨c, x⟩ hc y => ?_⟩
  obtain rfl := hc
  refine eq_zero_of_finrank_strandPairs_le (V := (BordismB.solidTorus e he).reverse) hθ hr hD Z Z'
    hor hglue (hF.trans ?_) ?_ (hspan _)
  · exact congrArg (· ∪ _) (range_toSingular_reversedEnd_reversedEnd τ _).symm
  · rw [finrank_obj_marked_empty, mul_one]
    exact finrank_strandPairs_ring_le hθ hr hθ' hr'
      ⟨_, hasReduction_zeroOne _ _ (nonempty_decomposition_out k)⟩
      ⟨_, hasReduction_threeFour _ _ (nonempty_decomposition_out k)⟩
      (hasReduction_oneFour _ _ (nonempty_decomposition_out k)) hor hglue (N := 11) (by decide) hR
      hside (marks_marked_empty o) e.toHomeomorph

open BordismB.ClosedOrientedManifold (sphere)

/-- **In a ball the second map of a pair determines the first**, for one triangulation of the
sphere. -/
theorem exists_faithful_sphere
    (hball : ∀ (c : ColouredSurface D.CrossingObject (sphere 2))
      (z : Z'.obj o.marked ⟶ Z'.obj c.marked),
        ∃ y, (y, z) ∈ Submodule.span k (bordismPairs Z Z' ballClass o c))
    (hcap : ∀ (c : ColouredSurface D.CrossingObject (sphere 2))
      (z : Z'.obj c.marked ⟶ Z'.obj o.marked),
        ∃ y, (y, z) ∈ Submodule.span k (bordismPairs Z Z' capClass c o)) :
    ∃ τ, ∀ c : ColouredSurface D.CrossingObject (sphere 2), c.toLagrangianTriangulation = τ →
      (∀ y, (y, 0) ∈ Submodule.span k (bordismPairs Z Z' ballClass o c) → y = 0) ∧
        ∀ y, (y, 0) ∈ Submodule.span k (bordismPairs Z Z' capClass c o) → y = 0 := by
  have (c : ColouredSurface D.CrossingObject (sphere 2)) :
      ConnectedSpace c.marked.surface.carrier := Manifold.connectedSpace_sphere 2
  obtain ⟨-, hθ', -, hr', -⟩ := exists_structure hθ hr hD
  obtain ⟨V, R, hV, hglue, hor, hF, hcard, hR⟩ :=
    exists_one_tetrahedron (reversedEnd o.triangulation)
  obtain ⟨V', R', hV', hglue', hor', hF', hcard', hR'⟩ :=
    exists_one_tetrahedron_cap (reversedEnd o.triangulation)
  obtain ⟨σ⟩ := nonempty_lagrangianTriangulation.{max u v} (sphere 2)
  rw [← hV] at hball ⊢
  rw [← hV'] at hcap ⊢
  refine ⟨⟨σ.lagrangian, σ.isLagrangian, reversedEnd SphereModel.surface⟩, fun ⟨c, x⟩ hc => ?_⟩
  obtain rfl := hc
  refine ⟨fun y => eq_zero_of_finrank_strandPairs_le hθ hr hD Z Z' hor hglue (hF.trans ?_) ?_
    (hball _), fun y => eq_zero_of_finrank_strandPairs_le hθ hr hD Z Z' hor' hglue' (hF'.trans ?_)
      ?_ (hcap _)⟩
  · exact congrArg (_ ∪ ·) (range_toSingular_reversedEnd_reversedEnd SphereModel.surface _).symm
  · rw [finrank_obj_marked_empty, one_mul]
    exact finrank_strandPairs_ball_le hθ hr hθ' hr' hor hglue hR (c := ⟨0, by omega⟩)
      (fun t => Fin.ext (by omega)) (marks_marked_empty o) (Homeomorph.refl _)
  · exact congrArg (· ∪ _) (range_toSingular_reversedEnd_reversedEnd SphereModel.surface _).symm
  · rw [finrank_obj_marked_empty, mul_one]
    exact finrank_strandPairs_cap_le hθ hr hθ' hr' hor' hglue' hR' (c := ⟨0, by omega⟩)
      (fun t => Fin.ext (by omega)) (marks_marked_empty o) (Homeomorph.refl _)

end FurtherTheorems.GeneralisedOrbifolds

end
