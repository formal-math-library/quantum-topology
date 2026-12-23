import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.InfinityCat.Proofs.UniversalAlongTransports
import Canon.DerivedGeometry.SimplicialQCoh

/-!
# Slices of a prestack under a simplicial point

A left fibration of prestacks is one on simplicial points.  Every edge of the simplicial points of a
prestack comes from a prestack over it in which the point at the start is initial.

## Main results

* `FurtherTheorems.PerfectTransforms.leftFibrations_simplicialPointsMap`
* `FurtherTheorems.PerfectTransforms.exists_slice_edge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.MarkedPair DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace FurtherTheorems.PerfectTransforms

variable {k : Type u} [CommRing k] {V T : Prestack k}

/-- Simplicial points of `V` are simplicial points of `T` with a lift of the point. -/
theorem isPullback_simplicialPointsMap (g : V ⟶ T) :
    IsPullback ((simplicialPointsOf V).ι ≫ fst _ _) (simplicialPointsMap g) (Hom.points g)
      ((simplicialPointsOf T).ι ≫ fst _ _) := by
  refine IsPullback.of_bot ?_ ?_ (isPullback_fibreProduct T.proj
    (animatedAlgebras.ofSimplicialAlgebraFunctor k))
  · change IsPullback _ (Prestack.simplicialPointsMap g ≫ simplicialPointsOf.algebra T) _ _
    rw [simplicialPointsMap_algebra, Hom.points_proj]
    exact isPullback_fibreProduct V.proj (animatedAlgebras.ofSimplicialAlgebraFunctor k)
  · rw [Prestack.simplicialPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc,
      whiskerRight_fst]

/-- A left fibration on points is one on simplicial points. -/
theorem leftFibrations_simplicialPointsMap (g : V ⟶ T)
    (hg : SSet.leftFibrations (Hom.points g)) : SSet.leftFibrations (simplicialPointsMap g) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp)
    (isPullback_simplicialPointsMap g) hg

/-- Every edge of simplicial points comes from a prestack in which its start is initial. -/
theorem exists_slice_edge (T : Prestack k)
    (d : (Δ[1] : SSet.{u + 1}) ⟶ simplicialPointsOf T) :
    ∃ (V : Prestack k) (τ : V ⟶ T) (d' : (Δ[1] : SSet.{u + 1}) ⟶ simplicialPointsOf V),
      d' ≫ simplicialPointsMap τ = d ∧
        IsStronglyInitial (d'.app _ (stdSimplex.obj₀Equiv.symm 0)).1.1 := by
  let x := d.app _ (stdSimplex.obj₀Equiv.symm 0)
  let τ := pointSlice.toBase T x.1.1
  let x₀ : (simplicialPointsOf (pointSlice T x.1.1) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(pointSlice.identityPoint T x.1.1, x.1.2),
      (congrArg (T.proj.app _) (pointSlice.toBase_identityPoint T x.1.1)).trans x.2⟩
  have hx : (simplicialPointsMap τ).app _ x₀ = x :=
    Subtype.ext (Prod.ext (pointSlice.toBase_identityPoint T x.1.1) rfl)
  have := leftAnodyne_edgeStart _
    (leftFibrations_simplicialPointsMap τ (pointSlice.leftFibrations_points T x.1.1))
  have sq : CommSq (SSet.const x₀) edgeStart (Prestack.simplicialPointsMap τ) d := ⟨by
    rw [const_comp, const_comp, hx]⟩
  have h₀ := congrArg SSet.yonedaEquiv sq.fac_left
  rw [const_comp, yonedaEquiv_const, yonedaEquiv_const] at h₀
  have := pointSlice.quasicategory_base T
  refine ⟨_, τ, sq.lift, sq.fac_right, ?_⟩
  rw [h₀]
  exact HomInitial.isStronglyInitial_identity x.1.1

end FurtherTheorems.PerfectTransforms

end
