/-
Links and surfaces without points.
-/
import Canon.Lasagna.Filling

/-!
# Links and surfaces without points

Every manifold holds a framed link without components and a surface without points.

## Main results

* `Lasagna.OrientedFramedLink.exists_tangents_eq_empty`: the link.
* `Lasagna.Surface.exists_carrier_eq_empty`: the surface.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (W : Type*) [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W]

/-- There is a framed link without components. -/
theorem OrientedFramedLink.exists_tangents_eq_empty :
    ∃ K : OrientedFramedLink I W, K.tangents = ∅ ∧ K.framing = ∅ :=
  ⟨⟨∅, ∅, 0,
    { toFun := Fin.elim0
      contMDiff' := fun i => i.elim0
      periodic' := fun i => i.elim0
      mfderiv_ne_zero' := fun i => i.elim0
      injective' := fun i => i.elim0 },
    Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    (Set.eq_empty_iff_forall_notMem.2 fun _ hv => hv.choose.elim0).symm,
    (Set.eq_empty_iff_forall_notMem.2 fun _ hv => hv.choose.elim0).symm⟩, rfl, rfl⟩

/-- There is a surface without points. -/
theorem Surface.exists_carrier_eq_empty :
    ∃ S : Surface I W, S.carrier = ∅ ∧ S.boundary = ∅ ∧ S.frames = ∅ ∧ S.normal = ∅ := by
  refine ⟨⟨∅, ∅, ∅, ∅, ?_⟩, rfl, rfl, rfl, rfl⟩
  let S₀ : Type := PEmpty.{1}
  let _ : TopologicalSpace S₀ := ⊥
  have : DiscreteTopology S₀ := ⟨rfl⟩
  let _ : ChartedSpace (EuclideanHalfSpace 2) S₀ := ChartedSpace.empty _ _
  refine ⟨S₀, inferInstance, inferInstance, inferInstance, inferInstance,
    IsManifold.empty _, ⟨isEmptyElim, isEmptyElim⟩, isEmptyElim, isEmptyElim,
    fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
    fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
    (Set.range_eq_empty _).symm, by simp [Set.eq_empty_of_isEmpty],
    (Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_).symm, (Set.range_eq_empty _).symm⟩
  obtain ⟨s, -⟩ := hp
  exact isEmptyElim s

end Lasagna

end
