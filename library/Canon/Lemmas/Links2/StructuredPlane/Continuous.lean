import Canon.Lemmas.TangleGeneral.IdempotentRange
import Canon.Topology.Grassmannian
import Mathlib.Topology.VectorBundle.Basic

/-!
# Continuous families of planes and of linear maps to a vector bundle

* `RealGrassmannian.continuous_starProjection_map`: the image of a plane under an injective linear
  map depends continuously on the plane.
* `Published2.continuous_linearMap_apply`: a family of linear maps from a fixed space to the fibres
  of a vector bundle is continuous, if it is so at each vector of a basis.
-/

open Bundle

/-- The orthogonal projection to the image of a plane under an injective linear map depends
continuously on the plane. -/
theorem RealGrassmannian.continuous_starProjection_map {d : ℕ} {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {f : V →ₗ[ℝ] W} (hf : Function.Injective f) :
    Continuous fun P : RealGrassmannian d V => (P.toSubmodule.map f).starProjection := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  let F (P : RealGrassmannian d V) : W →L[ℝ] W :=
    f.toContinuousLinearMap ∘L P.1 ∘L g.toContinuousLinearMap
  have hF (P : RealGrassmannian d V) : IsIdempotentElem (F P) := by
    ext w
    exact congrArg f ((congrArg P.1 congr($hg _)).trans congr($(P.2.1.isIdempotentElem) _))
  have hr (P : RealGrassmannian d V) : (F P).range = P.toSubmodule.map f := by
    ext w
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨f v, congrArg (fun u => f (P.1 u)) congr($hg v)⟩
  have hc : Continuous F :=
    continuous_const.clm_comp (continuous_subtype_val.clm_comp continuous_const)
  refine .congr (f := fun P => TangleGeneral.rangeStarProjection (F P)) ?_ fun P => ?_
  · exact continuous_iff_continuousAt.2 fun P => ContinuousAt.comp
      (TangleGeneral.contDiffAt_rangeStarProjection (hF P)).continuousAt hc.continuousAt
  · rw [TangleGeneral.rangeStarProjection_eq_starProjection (hF P)]
    congr 1
    exact hr P

namespace Published2

/-- Let `L z` be a linear map from a finite-dimensional space to the fibre at `b z` of a vector
bundle, for each `z` in a space `Z`. If `L z` depends continuously on `z` at the vectors of a basis,
then `L z (u z)` is continuous for every continuous `u`. -/
theorem continuous_linearMap_apply {ι B F V Z : Type*} {E : B → Type*} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
    (a : Module.Basis ι ℝ V) [TopologicalSpace Z] {b : Z → B} (hb : Continuous b)
    {L : ∀ z, V →ₗ[ℝ] E (b z)}
    (hL : ∀ i, Continuous fun z => (⟨b z, L z (a i)⟩ : TotalSpace F E)) {u : Z → V}
    (hu : Continuous u) : Continuous fun z => (⟨b z, L z (u z)⟩ : TotalSpace F E) := by
  have := Fintype.ofFinite ι
  have := a.finiteDimensional_of_finite
  refine continuous_iff_continuousAt.2 fun z₀ =>
    (FiberBundle.continuousAt_totalSpace F _).2 ⟨hb.continuousAt, ?_⟩
  let e := trivializationAt F E (b z₀)
  refine ContinuousAt.congr (f := fun z => ∑ i, a.coord i (u z) • (e ⟨b z, L z (a i)⟩).2) ?_ ?_
  · exact tendsto_finsetSum _ fun i _ =>
      ((a.coord i).continuous_of_finiteDimensional.comp hu).continuousAt.smul
        ((FiberBundle.continuousAt_totalSpace F _).1 (hL i).continuousAt).2
  · filter_upwards [hb.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F E _))] with z hz
    let T : V →ₗ[ℝ] F := (e.linearEquivAt ℝ (b z) hz).toLinearMap ∘ₗ L z
    change ∑ i, a.repr (u z) i • T (a i) = T (u z)
    conv_rhs => rw [← a.sum_repr (u z), map_sum]
    simp only [map_smul]

end Published2
