/-
Spaces that are smooth manifolds because enough functions are smooth in their charts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.CommonParts
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Atlases from functions

Let a space be covered by charts to `ℝᵏ`, and let functions on the space be smooth in all charts.
If the derivatives of these functions vanish together in no direction, then the changes of the
charts are smooth, so the space is a smooth manifold.

## Main results

* `Manifold.contDiffAt_of_functions`: a continuous map is smooth if enough functions of it are.
* `Manifold.exists_isManifold_of_functions`: **the atlas**.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- **A continuous map is smooth if enough functions of it are**: if smooth functions, whose
derivatives vanish together in no direction, are smooth along the map. -/
theorem contDiffAt_of_functions {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ∞ω} (hn : n ≠ 0)
    {ι : Type*} {g : ι → E → ℝ} {τ : W → E} {s : W} (hτ : ContinuousAt τ s)
    (hg : ∀ i, ContDiffAt ℝ n (g i) (τ s)) (h0 : ∀ c, (∀ i, fderiv ℝ (g i) (τ s) c = 0) → c = 0)
    (h : ∀ i, ContDiffAt ℝ n (fun u => g i (τ u)) s) : ContDiffAt ℝ n τ s := by
  obtain ⟨J, a, ha⟩ := FurtherProofs.InstantonKnot.exists_sum_smul_eq h0
  let Q (x : E) : E := ∑ i ∈ J, g i x • a i
  have h1 : ContDiffAt ℝ n (fun u => Q (τ u)) s := .sum fun i _ => (h i).smul contDiffAt_const
  have h2 : ContDiffAt ℝ n Q (τ s) := .sum fun i _ => (hg i).smul contDiffAt_const
  have h3 : HasFDerivAt Q (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) (τ s) := by
    have h4 : HasFDerivAt Q (∑ i ∈ J, (fderiv ℝ (g i) (τ s)).smulRight (a i)) (τ s) :=
      .fun_sum fun i _ => ((hg i).differentiableAt hn).hasFDerivAt.smul_const _
    convert h4
    ext c
    simp [ha]
  have := FiniteDimensional.complete ℝ E
  refine ((h2.to_localInverse h3 hn).comp s h1).congr_of_eventuallyEq ?_
  filter_upwards [hτ ((h2.toOpenPartialHomeomorph Q h3 hn).open_source.mem_nhds
    (h2.mem_toOpenPartialHomeomorph_source h3 hn))] with u hu
  exact ((h2.toOpenPartialHomeomorph Q h3 hn).left_inv hu).symm

variable {k : ℕ} {X : Type*} [TopologicalSpace X] {ι : Type*} {f : ι → X → ℝ}
  {V : X → Set (EuclideanSpace ℝ (Fin k))} {c : X → EuclideanSpace ℝ (Fin k) → X}

/-- **A space with charts is a smooth manifold if enough functions are smooth in the charts.**  For
each point `x` let `c x` be an open embedding of the open set `V x` of `ℝᵏ`, which takes the value
`x`.  Let functions be smooth along all `c x`, and let their derivatives vanish together in no
direction.  Then the space is a manifold with these charts. -/
theorem exists_isManifold_of_functions (hV : ∀ x, IsOpen (V x))
    (hc : ∀ x, IsOpenEmbedding ((V x).domRestrict (c x))) (hx : ∀ x, ∃ s ∈ V x, c x s = x)
    (hf : ∀ x i, ∀ s ∈ V x, ContDiffAt ℝ ∞ (fun s => f i (c x s)) s)
    (h0 : ∀ x, ∀ s ∈ V x, ∀ v, (∀ i, fderiv ℝ (fun s => f i (c x s)) s v = 0) → v = 0) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin k)) X, IsManifold (𝓡 k) ∞ X ∧ ∀ x,
      (extChartAt (𝓡 k) x).target = V x ∧ EqOn (extChartAt (𝓡 k) x).symm (c x) (V x) := by
  have hi x : InjOn (c x) (V x) := injOn_iff_injective.2 (hc x).injective
  let e x : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k)) X :=
    .ofContinuousOpenRestrict ((hi x).toPartialEquiv (c x) (V x))
      (continuousOn_iff_continuous_domRestrict.2 (hc x).continuous) (hc x).isOpenMap (hV x)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin k)) X :=
    { atlas := range fun x => (e x).symm
      chartAt := fun x => (e x).symm
      mem_chart_source := fun x => by
        obtain ⟨s, hs, h⟩ := hx x
        exact ⟨s, hs, h⟩
      chart_mem_atlas := mem_range_self }
  refine ⟨inferInstance, isManifold_of_contDiffOn _ _ _ ?_, fun x => ⟨?_, fun s hs => rfl⟩⟩
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id, range_id, inter_univ]
    intro s hs
    refine ContDiffAt.contDiffWithinAt ?_
    have h1 : s ∈ V x := hs.1
    have h2 : ((e x).symm.symm ≫ₕ (e y).symm) s ∈ V y := (e y).map_target hs.2
    refine contDiffAt_of_functions (by simp) (g := fun i s => f i (c y s))
      (((e x).symm.symm ≫ₕ (e y).symm).continuousAt hs) (fun i => hf y i _ h2) (h0 y _ h2)
      fun i => (hf x i s h1).congr_of_eventuallyEq ?_
    filter_upwards [((e x).symm.symm ≫ₕ (e y).symm).open_source.mem_nhds hs] with u hu
    exact congrArg (f i) ((e y).right_inv hu.2)
  · simp only [extChartAt, mfld_simps]
    rfl

end Manifold
