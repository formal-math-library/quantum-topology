/-
Tangent vectors with given coordinates in a parallelization.
-/
import Canon.Lemmas.Skein.FrameSign.Band
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The tangent vectors of a parallelized 3-manifold

A parallelization `τ` of a 3-manifold in the proofs (`Skein.FrameSign.IsParallelization`) gives
each tangent vector its coordinates in `ℝ³`. Here a tangent vector is recovered from its base point
and its coordinates, continuously.

## Main results

* `Published2.Links.FrameSign.equivAt`: the tangent space at a point in coordinates.
* `Published2.Links.FrameSign.continuous_mk`: vectors with continuous base points and coordinates
  form a continuous family.
-/

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff Topology

namespace Published2.Links.FrameSign

open Skein.FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {τ : TangentBundle I M → Fin 3 → ℝ}

/-- The coordinates of the tangent vectors at a point, as a linear map. -/
def linearAt (hτ : IsParallelization I τ) (x : M) : TangentSpace I x →ₗ[ℝ] Fin 3 → ℝ where
  toFun v := τ ⟨x, v⟩
  map_add' := hτ.map_add x
  map_smul' := hτ.map_smul x

theorem injective_linearAt (hτ : IsParallelization I τ) (x : M) :
    Function.Injective (linearAt hτ x) :=
  (injective_iff_map_eq_zero _).2 (hτ.injective x)

/-- The tangent space of a parallelized 3-manifold at a point, in coordinates. -/
def equivAt (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E) (x : M) :
    TangentSpace I x ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  have : FiniteDimensional ℝ (TangentSpace I x) :=
    FiniteDimensional.of_finrank_pos (V := E) (h ▸ three_pos)
  LinearEquiv.ofInjectiveOfFinrankEq (linearAt hτ x) (injective_linearAt hτ x) (by
    rw [finrank_fin_fun]
    exact h.symm)

theorem equivAt_apply (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E) (x : M)
    (v : TangentSpace I x) : equivAt hτ h x v = τ ⟨x, v⟩ := rfl

/-- **Tangent vectors with continuous base points and continuous coordinates** form a continuous
family. -/
theorem continuous_mk (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E) {Y : Type*}
    [TopologicalSpace Y] {x : Y → M} (hx : Continuous x) {w : Y → Fin 3 → ℝ} (hw : Continuous w) :
    Continuous fun y => (⟨x y, (equivAt hτ h (x y)).symm (w y)⟩ : TangentBundle I M) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (h ▸ three_pos)
  refine continuous_iff_continuousAt.2 fun y₀ => (FiberBundle.continuousAt_totalSpace E _).2
    ⟨hx.continuousAt, ?_⟩
  set e := trivializationAt E (TangentSpace I : M → Type _) (x y₀) with he
  have hy₀ : x y₀ ∈ e.baseSet := mem_baseSet_trivializationAt E _ _
  -- the coordinates of the vectors with given coordinates in the trivialization
  let A (z : M) : E →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap (linearAt hτ z ∘ₗ e.symmₗ ℝ z)
  have hA : ContinuousOn A e.baseSet := continuousOn_clm_apply.2 fun c => by
    refine (hτ.continuous.comp_continuousOn (e.continuousOn_symm.comp (f := fun z => (z, c))
      (by fun_prop) fun z hz => ⟨hz, mem_univ _⟩)).congr fun z hz => ?_
    exact congrArg (fun v => τ ⟨z, v⟩) (e.symmₗ_apply hz c)
  have hinv : ∀ z ∈ e.baseSet, ∃ B : E ≃L[ℝ] (Fin 3 → ℝ), (B : E →L[ℝ] (Fin 3 → ℝ)) = A z ∧
      ∀ w, B.symm w = (e ⟨z, (equivAt hτ h z).symm w⟩).2 := fun z hz =>
    ⟨((e.linearEquivAt ℝ z hz).symm.trans (equivAt hτ h z)).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun c => congrArg (fun v => τ ⟨z, v⟩) (e.symmₗ_apply hz c).symm,
      fun w => rfl⟩
  have h1 : ContinuousAt (fun y => (A (x y)).inverse (w y)) y₀ := by
    obtain ⟨B, hB, -⟩ := hinv _ hy₀
    have h2 : ContinuousAt ContinuousLinearMap.inverse (A (x y₀)) :=
      hB ▸ (contDiffAt_map_inverse (n := 0) B).continuousAt
    have h3 : ContinuousAt (A ∘ x) y₀ :=
      (hA.continuousAt (e.open_baseSet.mem_nhds hy₀)).comp hx.continuousAt
    exact (h2.comp (f := A ∘ x) h3).clm_apply hw.continuousAt
  refine h1.congr ?_
  filter_upwards [hx.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hy₀)] with y hy
  obtain ⟨B, hB, hBw⟩ := hinv _ hy
  rw [← hB, ContinuousLinearMap.inverse_equiv]
  exact hBw (w y)

end Published2.Links.FrameSign
