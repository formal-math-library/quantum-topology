/-
Frames pulled back along local diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Frames pulled back along local diffeomorphisms

## Main results

* `FurtherProofs.PropertyP.isLocalFrameOn_mpullback`
* `FurtherProofs.PropertyP.mfderiv_eq_sum_of_comp`: differentials in a frame over another one.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function VectorField

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {φ : M → N} {κ : Type*} {e : κ → (y : N) → TangentSpace J y}

/-- The differential takes a pulled back field to the field. -/
theorem mfderiv_mpullback (hφ : IsLocalDiffeomorph I J ∞ φ) (v : (y : N) → TangentSpace J y)
    (x : M) : mfderiv I J φ x (mpullback I J φ v x) = v (φ x) := by
  rw [mpullback_apply]
  exact ContinuousLinearMap.IsInvertible.self_apply_inverse
    ⟨(hφ x).mfderivToContinuousLinearEquiv (by simp), rfl⟩ _

/-- **Differentials in a frame over another one.** -/
theorem mfderiv_eq_sum_of_comp [Fintype κ] {f : κ → (x : M) → TangentSpace I x}
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
    {K : ModelWithCorners ℝ E'' H''} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H'' Y]
    {F : Y → M} {y : Y} (hφ : IsLocalDiffeomorphAt I J ∞ φ (F y))
    (hf : ∀ k, mfderiv I J φ (F y) (f k (F y)) = e k (φ (F y)))
    (hF : MDifferentiableAt K I F y) {G : Y → N} (hG : φ ∘ F =ᶠ[𝓝 y] G) {w : TangentSpace K y}
    {c : κ → ℝ} (h : (mfderiv K J G y w : E') = ∑ k, c k • e k (φ (F y))) :
    mfderiv K I F y w = ∑ k, c k • f k (F y) := by
  refine (hφ.mfderivToContinuousLinearEquiv (by simp)).injective ?_
  refine (mfderiv_comp_apply y (hφ.contMDiffAt.mdifferentiableAt (by simp)) hF w).symm.trans ?_
  refine Eq.trans ?_ (map_sum (mfderiv I J φ (F y)) _ _).symm
  rw [hG.mfderiv_eq]
  exact h.trans (Finset.sum_congr rfl fun k _ => by rw [map_smul, hf])

/-- **The pulled back frame is a frame.** -/
theorem isLocalFrameOn_mpullback [CompleteSpace E] [IsManifold I ∞ M] [IsManifold J ∞ N]
    (hφ : IsLocalDiffeomorph I J ∞ φ) (he : IsLocalFrameOn J E' ∞ e univ) :
    IsLocalFrameOn I E ∞ (fun k => mpullback I J φ (e k)) univ := by
  have h1 : ∀ x, ∃ L : TangentSpace J (φ x) ≃ₗ[ℝ] TangentSpace I x,
      (fun k => mpullback I J φ (e k) x) = L ∘ fun k => e k (φ x) := fun x => by
    let L := ((hφ x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    exact ⟨L.symm, funext fun k => (LinearEquiv.eq_symm_apply L).2 (mfderiv_mpullback hφ (e k) x)⟩
  refine ⟨fun {x} _ => ?_, fun {x} _ => ?_, fun k => contMDiffOn_univ.2 ?_⟩
  · obtain ⟨L, hL⟩ := h1 x
    rw [hL]
    exact (he.linearIndependent (mem_univ (φ x))).map' L.toLinearMap L.ker
  · obtain ⟨L, hL⟩ := h1 x
    rw [hL, range_comp, ← LinearEquiv.coe_coe, ← Submodule.map_span,
      top_le_iff.1 (he.generating (mem_univ (φ x))), Submodule.map_top, L.range]
  · exact ContMDiff.mpullback_vectorField (contMDiffOn_univ.1 (he.contMDiffOn k)) hφ.contMDiff
      (fun x => ⟨(hφ x).mfderivToContinuousLinearEquiv (by simp), rfl⟩) le_rfl

end FurtherProofs.PropertyP
