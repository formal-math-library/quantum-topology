/-
Derivatives of functions on a product part in the coordinates of the factors.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.LiftedPaths
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.PointChart
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Layer

/-!
# Derivatives in a slice

## Main results

* `FurtherProofs.PropertyP.IsProductPart.hasDerivAt_frameDifferential`: the derivative along a
  curve.
* `FurtherProofs.PropertyP.IsFramedNeck.hasVelocityAt_smul_up`: curves in the upper sheet.
-/

open scoped Quaternion Matrix
open Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Velocity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative of a function along a curve. -/
theorem HasVelocityAt.hasDerivAt_frameDifferential {p : ℝ → M} {ξ : ℍ[ℝ]} {s : ℝ}
    (h : HasVelocityAt e p (Quaternion.linearIsometryEquivTuple ξ).ofLp s) {f : M → V}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f (p s)) :
    HasDerivAt (fun r => f (p r)) (frameDifferential e f (p s) ξ) s := by
  obtain ⟨D, hD, hD1⟩ : ∃ D : ℝ →L[ℝ] V, HasFDerivAt (fun r => f (p r)) D s ∧
      D 1 = frameDifferential e f (p s) ξ := by
    refine ⟨_, (hf.hasMFDerivAt.comp s h).hasFDerivAt, ?_⟩
    refine (congrArg (mfderiv I 𝓘(ℝ, V) f (p s)) (one_smul ℝ _)).trans ?_
    rw [frameDifferential_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  exact hD1 ▸ hD.hasDerivAt

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {S : Set ℝ}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- The derivative of a function on a product part, along a curve. -/
theorem IsProductPart.hasDerivAt_frameDifferential (h : IsProductPart G f e S τ R j) {t : ℝ}
    (ht : t ∈ S) {c : ℝ → N} {y : N} (hcy : c 0 = y) {ξ : ℍ[ℝ]} {u : Fin 4 → ℝ}
    (hu : R y *ᵥ (Quaternion.linearIsometryEquivTuple ξ).ofLp = u)
    (hc : HasVelocityAt f c (fun i => u i.succ) 0)
    {F : M → V} (hF : MDifferentiableAt I 𝓘(ℝ, V) F (j (t, y))) :
    HasDerivAt (fun r : ℝ => F (j (t + r * u 0, c r))) (frameDifferential e F (j (t, y)) ξ) 0 := by
  subst hcy
  have h1 : HasDerivAt (fun r : ℝ => t + r * u 0) (u 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add t
  have h0 : t + 0 * u 0 = t := by rw [zero_mul, add_zero]
  have h2 := h.hasVelocityAt (by rwa [h0]) h1 hc
  have h3 : (fun k => u 0 * R (c 0) 0 k + ∑ i : Fin 3, u i.succ * R (c 0) i.succ k) =
      (Quaternion.linearIsometryEquivTuple ξ).ofLp := by
    funext k
    rw [← Fin.sum_univ_succ fun i => u i * R (c 0) i k, ← hu]
    have h4 : (R (c 0))ᵀ * R (c 0) = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem (c 0))).1
    refine (congrFun (Matrix.mulVec_transpose (R (c 0)) (R (c 0) *ᵥ _)) k).symm.trans ?_
    rw [Matrix.mulVec_mulVec, h4, Matrix.one_mulVec]
  rw [h3] at h2
  have h4 := h2.hasDerivAt_frameDifferential (f := F) (by rwa [h0])
  rwa [h0] at h4

end Velocity

section Neck

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {G : Type*} [Group G] [MulAction G N] {e : Fin 3 → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]}
  {d d' : Fin 3 → G} {up low : ℝ × ℂ → N}

/-- Curves in the upper sheet. -/
theorem IsFramedNeck.hasVelocityAt_smul_up (hN : IsFramedNeck I e q d d' up low) (g : G)
    {x : ℝ × ℂ} (hx : x.2 ∈ widePlane) (u : Fin 3 → ℝ) :
    HasVelocityAt e (fun r : ℝ => g • up (x + r • ∑ i, u i • sheetBasis i)) u 0 := by
  have h0 : x + (0 : ℝ) • ∑ i, u i • sheetBasis i = x := by rw [zero_smul, add_zero]
  have h1 : HasFDerivAt (fun r : ℝ => x + r • ∑ i, u i • sheetBasis i)
      (ContinuousLinearMap.toSpanSingleton ℝ (∑ i, u i • sheetBasis i)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const
      (∑ i, u i • sheetBasis i)).const_add x).hasFDerivAt
  have h2 := hN.isSheet_up.isLocalDiffeomorphAt x (widePlane_subset hx)
  have h3 := (h2.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 := ((hN.isTwist.contMDiff_smul g).mdifferentiable (by simp) (up x)).hasMFDerivAt
  have h5 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) I (fun x => g • up x) x
      ((mfderiv I I (fun y : N => g • y) (up x)).comp (mfderiv 𝓘(ℝ, ℝ × ℂ) I up x)) := h4.comp x h3
  have h6 : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun r : ℝ => g • up (x + r • ∑ i, u i • sheetBasis i)) 0
      (((mfderiv I I (fun y : N => g • y) (up x)).comp (mfderiv 𝓘(ℝ, ℝ × ℂ) I up x)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (∑ i, u i • sheetBasis i))) := by
    refine HasMFDerivAt.comp (g := fun x => g • up x) (0 : ℝ) ?_ h1.hasMFDerivAt
    rw [h0]
    exact h5
  refine h6.congr_mfderiv ?_
  let D : ℝ × ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℂ) I up x
  let D' : E →L[ℝ] E := mfderiv I I (fun y : N => g • y) (up x)
  have h7 : ∀ i, D' (D (sheetBasis i)) = e i (g • up x) := fun i =>
    (congrArg D' (hN.mfderiv_eq i x hx)).trans (hN.isTwist.mfderiv_smul g i (up x))
  have h8 : D' (D (∑ i, u i • sheetBasis i)) = (∑ i, u i • e i (g • up x) : E) := by
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, map_smul]
      exact congrArg (u i • ·) (h7 i)
  refine ContinuousLinearMap.ext_ring ?_
  refine (congrArg (fun v => D' (D v)) (one_smul ℝ _)).trans (h8.trans ?_)
  refine Eq.trans ?_ (one_smul ℝ _).symm
  exact congrArg (fun y => (∑ i, u i • (e i (g • up y) : E) : E)) h0.symm

end Neck

end FurtherProofs.PropertyP
