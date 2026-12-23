/-
The boundary of a sutured manifold flattened across the bands.
-/
import Canon.Lemmas.Manifold.OntoComp
import Canon.Lemmas.Sutured.CollarLift
import Canon.Lemmas.Sutured.Profile

/-!
# Flattening the bands

The boundary of a sutured manifold is mapped to itself so that a band about each suture is pressed
to the suture along the collar lines.  A function after this map does not change across the bands,
and it is regular where the function is regular along the boundary and along the sutures.

## Main definitions

* `FurtherTheorems.ZeroSurgery.flattenPos`, `FurtherTheorems.ZeroSurgery.flatten`

## Main results

* `FurtherTheorems.ZeroSurgery.contMDiff_flatten`
* `FurtherTheorems.ZeroSurgery.mfderiv_comp_flatten_ne_zero`
-/

noncomputable section

open Set Filter Function Topology Real Sutured Sutured.SuturedManifold
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

/-- The motion of the line that presses `[-5/2, 5/2]` to zero and rests for `3 ≤ |t|`. -/
def flattenPos (t : ℝ) : ℝ := t * smoothTransition (t ^ 2 - 25 / 4)

theorem contDiff_flattenPos : ContDiff ℝ ∞ flattenPos :=
  contDiff_id.mul (smoothTransition.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const))

theorem flattenPos_of_le {t : ℝ} (ht : |t| ≤ 5 / 2) : flattenPos t = 0 := by
  rw [flattenPos, smoothTransition.zero_of_nonpos, mul_zero]
  nlinarith [sq_abs t, abs_nonneg t]

theorem flattenPos_of_ge {t : ℝ} (ht : 3 ≤ |t|) : flattenPos t = t := by
  rw [flattenPos, smoothTransition.one_of_one_le, mul_one]
  nlinarith [sq_abs t, abs_nonneg t]

private theorem deriv_flattenPos (t : ℝ) : deriv flattenPos t =
    smoothTransition (t ^ 2 - 25 / 4) + 2 * (deriv smoothTransition (t ^ 2 - 25 / 4) * t ^ 2) := by
  have hd := (hasDerivAt_id t).mul (((smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (t ^ 2 - 25 / 4)).hasDerivAt.comp t (((hasDerivAt_id t).pow 2).sub_const (25 / 4)))
  rw [show deriv flattenPos t = _ from hd.deriv]
  show 1 * smoothTransition (t ^ 2 - 25 / 4) +
    t * (deriv smoothTransition (t ^ 2 - 25 / 4) * ((2 : ℕ) * t ^ (2 - 1) * 1)) = _
  push_cast
  ring

theorem deriv_flattenPos_pos {t : ℝ} (ht : 5 / 2 < |t|) : 0 < deriv flattenPos t := by
  have h1 : 0 < smoothTransition (t ^ 2 - 25 / 4) := smoothTransition.pos_of_pos (by
    nlinarith [sq_abs t, abs_nonneg t])
  have h2 := mul_nonneg (smoothTransition.monotone.deriv_nonneg (x := t ^ 2 - 25 / 4)) (sq_nonneg t)
  rw [deriv_flattenPos]
  linarith

theorem monotone_flattenPos : Monotone flattenPos :=
  monotone_of_deriv_nonneg (contDiff_flattenPos.differentiable (by simp)) fun t => by
    have h1 := smoothTransition.nonneg (t ^ 2 - 25 / 4)
    have h2 := mul_nonneg (smoothTransition.monotone.deriv_nonneg (x := t ^ 2 - 25 / 4))
      (sq_nonneg t)
    rw [deriv_flattenPos]
    linarith

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- The boundary with the bands pressed to the sutures. -/
def flatten : (𝓡∂ 3).boundary M → (𝓡∂ 3).boundary M := γ.collarLift flattenPos

theorem flatten_apply (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ) :
    flatten γ (γ.collarToBoundary i (z, t)) = γ.collarToBoundary i (z, flattenPos t) :=
  γ.collarLift_apply _ i z t

theorem flatten_of_le (i : Fin γ.numAnnuli) (z : Circle) {t : ℝ} (ht : |t| ≤ 5 / 2) :
    flatten γ (γ.collarToBoundary i (z, t)) = γ.collarToBoundary i (z, 0) := by
  rw [flatten_apply, flattenPos_of_le ht]

/-- Away from the bands the boundary rests. -/
theorem flatten_eventuallyEq {y : (𝓡∂ 3).boundary M}
    (hy : ∀ i z t, |t| ≤ 3 → γ.collarToBoundary i (z, t) ≠ y) : flatten γ =ᶠ[𝓝 y] id := by
  have hmem : y ∈ (⋃ i, γ.collarToBoundary i '' (univ ×ˢ Icc (-3) 3))ᶜ := fun h => by
    obtain ⟨i, ⟨z, t⟩, ⟨-, ht⟩, hp⟩ := mem_iUnion.1 h
    exact hy i z t (abs_le.2 ht) hp
  filter_upwards [(γ.isClosed_collarPart 3).isOpen_compl.mem_nhds hmem] with q hq
  refine γ.collarLift_eq_self fun i z t h => flattenPos_of_ge ?_
  by_contra ht
  exact hq (mem_iUnion.2 ⟨i, (z, t), ⟨mem_univ _, abs_le.1 (not_le.1 ht).le⟩, h⟩)

theorem contMDiff_flatten : ContMDiff (𝓡 2) (𝓡 2) ∞ (flatten γ) := fun y => by
  by_cases hy : ∃ i z t, |t| ≤ 3 ∧ γ.collarToBoundary i (z, t) = y
  · obtain ⟨i, z, t, -, rfl⟩ := hy
    refine (γ.isLocalDiffeomorph_collarToBoundary i (z, t)).contMDiffAt_comp_iff.1 ?_
    exact (((γ.contMDiff_collarToBoundary i).comp (contMDiff_fst.prodMk
      (contDiff_flattenPos.contMDiff.comp contMDiff_snd))) (z, t)).congr_of_eventuallyEq
        (.of_forall fun p => flatten_apply γ i p.1 p.2)
  · push Not at hy
    exact contMDiffAt_id.congr_of_eventuallyEq (flatten_eventuallyEq γ hy)

variable {γ}

/-- **A function after the flattening is regular** where the function is regular along the boundary
and, on the sutures, along these. -/
theorem mfderiv_comp_flatten_ne_zero {F : (𝓡∂ 3).boundary M → ℝ}
    (hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ F) {y : (𝓡∂ 3).boundary M}
    (h : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) F (flatten γ y) ≠ 0)
    (hs : ∀ i z, γ.collarToBoundary i (z, 0) = flatten γ y →
      mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun w => F (γ.collarToBoundary i (w, 0))) z ≠ 0) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun u => F (flatten γ u)) y ≠ 0 := by
  have hm := contMDiff_flatten γ
  by_cases hy : ∃ i z t, |t| ≤ 3 ∧ γ.collarToBoundary i (z, t) = y
  · obtain ⟨i, z, t, -, rfl⟩ := hy
    have hc := γ.isLocalDiffeomorph_collarToBoundary i
    have hcs := γ.contMDiff_collarToBoundary i
    let K : Circle × ℝ → ℝ := fun p => F (γ.collarToBoundary i (p.1, flattenPos p.2))
    have hp : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        fun p : Circle × ℝ => (p.1, flattenPos p.2) :=
      contMDiff_fst.prodMk (contDiff_flattenPos.contMDiff.comp contMDiff_snd)
    have hK : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ K := hF.comp (hcs.comp hp)
    refine (Manifold.mfderiv_comp_eq_zero_iff ((hc (z, t)).mdifferentiableAt (by simp))
      ((hc (z, t)).mfderivToContinuousLinearEquiv (by simp)).surjective
      (((hF.comp hm) _).mdifferentiableAt (by simp)) (f' := K)
      (.of_forall fun p => congrArg F (flatten_apply γ i p.1 p.2))).not.1 ?_
    rcases le_or_gt |t| (5 / 2) with ht | ht
    · intro h0
      refine hs i z (flatten_of_le γ i z ht).symm ?_
      have hl : MDifferentiableAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun w : Circle => (w, t)) z :=
        mdifferentiableAt_id.prodMk mdifferentiableAt_const
      have h1 := mfderiv_comp z (g := K) (f := fun w : Circle => (w, t))
        ((hK _).mdifferentiableAt (by simp)) hl
      rw [h0, ContinuousLinearMap.zero_comp] at h1
      refine Eq.trans (Filter.EventuallyEq.mfderiv_eq (.of_forall fun w => ?_)) h1
      show _ = F (γ.collarToBoundary i (w, flattenPos t))
      rw [flattenPos_of_le ht]
    · have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) flattenPos t
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv flattenPos t)) :=
        ((contDiff_flattenPos.differentiable (by simp) t).hasDerivAt).hasFDerivAt.hasMFDerivAt
      have hd2 := HasMFDerivAt.prodMap (p := (z, t)) (hasMFDerivAt_id (I := 𝓡 1) z) hd
      have h2 := Manifold.mfderiv_comp_eq_zero_iff (I := (𝓡 1).prod 𝓘(ℝ, ℝ))
        (f := F ∘ γ.collarToBoundary i) (f' := K) hd2.mdifferentiableAt (by
          rw [hd2.mfderiv]
          rintro ⟨a, b⟩
          refine ⟨(a, (b : ℝ) / deriv flattenPos t), Prod.ext ?_ ?_⟩
          · exact congrArg (fun L : TangentSpace (𝓡 1) z →L[ℝ] TangentSpace (𝓡 1) z => L a)
              (mfderiv_id (I := 𝓡 1) (x := z))
          · exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L (b / deriv flattenPos t)) hd.mfderiv).trans
              (div_mul_cancel₀ (b : ℝ) (deriv_flattenPos_pos ht).ne'))
        (((hF.comp hcs) _).mdifferentiableAt (by simp)) (.of_forall fun p => rfl)
      refine h2.not.2 ?_
      refine (Manifold.mfderiv_comp_eq_zero_iff ((hc _).mdifferentiableAt (by simp))
        ((hc _).mfderivToContinuousLinearEquiv (by simp)).surjective
        ((hF _).mdifferentiableAt (by simp)) (.of_forall fun p => rfl)).not.2 ?_
      rwa [flatten_apply] at h
  · push Not at hy
    have he := flatten_eventuallyEq γ hy
    have he' : (fun u => F (flatten γ u)) =ᶠ[𝓝 y] F := he.fun_comp F
    rw [he'.mfderiv_eq]
    rwa [he.eq_of_nhds] at h

end FurtherTheorems.ZeroSurgery

end
