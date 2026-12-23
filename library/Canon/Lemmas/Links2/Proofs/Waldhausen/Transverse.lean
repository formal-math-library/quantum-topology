import Canon.Bridge.Proofs.Waldhausen.Transverse
import Canon.Manifold.Intersection
import Canon.Manifold.Models.ClosedBallOrientation

/-!
# Curves transverse to a system of discs

The proof that Heegaard splittings of the three-sphere are standard calls a closed curve on a
surface transverse to a system of discs when it meets the rims of the discs finitely often in a
period and, at each of these points, its height above the plane of the disc has a derivative other
than zero. When the surface misses the open side on which the discs lie, this says that the curve
is transverse to each disc in the official sense.

## Main definitions and results

* `Published2.Links.Waldhausen.discMap`: a disc of a system, as a map of the closed unit disc.
* `Published2.Links.Waldhausen.isTransverse_iff`: the two notions agree.
-/

open Complex Filter Function Metric Set Topology WaldhausenSphere
open Manifold (ClosedBall)
open scoped Manifold ContDiff Real

noncomputable section

namespace Published2.Links.Waldhausen

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h k : N → ℝ}

/-- The disc `j` of a system, as a map of the closed unit disc. -/
def discMap (D : DiscSystem h) (j : Fin D.card) (x : ClosedBall 2) : N :=
  D.chart j (orthonormalBasisOneI.repr.symm x.val, 0)

/-- The points of a disc lie in the chart. -/
theorem mem_source (D : DiscSystem h) (j : Fin D.card) (x : ClosedBall 2) :
    (orthonormalBasisOneI.repr.symm x.val, (0 : ℝ)) ∈ (D.chart j).source :=
  D.disc_subset_source (by rw [LinearIsometryEquiv.norm_map]; exact x.norm_val_le)

/-- At a common point, the curve is transverse to the disc exactly when the height of the curve in
the chart about the disc has a derivative other than zero. -/
theorem surjective_sumDeriv_iff [IsManifold (𝓡 3) ∞ N] (D : DiscSystem h) (a : Band k)
    {j : Fin D.card} {t : ℝ} {x : ClosedBall 2} (hx : a.curve t = discMap D j x) :
    Surjective (Manifold.sumDeriv 𝓘(ℝ, ℝ) (𝓡∂ 2) (𝓡 3) a.curve (discMap D j) t x) ↔
      ∃ d ≠ 0, HasDerivAt (D.heightAlong a j) d t := by
  have he : (D.chart j).MDifferentiable 𝓘(ℝ, ℂ × ℝ) (𝓡 3) :=
    ⟨(D.isMeridianChart j).contMDiffOn.mdifferentiableOn (by simp),
      (D.isMeridianChart j).contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  have hxt : a.curve t ∈ (D.chart j).target := hx ▸ (D.chart j).map_source (mem_source D j x)
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) (D.chart j).symm (a.curve t)
  have hL : Bijective L := he.symm.mfderiv_bijective hxt
  have hLd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) (D.chart j).symm (a.curve t) :=
    he.symm.mdifferentiableAt hxt
  -- the curve
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) a.curve t := by
    refine ((a.contMDiffAt (Band.norm_mem (norm_exp_ofReal_mul_I t))).mdifferentiableAt
      (by simp)).comp t (f := fun s : ℝ => exp (s * I)) ?_
    exact DifferentiableAt.mdifferentiableAt (by fun_prop)
  let c : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) a.curve t
  have hv : HasDerivAt (fun s => (D.chart j).symm (a.curve s)) (L (c 1)) t := by
    have h1 : HasFDerivAt (fun s => (D.chart j).symm (a.curve s)) (L.comp c) t :=
      (hLd.hasMFDerivAt.comp t hc.hasMFDerivAt).hasFDerivAt
    exact h1.hasDerivAt
  have hd : HasDerivAt (D.heightAlong a j) (L (c 1)).2 t :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t hv
  -- the disc
  let g : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡∂ 2) (𝓡 3) (discMap D j) x
  let i : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ClosedBall.val x
  have hi : Bijective i := ClosedBall.bijective_mfderiv_val x
  have hg (w : EuclideanSpace ℝ (Fin 2)) : L (g w) = (orthonormalBasisOneI.repr.symm (i w), 0) := by
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℝ :=
      (ContinuousLinearMap.inl ℝ ℂ ℝ).comp
        orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hA : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ × ℝ) (A ∘ ClosedBall.val) x (A.comp i) :=
      A.hasFDerivAt.hasMFDerivAt.comp x
        ((ClosedBall.contMDiff_val x).mdifferentiableAt (by simp)).hasMFDerivAt
    have h1 : (D.chart j).symm ∘ discMap D j = A ∘ ClosedBall.val :=
      funext fun x => (D.chart j).left_inv (mem_source D j x)
    have h2 := mfderiv_comp x (f := discMap D j) (hx ▸ hLd)
      ((he.mdifferentiableAt (mem_source D j x)).comp x hA.mdifferentiableAt)
    rw [h1, hA.mfderiv, ← hx] at h2
    exact (DFunLike.congr_fun h2 w).symm
  have key : ∀ u w, L (c u + g w) =
      (u • (L (c 1)).1 + orthonormalBasisOneI.repr.symm (i w), u * (L (c 1)).2) := fun u w => by
    have : c u = u • c 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [map_add, hg, this, map_smul]
    ext <;> simp
  refine Iff.trans (b := (L (c 1)).2 ≠ 0) ?_ ⟨fun h0 => ⟨_, h0, hd⟩, fun ⟨d, h0, h1⟩ =>
    hd.unique h1 ▸ h0⟩
  constructor
  · intro hs h0
    obtain ⟨y, hy⟩ := hL.2 (0, 1)
    obtain ⟨⟨u, w⟩, huw⟩ := hs y
    have h1 := (key u w).symm.trans ((congrArg L huw).trans hy)
    simpa [h0] using congrArg Prod.snd h1
  · intro h0 y
    obtain ⟨w, hw⟩ := hi.2 (orthonormalBasisOneI.repr
      ((L y).1 - ((L y).2 / (L (c 1)).2) • (L (c 1)).1))
    refine ⟨((L y).2 / (L (c 1)).2, w), hL.1 ((key ((L y).2 / (L (c 1)).2) w).trans ?_)⟩
    rw [hw, LinearIsometryEquiv.symm_apply_apply, div_mul_cancel₀ _ h0, add_sub_cancel]

/-- When the surface `k = 0` misses the open side `0 < h`, a closed curve on it is transverse to a
system of discs of this side exactly when it is transverse to each of the discs. -/
theorem isTransverse_iff [T2Space N] [IsManifold (𝓡 3) ∞ N] (hk : ∀ x, 0 < h x → k x ≠ 0)
    (D : DiscSystem h) (a : Band k) : D.IsTransverse a ↔
      ∀ j, Manifold.Transverse 𝓘(ℝ, ℝ) (𝓡∂ 2) (𝓡 3) a.curve (discMap D j) := by
  refine ⟨fun ha j t x hx => (surjective_sumDeriv_iff D a hx).2 (ha.exists_deriv t j ?_),
    fun ha => ?_⟩
  · have h0 : h (a.curve t) = 0 := by
      refine (not_lt.1 fun h0 => hk _ h0 (a.curve_eq_zero t)).antisymm
        (D.disc_subset_nonneg j (hx ▸ ⟨_, ?_, rfl⟩))
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact x.norm_val_le
    rw [hx] at h0 ⊢
    exact ⟨_, mem_sphere_zero_iff_norm.2
      (((D.isMeridianChart j).eq_zero_iff _ (mem_source D j x)).1 h0), rfl⟩
  · have hd : ∀ t j, a.curve t ∈ D.rim j → ∃ d ≠ 0, HasDerivAt (D.heightAlong a j) d t := by
      rintro t j ⟨z, hz, hzt⟩
      have hz := mem_sphere_zero_iff_norm.1 hz
      let x : ClosedBall 2 := .mk (orthonormalBasisOneI.repr z) (by simp [hz])
      have hx : a.curve t = discMap D j x := by simp [x, discMap, ← hzt]
      exact (surjective_sumDeriv_iff D a hx).1 (ha j t x hx)
    refine ⟨?_, hd⟩
    have h1 : {t : ℝ | t ∈ Icc 0 (2 * π) ∧ a.curve t ∈ D.rims} =
        ⋃ j, Icc 0 (2 * π) ∩ a.curve ⁻¹' D.rim j := by
      ext t
      simp [DiscSystem.rims]
    rw [h1]
    refine finite_iUnion fun j => by_contra fun hj => ?_
    obtain ⟨t, -, ht⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hj isCompact_Icc
      inter_subset_left
    have hrim : IsClosed (D.rim j) := by
      refine ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn ?_).isClosed
      exact (D.chart j).continuousOn.comp (by fun_prop) fun z hz =>
        D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le
    have htj : a.curve t ∈ D.rim j := (hrim.preimage a.continuous_curve).closure_subset
      (closure_mono inter_subset_right (mem_closure_iff_clusterPt.2 ht.clusterPt))
    obtain ⟨d, hd0, hdt⟩ := hd t j htj
    exact accPt_iff_frequently_nhdsNE.1 ht ((hdt.eventually_ne hd0).mono fun s hs hsj =>
      hs (D.height_eq_zero hsj.2))

end Published2.Links.Waldhausen

end
