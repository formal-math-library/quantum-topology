/-
The boundary orientation induced through the map of a ball.
-/
import Canon.Lemmas.Kirby.ZeroTrace.Seam
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.OrientedBoundary

/-!
# The orientation that a ball induces on the boundary

A map of the closed ball of `ℝ⁴` into an oriented manifold with boundary which preserves
orientation on the open ball and is, at a point of the sphere, a local diffeomorphism up to the
boundary, preserves there the standard orientation of the sphere and the boundary orientation,
outward normal first.

## Main result

* `Kirby.preservesAt_sphereOrientation_of_ball`
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter Module Function

noncomputable section

namespace Kirby

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The standard orientation of `ℝ⁴`, indexed by its dimension. -/
def stdOrientationFour : _root_.Orientation ℝ E4 (Fin (finrank ℝ E4)) :=
  _root_.Orientation.reindex ℝ E4 (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]

/-- Read in the chart of `w`, an orientation-preserving map of an open set of `ℝ⁴` near a point
over `w` carries the standard orientation to the orientation at `w`. -/
theorem carriesOrientation_fderiv_extChartAt {o : Manifold.Orientation (𝓡∂ 4) W} {g : E4 → W}
    {w : W} {y : E4} {A : E4 ≃ₗ[ℝ] E4} (hy : g y ∈ (chartAt (EuclideanHalfSpace 4) w).source)
    (hA : ∀ v, A v = tangentCoordChange (𝓡∂ 4) (g y) w (g y) v)
    (hAo : _root_.Orientation.map (Fin (finrank ℝ E4)) A (o.toFun (g y)) = o.toFun w)
    (hg : MDifferentiableAt (𝓡 4) (𝓡∂ 4) g y)
    (hp : (Manifold.Orientation.euclidean 4).PreservesAt o g y) :
    Manifold.CarriesOrientation (E := E4) (E' := E4) stdOrientationFour (o.toFun w)
      (fderiv ℝ (extChartAt (𝓡∂ 4) w ∘ g) y) := by
  obtain ⟨B₀, hB₀, hBo⟩ := hp
  let B : E4 ≃ₗ[ℝ] E4 := B₀
  refine ⟨B.trans A, fun v => ?_, ?_⟩
  · have h1 : mfderiv (𝓡 4) (𝓡 4) (extChartAt (𝓡∂ 4) w ∘ g) y =
        (mfderiv (𝓡∂ 4) (𝓡 4) (extChartAt (𝓡∂ 4) w) (g y)).comp (mfderiv (𝓡 4) (𝓡∂ 4) g y) :=
      mfderiv_comp y (mdifferentiableAt_extChartAt hy) hg
    rw [mfderiv_eq_fderiv, ← TangentBundle.continuousLinearMapAt_trivializationAt hy,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy] at h1
    show A (B v) = _
    refine (hA (B v)).trans ?_
    rw [show B v = mfderiv (𝓡 4) (𝓡∂ 4) g y v from hB₀ v]
    exact (DFunLike.congr_fun h1 v).symm
  · have h2 : _root_.Orientation.map (Fin (finrank ℝ E4)) B stdOrientationFour = o.toFun (g y) :=
      (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hBo
    refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    erw [Manifold.Orientation.map_trans_apply, h2]
    exact hAo

/-- **The boundary orientation seen from the ball**: let `g` preserve orientation on the open
ball and be a local diffeomorphism within the closed ball at and near the point `x` of the sphere,
and let `γ` be its restriction to the sphere near `x`, with values in the boundary `N`.  Then `γ`
carries the standard orientation of the sphere to the boundary orientation, outward normal
first. -/
theorem preservesAt_sphereOrientation_of_ball {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N]
    {o : Manifold.Orientation (𝓡∂ 4) W} {oN : Manifold.Orientation (𝓡 3) N} {j : N → W}
    (hoN : oN.IsBoundary j o) {g : E4 → W}
    (hor : ∀ p ∈ ball (0 : E4) 1, (Manifold.Orientation.euclidean 4).PreservesAt o g p)
    {x : sphere (0 : E4) 1}
    (hgs : ∀ᶠ y in 𝓝 (x : E4), y ∈ closedBall (0 : E4) 1 →
      ContMDiffWithinAt (𝓡 4) (𝓡∂ 4) ∞ g (closedBall 0 1) y)
    (hgx : IsLocalDiffeomorphWithinAt (𝓡∂ 4) g (closedBall 0 1) (x : E4))
    {γ : sphere (0 : E4) 1 → N} (hγ : MDifferentiableAt (𝓡 3) (𝓡 3) γ x)
    (he : (fun y : sphere (0 : E4) 1 => g y) =ᶠ[𝓝 x] j ∘ γ) :
    (Manifold.sphereOrientation 3).PreservesAt oN γ x := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩⟩
  have hρ : ContDiff ℝ ∞ fun y : E4 => 1 - ‖y‖ ^ 2 := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hxn : ‖(x : E4)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have hv : fderiv ℝ (fun y : E4 => 1 - ‖y‖ ^ 2) (x : E4) (x : E4) ≠ 0 := by
    have h : HasFDerivAt (fun y : E4 => 1 - ‖y‖ ^ 2) _ (x : E4) :=
      ((hasStrictFDerivAt_norm_sq (x : E4)).hasFDerivAt).const_sub 1
    rw [h.fderiv]
    simp [hxn]
  have hs : ∀ y : E4, y ∈ closedBall (0 : E4) 1 ↔ 0 ≤ 1 - ‖y‖ ^ 2 := fun y => by
    rw [mem_closedBall_zero_iff, sub_nonneg, sq_le_one_iff₀ (norm_nonneg y)]
  obtain ⟨Γ, hxΓ, hΓ, hΓ', hΓf⟩ := exists_chart_extension hρ hv (Eventually.of_forall hs)
    (sphere_subset_closedBall x.2)
    (uniqueDiffWithinAt_convex (convex_closedBall 0 1)
      (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos)
      (subset_closure (sphere_subset_closedBall x.2))) hgs hgx
  set w := g x
  set κ := extChartAt (𝓡∂ 4) w
  have hΓd : ∀ y ∈ Γ.source, DifferentiableAt ℝ Γ y := fun y hy =>
    (hΓ.contDiffAt (Γ.open_source.mem_nhds hy)).differentiableAt (by simp)
  set D : E4 →L[ℝ] E4 := fderiv ℝ Γ x
  have hDb : Bijective D := by
    suffices hi : Injective D from ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
    intro a b hab
    have h1 : HasFDerivAt (Γ.symm ∘ Γ) ((fderiv ℝ Γ.symm (Γ x)).comp D) (x : E4) :=
      (((hΓ'.contDiffAt (Γ.open_target.mem_nhds (Γ.map_source hxΓ))).differentiableAt
        (by simp)).hasFDerivAt).comp (x : E4) (hΓd _ hxΓ).hasFDerivAt
    have h2 : HasFDerivAt (Γ.symm ∘ Γ) (ContinuousLinearMap.id ℝ E4) (x : E4) :=
      (hasFDerivAt_id (x : E4)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Γ.open_source.mem_nhds hxΓ) fun y hy => Γ.left_inv hy)
    have h3 := h1.unique h2
    have ha := DFunLike.congr_fun h3 a
    have hb := DFunLike.congr_fun h3 b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, ← hb, hab]
  -- the extension carries the standard orientation to that of `W` at `w`
  have hcarry : Manifold.CarriesOrientation (E := E4) (E' := E4) stdOrientationFour
      (o.toFun w) D := by
    rcases Manifold.carriesOrientation_or_neg (E := E4) (E' := E4) stdOrientationFour
      (o.toFun w) hDb with h | h
    · exact h
    exfalso
    have hc : ContinuousAt (fderiv ℝ Γ) (x : E4) :=
      (hΓ.continuousOn_fderiv_of_isOpen Γ.open_source (by simp)).continuousAt
        (Γ.open_source.mem_nhds hxΓ)
    have hev := hc.eventually h.eventually
    have hl : ∀ᶠ y in 𝓝[closedBall (0 : E4) 1] (x : E4), ∃ A : E4 ≃ₗ[ℝ] E4,
        (∀ v, A v = tangentCoordChange (𝓡∂ 4) (g y) w (g y) v) ∧
          _root_.Orientation.map (Fin (finrank ℝ E4)) A (o.toFun (g y)) = o.toFun w :=
      hgx.1.continuousWithinAt.eventually (o.locally_const w)
    obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1
      ((hev.and (eventually_nhdsWithin_iff.1 hl)).and
        ((Γ.open_source.eventually_mem hxΓ).and hgs))
    have hxcl : (x : E4) ∈ closure (ball (0 : E4) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact sphere_subset_closedBall x.2
    obtain ⟨y, hyU, hyb⟩ := mem_closure_iff.1 hxcl U hUo hxU
    obtain ⟨⟨hyneg, hyl⟩, hyΓ, hys⟩ := hU y hyU
    have hyc : y ∈ closedBall (0 : E4) 1 := ball_subset_closedBall hyb
    obtain ⟨A, hA, hAo⟩ := hyl hyc
    have hsrc : g y ∈ (chartAt (EuclideanHalfSpace 4) w).source := by
      simpa [κ, extChartAt_source] using ((hΓf y hyΓ).2 hyc).1
    have hnhds : closedBall (0 : E4) 1 ∈ 𝓝 y :=
      mem_of_superset (isOpen_ball.mem_nhds hyb) ball_subset_closedBall
    have hgd : MDifferentiableAt (𝓡 4) (𝓡∂ 4) g y :=
      ((hys hyc).contMDiffAt hnhds).mdifferentiableAt (by simp)
    have h1 := carriesOrientation_fderiv_extChartAt hsrc hA hAo hgd (hor y hyb)
    have h2 : fderiv ℝ Γ y = fderiv ℝ (κ ∘ g) y := by
      refine EventuallyEq.fderiv_eq ?_
      filter_upwards [hnhds, Γ.open_source.mem_nhds hyΓ] with z hz hz' using ((hΓf z hz').2 hz).2
    rw [h2] at hyneg
    exact h1.not_neg hyneg
  -- the derivative along the sphere
  obtain ⟨hjc, -, hrange, hjinj, hd, hori⟩ := hoN
  have hj : MDifferentiableAt (𝓡 3) (𝓡∂ 4) j (γ x) := (hjc _).mdifferentiableAt one_ne_zero
  have hjw : j (γ x) = w := he.self_of_nhds.symm
  have hb : (𝓡∂ 4).IsBoundaryPoint (j (γ x)) := by
    have : j (γ x) ∈ (𝓡∂ 4).boundary W := hrange ▸ mem_range_self (γ x)
    exact this
  let dι : TangentSpace (𝓡 3) x →L[ℝ] E4 :=
    mvfderiv (𝓡 3) (Subtype.val : sphere (0 : E4) 1 → E4) x
  let dj : TangentSpace (𝓡 3) (γ x) →L[ℝ] E4 := mfderiv (𝓡 3) (𝓡∂ 4) j (γ x)
  have hchain : ∀ v, D (dι v) = dj (mfderiv (𝓡 3) (𝓡 3) γ x v) := by
    have hι : MDifferentiableAt (𝓡 3) (𝓡 4) (Subtype.val : sphere (0 : E4) 1 → E4) x :=
      (contMDiff_coe_sphere (m := ∞) x).mdifferentiableAt (by simp)
    have h1 : HasMFDerivAt (𝓡 3) (𝓡 4) (Γ ∘ Subtype.val) x (D.comp dι) :=
      ((hΓd _ hxΓ).hasFDerivAt.hasMFDerivAt).comp x hι.hasMFDerivAt
    have hsrc : j (γ x) ∈ (chartAt (EuclideanHalfSpace 4) w).source := by
      rw [hjw]
      exact mem_chart_source _ w
    have h2 := (mdifferentiableAt_extChartAt (I := 𝓡∂ 4) hsrc).hasMFDerivAt.comp x
      (hj.hasMFDerivAt.comp x hγ.hasMFDerivAt)
    have heq : (Γ ∘ Subtype.val) =ᶠ[𝓝 x] (κ ∘ (j ∘ γ)) := by
      filter_upwards [he, continuous_subtype_val.continuousAt.preimage_mem_nhds
        (Γ.open_source.mem_nhds hxΓ)] with y hy hy'
      simp only [comp_apply] at hy ⊢
      rw [← hy]
      exact ((hΓf _ hy').2 (sphere_subset_closedBall y.2)).2
    have h3 := hasMFDerivAt_unique (h1.congr_of_eventuallyEq heq.symm) h2
    have hid : ∀ u : E4, mfderiv (𝓡∂ 4) (𝓡 4) (extChartAt (𝓡∂ 4) w) (j (γ x)) u = u := by
      rw [hjw, mfderiv_extChartAt_self]
      exact fun u => rfl
    exact fun v => (DFunLike.congr_fun h3 v).trans (hid _)
  have hdι : Injective dι := injective_mvfderiv_subtypeVal_sphere x
  have hbij : Bijective (mfderiv (𝓡 3) (𝓡 3) γ x) := by
    let T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (mfderiv (𝓡 3) (𝓡 3) γ x : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3)).toLinearMap
    suffices hi : Injective T from (⟨hi, LinearMap.injective_iff_surjective.1 hi⟩ : Bijective T)
    intro a b hab
    refine hdι (hDb.1 ?_)
    exact (hchain a).trans ((congrArg dj (hab : T a = T b)).trans (hchain b).symm)
  let L : TangentSpace (𝓡 3) x ≃ₗ[ℝ] TangentSpace (𝓡 3) (γ x) :=
    LinearEquiv.ofBijective (mfderiv (𝓡 3) (𝓡 3) γ x : _ →ₗ[ℝ] _) hbij
  -- a positive frame at `x`
  let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x) :=
    Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))
  let b := b₀.adjustToOrientation ((Manifold.sphereOrientation 3).toFun x)
  have hbo : b.orientation = (Manifold.sphereOrientation 3).toFun x :=
    b₀.orientation_adjustToOrientation _
  have hpos := (Manifold.basis_orientation_eq_sphereOrientation_iff 3 x b).1 hbo
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  set F : Fin 4 → E4 := Fin.cons (x : E4) fun i : Fin 3 =>
    dι (b (finCongr finrank_euclideanSpace_fin.symm i)) with hF
  have hFi : IsUnit (e.det F) := isUnit_iff_ne_zero.2 hpos.ne'
  obtain ⟨hFli, hFsp⟩ := (Module.Basis.is_basis_iff_det e).2 hFi
  let fB : Basis (Fin 4) ℝ E4 := Basis.mk hFli hFsp.ge
  have hfB : ∀ i, fB i = F i := fun i => Basis.mk_apply _ _ i
  have hfBo : fB.orientation = e.orientation := by
    rw [eq_comm, Basis.orientation_eq_iff_det_pos, show (fB : Fin 4 → E4) = F from funext hfB]
    exact hpos
  obtain ⟨A, hA, hAo⟩ := hcarry
  let h4 : (4 : ℕ) = finrank ℝ E4 := (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm
  let c : Basis (Fin (finrank ℝ E4)) ℝ (TangentSpace (𝓡∂ 4) (j (γ x))) :=
    (fB.reindex (finCongr h4)).map A
  have hcv : ∀ k : Fin 4, c (finCongr h4 k) = D (F k) := fun k => by
    show A ((fB.reindex (finCongr h4)) (finCongr h4 k)) = D (F k)
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, hfB]
    exact hA _
  have hc0 : Manifold.IsOutwardPointing (𝓡∂ 4) (j (γ x)) (c (Fin.cast hd 0)) := by
    rw [show Fin.cast hd 0 = finCongr h4 0 from Fin.ext rfl, hcv]
    refine (Manifold.isOutwardPointing_iff_apply_zero_neg (j (γ x)) _).2 ⟨hb, ?_⟩
    let π₀ : E4 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)
    have hzero : ∀ v, π₀ (D (dι v)) = 0 := fun v => by
      rw [hchain]
      exact Manifold.mfderiv_apply_zero_eq_zero hj BoundarylessManifold.isInteriorPoint hb _
    have hne : π₀ (D (x : E4)) ≠ 0 := by
      intro h0
      have hall : ∀ v, π₀ (D v) = 0 := by
        intro v
        have hmem : v ∈ Submodule.span ℝ (range F) := hFsp ▸ Submodule.mem_top
        induction hmem using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨i, rfl⟩ := hu
          refine Fin.cases ?_ (fun i => ?_) i
          · simpa [hF] using h0
          · simpa [hF] using hzero _
        | zero => simp
        | add u u' _ _ hu hu' => rw [map_add, map_add, hu, hu', add_zero]
        | smul a u _ hu => rw [map_smul, map_smul, hu, smul_zero]
      obtain ⟨v, hv⟩ := hDb.2 (EuclideanSpace.single 0 1)
      have := hall v
      rw [hv] at this
      simp [π₀] at this
    suffices hle : π₀ (D (x : E4)) ≤ 0 by
      have hlt : π₀ (D (x : E4)) < 0 := lt_of_le_of_ne hle hne
      exact hlt
    have hl : HasDerivAt (fun t : ℝ => (1 - t) • (x : E4)) (-(x : E4)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).smul_const (x : E4)
    have h1 : HasDerivAt (fun t : ℝ => π₀ (Γ ((1 - t) • (x : E4)))) (π₀ (D (-(x : E4)))) 0 :=
      π₀.hasFDerivAt.comp_hasDerivAt 0
        ((hΓd _ hxΓ).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp))
    have hz : π₀ (Γ (x : E4)) = 0 := by
      rw [((hΓf _ hxΓ).2 (sphere_subset_closedBall x.2)).2]
      have h2 := (𝓡∂ 4).isBoundaryPoint_iff.1 hb
      rw [hjw, frontier_range_modelWithCornersEuclideanHalfSpace] at h2
      exact h2.symm
    have h3 : 0 ≤ π₀ (D (-(x : E4))) := by
      refine ge_of_tendsto h1.tendsto_slope_zero_right ?_
      have hc : Continuous fun t : ℝ => (1 - t) • (x : E4) := by fun_prop
      filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds
          (Γ.open_source.mem_nhds (by simpa using hxΓ))),
        nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin]
        with t ht (ht1 : t < 1) (ht0 : 0 < t)
      simp only [zero_add, sub_zero, one_smul, hz, smul_eq_mul]
      have hin : (1 - t) • (x : E4) ∈ closedBall (0 : E4) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, hxn, mul_one, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      rw [((hΓf _ ht).2 hin).2]
      refine mul_nonneg (inv_nonneg.2 ht0.le) ?_
      have : κ (g ((1 - t) • (x : E4))) ∈ range (𝓡∂ 4) := mem_range_self _
      rwa [range_modelWithCornersEuclideanHalfSpace] at this
    rw [map_neg, map_neg] at h3
    linarith
  have hci : ∀ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))), c (Fin.cast hd i.succ) =
      mfderiv (𝓡 3) (𝓡∂ 4) j (γ x) ((b.map L) i) := fun i => by
    have hi : Fin.cast hd i.succ =
        finCongr h4 (finCongr finrank_euclideanSpace_fin i).succ := Fin.ext rfl
    rw [hi, hcv, hF, Fin.cons_succ, hchain]
    rfl
  have hco : c.orientation = o.toFun (j (γ x)) := by
    have h1 : ∀ z z' : W, z = z' →
        (o.toFun z : _root_.Orientation ℝ E4 (Fin (finrank ℝ E4))) = o.toFun z' := by
      rintro z _ rfl
      rfl
    refine Eq.trans ?_ (h1 _ _ hjw).symm
    refine Eq.trans ?_ ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo)
    have h2 : (fB.reindex (finCongr h4)).orientation = stdOrientationFour := by
      rw [Basis.orientation_reindex, hfBo]
      rfl
    exact (Basis.orientation_map (fB.reindex (finCongr h4)) A).trans (congrArg _ h2)
  have hres : (b.map L).orientation = oN.toFun (γ x) := (hori (γ x) (b.map L) c hc0 hci).2 hco
  refine ⟨L, fun v => rfl, ?_⟩
  refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
  rw [← hres, ← hbo, Basis.orientation_map]

end Kirby

end
