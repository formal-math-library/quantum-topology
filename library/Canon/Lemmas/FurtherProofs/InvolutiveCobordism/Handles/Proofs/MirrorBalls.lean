/-
One-handles of three-manifolds attached at two balls which are mirror images of each other.
-/
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.SphereProdBall
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.MirrorBalls
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Neck
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Surgeries

/-!
# One-handles at mirror balls

In a connected oriented three-manifold the discs of a framed zero-sphere are pushed, at a small
scale, to two balls of any given chart that are mirror images of each other.  The result of the
surgery is therefore the manifold completed by a neck between these balls.

## Main results

* `FurtherProofs.InvolutiveCobordism.exists_isNeck_mirrorBalls`: a one-handle is a neck between
  two such balls.
-/

open Set Metric Filter Function Module
open scoped Manifold ContDiff Topology

namespace FurtherProofs.InvolutiveCobordism

open RibbonDiagrams Manifold OpenPartialHomeomorph

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The identity of the space, or the reflection of the second axis. -/
private noncomputable def mirror (j : Bool) : E3 ≃ₗᵢ[ℝ] E3 :=
  bif j then LinearIsometryEquiv.refl ℝ _ else (ℝ ∙ (EuclideanSpace.single 1 1 : E3))ᗮ.reflection

private theorem mirror_apply (j : Bool) (y : E3) :
    mirror j y = !₂[y 0, bif j then y 1 else -y 1, y 2] := by
  cases j
  · change (ℝ ∙ (EuclideanSpace.single 1 1 : E3))ᗮ.reflection y = _
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    ext i
    fin_cases i <;> simp [EuclideanSpace.inner_single_left]
    ring
  · ext i
    fin_cases i <;> rfl

/-- The orientation of the space that the identity or the reflection carries to the standard one. -/
private noncomputable def side (j : Bool) : _root_.Orientation ℝ E3 (Fin (finrank ℝ E3)) :=
  bif j then (Orientation.euclidean 3).toFun (0 : E3) else -(Orientation.euclidean 3).toFun (0 : E3)

private theorem preservesAt_mirror (j : Bool) (y : E3) :
    (Orientation.ofModel (𝓡 3) (side j)).PreservesAt (Orientation.euclidean 3) (mirror j) y := by
  cases j
  · have h : (Orientation.euclidean 3).PreservesAt (-Orientation.euclidean 3) (mirror false) y := by
      refine Orientation.preservesAt_neg_of_det_mfderiv_neg (D := (mirror false : E3 →L[ℝ] E3)) rfl
        rfl ?_ ?_
      · rw [mfderiv_eq_fderiv]
        exact (mirror false : E3 →L[ℝ] E3).fderiv
      · exact (det_reflection_orthogonal_span_singleton (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
          (by simp)).trans_lt (by norm_num)
    exact (Orientation.preservesAt_neg_left_iff (o := Orientation.euclidean 3)).2 h
  · exact Orientation.preservesAt_id _ y

/-- The map of the space onto a ball is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_univBall {r : ℝ} (hr : 0 < r) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (univBall (0 : E3) r) := fun _ =>
  (partialDiffeomorphUnivBall (0 : E3) hr).isLocalDiffeomorphAt _ _ _
    (by simp [partialDiffeomorphUnivBall])

/-- The map of the space onto a ball preserves orientation. -/
private theorem preserves_univBall {r : ℝ} (hr : 0 < r) :
    (Orientation.euclidean 3).Preserves (Orientation.euclidean 3) (univBall (0 : E3) r) := by
  have hfun : ⇑(univBall (0 : E3) r) = fun x => r • ((√(1 + ‖x‖ ^ 2))⁻¹ • x) := funext fun x => by
    rw [univBall, dif_pos hr]
    simp [unitBallBall, univUnitBall_apply]
  have hc : DifferentiableAt ℝ (fun x : E3 => (√(1 + ‖x‖ ^ 2))⁻¹) 0 :=
    (((contDiff_const.add (contDiff_norm_sq ℝ (n := 1))).differentiable (by simp) 0).sqrt
      (by simp)).inv (by simp)
  have hd : HasFDerivAt (fun x : E3 => r • ((√(1 + ‖x‖ ^ 2))⁻¹ • x))
      (r • ContinuousLinearMap.id ℝ E3) 0 := by
    simpa [Pi.smul_def] using (hc.hasFDerivAt.fun_smul (hasFDerivAt_id (0 : E3))).const_smul r
  refine fun v => (Orientation.preservesAt_ofModel_of_det_pos _
    ?_).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
      (fun x _ => isLocalDiffeomorph_univBall hr x) (mem_univ 0) (mem_univ v)
  rw [hfun, hd.fderiv]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one]
  positivity

section Chart

variable {M : Type*} [TopologicalSpace M] {e : OpenPartialHomeomorph M E3} {d ρ : ℝ}

private theorem mirrorBalls_apply (j : Bool) (y : E3) :
    mirrorBalls e d ρ j y = e.symm (mirror j (EuclideanSpace.single 1 d + ρ • y)) := by
  rw [mirrorBalls, mirror_apply]
  simp

private theorem mirror_mem_ball (j : Bool) {y : E3} (hy : ‖y‖ < d) :
    mirror j (EuclideanSpace.single 1 d + y) ∈ ball (0 : E3) (2 * d) := by
  rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
  refine (norm_add_le _ _).trans_lt ?_
  rw [PiLp.norm_single, Real.norm_of_nonneg ((norm_nonneg y).trans hy.le)]
  linarith

private theorem norm_smul_lt (hρ : ρ ∈ Ioo 0 (d / 2)) {y : E3} (hy : y ∈ ball (0 : E3) 1) :
    ‖ρ • y‖ < d := by
  rw [norm_smul, Real.norm_of_nonneg hρ.1.le]
  nlinarith [hρ.1, hρ.2, mem_ball_zero_iff.1 hy]

/-- The mirror balls are injective and disjoint. -/
private theorem eq_of_mirrorBalls_eq (ht : closedBall 0 (2 * d) ⊆ e.target)
    (hρ : ρ ∈ Ioo 0 (d / 2)) {j k : Bool} {y z : E3} (hy : y ∈ ball (0 : E3) 1)
    (hz : z ∈ ball (0 : E3) 1) (h : mirrorBalls e d ρ j y = mirrorBalls e d ρ k z) :
    j = k ∧ y = z := by
  rw [mirrorBalls_apply, mirrorBalls_apply] at h
  have h := e.symm.injOn (ht (ball_subset_closedBall (mirror_mem_ball j (norm_smul_lt hρ hy))))
    (ht (ball_subset_closedBall (mirror_mem_ball k (norm_smul_lt hρ hz)))) h
  obtain rfl : j = k := by
    have hpos : ∀ {w : E3}, w ∈ ball (0 : E3) 1 → 0 < d + ρ * w 1 := by
      intro w hw
      have h1 := (PiLp.norm_apply_le w 1).trans_lt (mem_ball_zero_iff.1 hw)
      rw [Real.norm_eq_abs, abs_lt] at h1
      nlinarith [hρ.1, hρ.2, h1.1, h1.2]
    have h := congrArg (· 1) h
    have := hpos hy
    have := hpos hz
    rw [mirror_apply, mirror_apply] at h
    cases j <;> cases k <;> simp at h ⊢ <;> linarith
  exact ⟨rfl, smul_right_injective E3 hρ.1.ne' (add_left_cancel ((mirror j).injective h))⟩

variable [ChartedSpace E3 M]

private theorem isLocalDiffeomorphAt_mirrorBalls (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (ht : closedBall 0 (2 * d) ⊆ e.target) (hρ : ρ ∈ Ioo 0 (d / 2)) (j : Bool) {y : E3}
    (hy : y ∈ ball (0 : E3) 1) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (mirrorBalls e d ρ j) y := by
  have h : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun y => mirror j (EuclideanSpace.single 1 d + ρ • y)) y := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun z => ?_) ?_
    · exact ((mirror j).toContinuousLinearEquiv.contDiff.comp
        (contDiff_const.add (contDiff_id.const_smul ρ))).contMDiff.contMDiffAt
    · have hD : HasFDerivAt (fun y => mirror j (EuclideanSpace.single 1 d + ρ • y))
          ((mirror j : E3 →L[ℝ] E3).comp (ρ • ContinuousLinearMap.id ℝ E3)) y :=
        (mirror j : E3 →L[ℝ] E3).hasFDerivAt.comp y
          (((hasFDerivAt_id y).const_smul ρ).const_add _)
      rw [mfderiv_eq_fderiv, hD.fderiv]
      exact (mirror j).bijective.comp (MulAction.bijective₀ hρ.1.ne')
  have := IsLocalDiffeomorphAt.comp (𝓡 3) M h (isLocalDiffeomorphAt_chart_symm he
    (ht (ball_subset_closedBall (mirror_mem_ball j (norm_smul_lt hρ hy)))))
  rwa [show e.symm ∘ (fun y => mirror j (EuclideanSpace.single 1 d + ρ • y)) = mirrorBalls e d ρ j
    from funext fun y => (mirrorBalls_apply j y).symm] at this

variable [IsManifold (𝓡 3) ∞ M]

/-- A small ball in a positive disc is a positive ball. -/
private theorem eventually_isBall {o : Manifold.Orientation (𝓡 3) M} {W : Set M} (hW : IsOpen W)
    {f : E3 → M} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hfo : (Orientation.euclidean 3).PreservesAt o f 0) (hfW : f 0 ∈ W) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (f ∘ univBall 0 r) ∧
      Injective (f ∘ univBall 0 r) ∧ (Orientation.euclidean 3).Preserves o (f ∘ univBall 0 r) ∧
        ∀ v, (f ∘ univBall 0 r) v ∈ W := by
  have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f 0 := by
    obtain ⟨A, hA, -⟩ := hfo
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => hf y) ?_
    rw [show ⇑(mfderiv (𝓡 3) (𝓡 3) f 0) = ⇑A from funext fun v => (hA v).symm]
    exact A.bijective
  obtain ⟨u, hu, hui⟩ := hl.exists_injOn
  obtain ⟨Φ, hΦ, hΦe⟩ := hl
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hu
    (hf.continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds hfW))) (Φ.open_source.mem_nhds hΦ))
  have hd : ∀ y ∈ ball (0 : E3) δ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y := fun y hy =>
    ⟨Φ, (hball hy).2, hΦe⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with r hr hrδ
  have hr : 0 < r := hr
  have hm : ∀ v : E3, univBall 0 r v ∈ ball (0 : E3) δ := fun v =>
    ball_subset_ball hrδ.le (univBall_target (0 : E3) hr ▸ (univBall 0 r).map_source (by simp))
  have hs : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (univBall (0 : E3) r) := isLocalDiffeomorph_univBall hr
  refine ⟨fun v => IsLocalDiffeomorphAt.comp (𝓡 3) M (hs v) (hd _ (hm v)),
    fun v w h => (univBall (0 : E3) r).injOn (by simp) (by simp)
      (hui (hball (hm v)).1.1 (hball (hm w)).1.1 h), fun v => ?_, fun v => (hball (hm v)).1.2⟩
  exact (hfo.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    (convex_ball (0 : E3) δ).isPreconnected hd (mem_ball_self hδ) (hm v)).comp
      (preserves_univBall hr v) ((hd _ (hm v)).contMDiffAt.mdifferentiableAt (by simp))
        ((hs v).contMDiffAt.mdifferentiableAt (by simp))

/-- Two positive discs in a connected open set agree near their centres up to a diffeomorphism at
rest near the points off the set. -/
private theorem exists_diffeomorph_germ [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    {W : Set M} (hWo : IsOpen W) (hW : IsPreconnected W) {f g : E3 → M}
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g)
    (hfo : (Orientation.euclidean 3).PreservesAt o f 0)
    (hgo : (Orientation.euclidean 3).PreservesAt o g 0) (hfW : f 0 ∈ W) (hgW : g 0 ∈ W) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, (∀ o : Manifold.Orientation (𝓡 3) M, o.Preserves o Φ) ∧
      (∀ p ∉ W, ∀ᶠ x in 𝓝 p, Φ x = x) ∧ ∀ᶠ v in 𝓝 0, Φ (f v) = g v := by
  obtain ⟨r, ⟨⟨h1, h2, h3, h4⟩, h1', h2', h3', h4'⟩, hr⟩ :=
    (((eventually_isBall hWo hf hfo hfW).and (eventually_isBall hWo hg hgo hgW)).and
      self_mem_nhdsWithin).exists
  have hr : 0 < r := hr
  obtain ⟨Φ, hΦ, ⟨K, hK, hKW, hΦK⟩, hfg⟩ := exists_diffeomorph_eqOn_ball_of_isPreconnected o hWo hW
    (fun _ _ => BoundarylessManifold.isInteriorPoint) h1 h2 h3 h4 h1' h2' h3' h4'
  refine ⟨Φ, hΦ, fun p hp => ?_, ?_⟩
  · filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hp (hKW h)] with x hx using hΦK x hx
  · have h0 := (isLocalDiffeomorph_univBall hr).isOpenMap.image_mem_nhds
      (closedBall_mem_nhds (0 : E3) one_pos)
    rw [univBall_apply_zero] at h0
    filter_upwards [h0] with _ ⟨v, hv, e⟩
    exact e ▸ hfg v hv

/-- Two germs of discs of opposite orientations are pushed to mirror images of each other. -/
private theorem exists_push [T2Space M] [PreconnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hd : 0 < d)
    (ht : closedBall 0 (2 * d) ⊆ e.target)
    (heo : (Orientation.euclidean 3).PreservesAt o e.symm 0) {f : Bool → E3 → M}
    (hf : ∀ j, ContMDiff (𝓡 3) (𝓡 3) ∞ (f j))
    (hfo : ∀ j, (Orientation.ofModel (𝓡 3) (side j)).PreservesAt o (f j) 0)
    (hfi : Injective fun j => f j 0) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, o.Preserves o Φ ∧
      ∀ j, ∀ᶠ v in 𝓝 0, Φ (f j v) = e.symm (mirror j (EuclideanSpace.single 1 d + v)) := by
  let χ : ContDiffBump (0 : E3) := ⟨d / 4, d / 2, by positivity, by linarith⟩
  have hχ : ∀ᶠ v in 𝓝 (0 : E3), χ v • v = v := by
    filter_upwards [χ.eventuallyEq_one] with v hv
    rw [hv]
    simp
  have hχd : ∀ v, ‖χ v • v‖ < d := fun v => by
    by_cases hv : v ∈ ball (0 : E3) (d / 2)
    · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      have := mem_ball_zero_iff.1 hv
      nlinarith [χ.le_one (x := v), norm_nonneg v, χ.nonneg (x := v)]
    · rw [χ.zero_of_le_dist (by simpa using hv)]
      simpa using hd
  have hs : ∀ x ∈ ball (0 : E3) (2 * d), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e.symm x := fun x hx =>
    isLocalDiffeomorphAt_chart_symm he (ht (ball_subset_closedBall hx))
  have h0 : ∀ j, mirror j (EuclideanSpace.single 1 d + 0) ∈ ball (0 : E3) (2 * d) := fun j =>
    mirror_mem_ball j (by simpa using hd)
  have hg : ∀ j, ContMDiff (𝓡 3) (𝓡 3) ∞
      fun v => e.symm (mirror j (EuclideanSpace.single 1 d + χ v • v)) := fun j v =>
    (hs _ (mirror_mem_ball j (hχd v))).contMDiffAt.comp v
      ((mirror j).toContinuousLinearEquiv.contDiff.comp
        (contDiff_const.add (χ.contDiff.smul contDiff_id))).contMDiff.contMDiffAt
  have hgo : ∀ j, (Orientation.ofModel (𝓡 3) (side j)).PreservesAt o
      (fun v => e.symm (mirror j (EuclideanSpace.single 1 d + χ v • v))) 0 := fun j => by
    have he' := (hs _ (h0 j)).mdifferentiableAt (by simp)
    have hm : MDifferentiableAt (𝓡 3) (𝓡 3) (mirror j) (EuclideanSpace.single 1 d + 0) :=
      (mirror j).toContinuousLinearEquiv.differentiableAt.mdifferentiableAt
    have hp := (heo.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (convex_ball (0 : E3) (2 * d)).isPreconnected hs (mem_ball_self (by positivity)) (h0 j)).comp
        (preservesAt_mirror j _) he' hm
    have ht : DifferentiableAt ℝ (fun v : E3 => EuclideanSpace.single 1 d + v) 0 :=
      differentiableAt_id.const_add _
    refine (hp.comp (Orientation.preservesAt_ofModel_of_det_pos (side j) ?_) (he'.comp _ hm)
      ht.mdifferentiableAt).congr_of_eventuallyEq ?_
    · rw [fderiv_const_add, fderiv_fun_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
        LinearMap.det_id]
      exact one_pos
    · filter_upwards [hχ] with v hv
      simp [hv]
  have hgi : Injective fun j => e.symm (mirror j (EuclideanSpace.single 1 d + χ 0 • (0 : E3))) := by
    intro j k h
    have h := congrArg (· 1) (e.symm.injOn (ht (ball_subset_closedBall (h0 j)))
      (ht (ball_subset_closedBall (h0 k))) (by simpa using h))
    rw [mirror_apply, mirror_apply] at h
    cases j <;> cases k <;> simp at h ⊢ <;> linarith
  have hor : ∀ j {h : E3 → M}, (Orientation.ofModel (𝓡 3) (side j)).PreservesAt o h 0 →
      (Orientation.euclidean 3).PreservesAt (bif j then o else -o) h 0 := fun j h hh => by
    cases j
    exacts [(Orientation.preservesAt_neg_left_iff (o := Orientation.euclidean 3)).1 hh, hh]
  -- the first disc, and then the second one off its centre
  obtain ⟨Φ, hΦ, -, h⟩ := exists_diffeomorph_germ (o := o) isOpen_univ isPreconnected_univ
    (hf true) (hg true) (hor true (hfo true)) (hor true (hgo true)) (mem_univ _) (mem_univ _)
  have hc := isPreconnected_diff_finite (I := 𝓡 3) (M := M)
    (by simp [← Module.finrank_eq_rank]) isOpen_univ isPreconnected_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (finite_singleton (e.symm (mirror true (EuclideanSpace.single 1 d + χ 0 • (0 : E3)))))
  obtain ⟨Ψ, hΨ, hΨg, h'⟩ := exists_diffeomorph_germ (o := -o)
    (isOpen_univ.sdiff isClosed_singleton) hc (Φ.contMDiff.comp (hf false)) (hg false)
    ((hΦ _ _).comp (hor false (hfo false)) (Φ.contMDiff.mdifferentiableAt (by simp))
      ((hf false).mdifferentiableAt (by simp))) (hor false (hgo false))
    ⟨mem_univ _, fun h0 => Bool.false_ne_true (hfi (Φ.injective (h0.trans h.self_of_nhds.symm)))⟩
    ⟨mem_univ _, fun h0 => Bool.false_ne_true (hgi h0)⟩
  refine ⟨Φ.trans Ψ, (hΨ o).comp (hΦ o) (Ψ.contMDiff.mdifferentiable (by simp))
    (Φ.contMDiff.mdifferentiable (by simp)), fun j => ?_⟩
  cases j
  · filter_upwards [h', hχ] with v hv hv'
    rw [hv'] at hv
    exact hv
  · filter_upwards [h, hχ, (hg true).continuous.continuousAt.eventually
      (hΨg _ fun h0 => h0.2 rfl)] with v hv hv' hv''
    rw [Diffeomorph.coe_trans, comp_apply, hv, hv'', hv']

end Chart

/-- The zero-sphere has two points, antipodes of each other. -/
private theorem bijective_of_eq_neg {u : Bool → sphere (0 : EuclideanSpace ℝ (Fin 1)) 1}
    (hu : u false = -u true) : Bijective u := by
  have h : (u false).1 0 = -(u true).1 0 := by
    rw [hu]
    rfl
  have ht := coe_sphere_zero_apply_eq_one_or (u true)
  have hne : u true ≠ u false := fun h' => by
    rw [← h'] at h
    rcases ht with ht | ht <;> linarith
  have hext : ∀ {x y : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1}, x.1 0 = y.1 0 → x = y :=
    fun h => Subtype.ext (PiLp.ext fun k => by rwa [Subsingleton.elim k 0])
  refine ⟨?_, fun x => ?_⟩
  · rintro (_ | _) (_ | _) h
    exacts [rfl, (hne h.symm).elim, (hne h).elim, rfl]
  · by_cases hx : (u true).1 0 = x.1 0
    · exact ⟨true, hext hx⟩
    · refine ⟨false, hext ?_⟩
      rcases ht with ht | ht <;> rcases coe_sphere_zero_apply_eq_one_or x with hx' | hx' <;>
        simp_all

/-- The discs of a framed zero-sphere have opposite orientations. -/
private theorem exists_discs {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] {o o' : Manifold.Orientation (𝓡 3) M} (h : o' = o ∨ o' = -o)
    (S : FramedSphere.Embedding o 0 3) :
    ∃ (u : Bool → sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) (f : Bool → E3 → M), u false = -u true ∧
      (∀ j, ContMDiff (𝓡 3) (𝓡 3) ∞ (f j)) ∧
      (∀ j, (Orientation.ofModel (𝓡 3) (side j)).PreservesAt o' (f j) 0) ∧
      ∀ j (w : closedBall (0 : E3) 1), f j w = S.toFun (u j, w) := by
  obtain ⟨F, hF, hFS, hFo⟩ := S.exists_extension'
  have : DiscreteTopology (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :=
    ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) _
  have hf : ∀ u, ContMDiff (𝓡 3) (𝓡 3) ∞ fun v => F (u, v) := fun u =>
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have key : ∀ (o₀ : Manifold.Orientation (𝓡 0) (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1))
      (o₁ : Manifold.Orientation (𝓡 3) M) (u : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1),
      o₀.toFun u = (finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation →
      (o₀.prod (Orientation.euclidean 3)).PreservesAt o₁ F (u, 0) →
      (Orientation.euclidean 3).PreservesAt o₁ (fun v => F (u, v)) 0 := by
    intro o₀ o₁ u h₀ h
    refine (Orientation.preservesAt_snd_of_unique o₀ (Orientation.euclidean 3) (u, 0)
      h₀).of_comp_right (h.congr_of_eventuallyEq ?_) ((hf u).mdifferentiableAt (by simp))
        mdifferentiableAt_snd
    filter_upwards [(continuous_fst.isOpen_preimage _ (isOpen_discrete {u})).mem_nhds rfl] with q hq
    rw [comp_apply, ← (hq : q.1 = u)]
  have hpos : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1, 0 < u.1 0 →
      (Orientation.euclidean 3).PreservesAt (-o) (fun v => F (u, v)) 0 := fun u hu =>
    key (sphereOrientation 0) (-o) u (sphereOrientation_zero_toFun_of_pos u hu)
      (hFo (u, ⟨0, mem_closedBall_self zero_le_one⟩))
  have hneg : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1, u.1 0 < 0 →
      (Orientation.euclidean 3).PreservesAt o (fun v => F (u, v)) 0 := fun u hu =>
    key (-sphereOrientation 0) o u (neg_sphereOrientation_zero_toFun_of_neg u hu) (by
      rw [Orientation.neg_prod]
      exact Orientation.preservesAt_neg_left_iff.2 (hFo (u, ⟨0, mem_closedBall_self zero_le_one⟩)))
  let p : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hp : 0 < p.1 0 := by simp [p]
  have hp' : (-p).1 0 < 0 := by simp [p]
  rcases h with rfl | rfl
  · refine ⟨fun j => bif j then -p else p, fun j v => F (bif j then -p else p, v), by simp,
      fun j => hf _, ?_, fun j w => hFS (_, w)⟩
    rintro (_ | _)
    · exact Orientation.preservesAt_neg_left_iff.2 (hpos p hp)
    · exact hneg (-p) hp'
  · refine ⟨fun j => bif j then p else -p, fun j v => F (bif j then p else -p, v), rfl,
      fun j => hf _, ?_, fun j w => hFS (_, w)⟩
    rintro (_ | _)
    · exact (hneg (-p) hp').neg_neg
    · exact hpos p hp

/-- **The balls of a one-handle may be chosen.**  The result of a surgery on a framed zero-sphere
of a connected manifold is the manifold completed by a neck between two small balls next to each
other in any given chart. -/
theorem exists_isNeck_mirrorBalls {M N : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] (h : IsOneHandleSurgery M N)
    {e : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier) {d : ℝ} (hd : 0 < d)
    (ht : closedBall 0 (2 * d) ⊆ e.target) :
    ∃ ρ ∈ Ioo 0 (d / 2), ∃ (i : N.carrier → M.carrier)
      (G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N.carrier),
      IsNeck i G (mirrorBalls e d ρ) ∧
        ∀ x ∉ G '' ({0} ×ˢ univ), N.orientation.PreservesAt M.orientation i x := by
  obtain ⟨-, S, i, B, ⟨g, hgi, hgs, hgd, rfl, hg⟩, hil, hii, hio, hic⟩ := h
  -- the discs of the zero-sphere are pushed to the mirror balls
  obtain ⟨o, ho, heo⟩ : ∃ o, (o = M.orientation ∨ o = -M.orientation) ∧
      (Orientation.euclidean 3).PreservesAt o e.symm 0 := by
    have hl := isLocalDiffeomorphAt_chart_symm he (ht (mem_closedBall_self (by positivity)))
    rcases Orientation.preservesAt_or_neg (Orientation.euclidean 3) M.orientation
      (hl.mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
    exacts [⟨_, Or.inl rfl, h⟩, ⟨_, Or.inr rfl, h⟩]
  obtain ⟨u, f, hu, hf, hfo, hfS⟩ := exists_discs ho S
  have hub := bijective_of_eq_neg hu
  have hf0 : ∀ j, f j 0 = S.toFun (u j, ⟨0, mem_closedBall_self zero_le_one⟩) := fun j =>
    hfS j ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_push he hd ht heo hf hfo fun j k h =>
    hub.1 (congrArg Prod.fst (S.injective' ((hf0 j).symm.trans (h.trans (hf0 k)))))
  have hΦo : M.orientation.Preserves M.orientation Φ := by
    rcases ho with rfl | rfl
    exacts [hΦ, Orientation.preserves_neg_neg_iff.1 hΦ]
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_ball.eventually_iff.1 (eventually_all.2 hΦe)
  obtain ⟨ρ, hρ0, hρ⟩ := exists_between (lt_min (lt_min hε (half_pos hd)) one_pos)
  rw [lt_min_iff, lt_min_iff] at hρ
  have hρd : ρ ∈ Ioo 0 (d / 2) := ⟨hρ0, hρ.1.2⟩
  have hb : ∀ j, ∀ y ∈ ball (0 : E3) 1, mirrorBalls e d ρ j y = Φ (f j (ρ • y)) := by
    intro j y hy
    rw [mirrorBalls_apply]
    refine (hball ?_ j).symm
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg hρ0.le]
    nlinarith [norm_nonneg y]
  -- the neck is a part of the handle
  have hL : Injective (LinearMap.toSpanSingleton ℝ _ (ρ • (u true : EuclideanSpace ℝ (Fin 1)))) :=
    smul_left_injective ℝ (smul_ne_zero hρ0.ne' (ne_zero_of_mem_unit_sphere (u true)))
  let D : (ℝ × sphere (0 : E3) 1) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), (𝓡 1).prod (𝓡 2)⟯
      (EuclideanSpace ℝ (Fin 1) × sphere (0 : E3) 1) :=
    (LinearMap.linearEquivOfInjective _ hL
      (by simp)).toContinuousLinearEquiv.toDiffeomorph.prodCongr (Diffeomorph.refl _ _ _)
  have hD : ∀ s v, D (s, v) = ((ρ * s) • (u true : EuclideanSpace ℝ (Fin 1)), v) := fun s v => by
    rw [mul_comm, mul_smul]
    rfl
  have hDm : MapsTo D (Ioo (-1) 1 ×ˢ univ) (ball 0 1 ×ˢ univ) := by
    rintro ⟨s, v⟩ ⟨hs, -⟩
    rw [hD]
    refine ⟨?_, mem_univ _⟩
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_mul,
      Real.norm_of_nonneg hρ0.le, Real.norm_eq_abs]
    nlinarith [abs_nonneg s, abs_lt.2 hs]
  have hB : (g ∘ D) '' ({0} ×ˢ univ) = g '' ({0} ×ˢ univ) := by
    rw [image_comp]
    congr 1
    ext ⟨x, v⟩
    constructor
    · rintro ⟨⟨s, w⟩, ⟨rfl, -⟩, h⟩
      rw [← h, hD]
      simp
    · rintro ⟨rfl, -⟩
      exact ⟨(0, v), by simp, by simp [hD]⟩
  refine ⟨ρ, hρd, Φ ∘ i, g ∘ D, ?_, ?_⟩
  · refine
      { contMDiffOn_neck := hgs.comp D.contMDiff.contMDiffOn hDm
        bijective_mfderiv_neck := fun q hq => ?_
        injOn_neck := (hgi.mono (prod_mono_left ball_subset_closedBall)).comp D.injective.injOn hDm
        contMDiffOn_ball := fun j y hy =>
          (isLocalDiffeomorphAt_mirrorBalls he ht hρd j hy).contMDiffAt.contMDiffWithinAt
        bijective_mfderiv_ball := fun j y hy =>
          ((isLocalDiffeomorphAt_mirrorBalls he ht hρd j hy).mfderivToContinuousLinearEquiv
            (by simp)).bijective
        injOn_ball := fun j y hy z hz h => (eq_of_mirrorBalls_eq ht hρd hy hz h).2
        disjoint_ball := ?_
        isLocalDiffeomorphOn := ?_
        injOn_compl := ?_
        image_compl := ?_
        apply_neck := fun s hs v => ?_ }
    · rw [mfderiv_comp q (((hgs _ (hDm hq)).contMDiffAt
        ((isOpen_ball.prod isOpen_univ).mem_nhds (hDm hq))).mdifferentiableAt (by simp))
        (D.contMDiff.mdifferentiableAt (by simp))]
      exact (hgd _ (hDm hq)).comp (D.mfderivToContinuousLinearEquiv (by simp) q).bijective
    · rw [Set.disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, h⟩
      exact Bool.false_ne_true (eq_of_mirrorBalls_eq ht hρd hz hy h).1
    · rw [hB]
      exact fun x => IsLocalDiffeomorphAt.comp (𝓡 3) _ (hil x) (Φ.isLocalDiffeomorph _)
    · rw [hB]
      exact Φ.injective.comp_injOn hii
    · rw [hB, image_comp, hic, image_compl_eq (f := Φ) Φ.bijective]
      congr 1
      rw [FramedSphere.Embedding.core, ← range_comp, ← hub.2.range_comp]
      exact congrArg range (funext fun j => by simp [hb j 0 (mem_ball_self one_pos), hf0])
    · have hρs : ρ * s ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hρ0 hs.1, mul_le_one₀ hρ.2.le hs.1.le hs.2.le⟩
      have hw : (ρ * s) • (v : E3) ∈ closedBall (0 : E3) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
          Real.norm_of_nonneg hρs.1.le]
        exact hρs.2
      have hsv : s • (v : E3) ∈ ball (0 : E3) 1 := by
        rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
          Real.norm_of_nonneg hs.1.le]
        exact hs.2
      have key : ∀ j, Φ (i (g ((ρ * s) • (u j : EuclideanSpace ℝ (Fin 1)), v))) =
          mirrorBalls e d ρ j (s • (v : E3)) := fun j => by
        rw [hg (u j) v ⟨_, hw⟩ (ρ * s) hρs rfl, ← hfS, hb j _ hsv, smul_smul]
      refine ⟨?_, ?_⟩
      · rw [← key true, comp_apply, comp_apply, hD]
      · rw [← key false, comp_apply, comp_apply, hD, hu]
        simp
  · rw [hB]
    exact fun x hx => (hΦo (i x)).comp (hio x hx) (Φ.contMDiff.mdifferentiableAt (by simp))
      ((hil ⟨x, hx⟩).mdifferentiableAt (by simp))

end FurtherProofs.InvolutiveCobordism
