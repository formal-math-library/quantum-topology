/-
Small discs across a nowhere zero field, far apart, that every orbit meets.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherProofs.TautFoliation.Discs.Passing
import Canon.Lemmas.FurtherProofs.TautFoliation.Discs.Proofs.VerticalChart
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Radii

/-!
# Small discs far apart that every orbit meets

A closed oriented three-manifold is covered by finitely many large boxes in which a given nowhere
zero field is vertical.  In such a box there is a small chart about each point, of size `r` in the
horizontal directions, and the field is vertical with speed one in it too.  So the points of
`Discs.Passing` are the centres of small discs across the field that every orbit meets soon.

## Main definitions

* `IsLargeBox`: the large boxes;
* `IsSmallDiscs`: the discs of a `RimField.FlowDiscs` have the size `r`.

## Main results

* `IsLargeBox.exists_smallDisc`: a small disc in a large box;
* `exists_smallDiscs`: **small discs far apart that every orbit meets**;
* `exists_forall_two_le`: there are at least two of them.
-/

noncomputable section

open Set Filter Topology Metric
open Canon Canon.MorseDynamics
open FurtherProofs.TautFoliation.RimField (FlowDiscs stretch)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {r : ℝ}

@[simp] theorem stretch_symm_apply_zero (hr : r ≠ 0) (y : Space) :
    (stretch hr).symm y 0 = r * y 0 := rfl

@[simp] theorem stretch_symm_apply_one (hr : r ≠ 0) (y : Space) :
    (stretch hr).symm y 1 = r * y 1 := rfl

@[simp] theorem stretch_symm_apply_two (hr : r ≠ 0) (y : Space) :
    (stretch hr).symm y 2 = y 2 := rfl

theorem det_stretch_symm (hr : r ≠ 0) :
    LinearMap.det ((stretch hr).symm.toLinearEquiv : Space →ₗ[ℝ] Space) = r ^ 2 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positive chart in which the field `X` is vertical, read in the space `E` by `e`.  On the ball
of radius `4 * ρ` the distances are those of `E` up to a factor, and the points near the ball of
radius `ρ` are in the ball of radius `2 * ρ`. -/
structure IsLargeBox (o : Manifold.Orientation (𝓡 3) M) (X : M → Space) (e : M → E)
    (c : OpenPartialHomeomorph M Space) (ρ L δ : ℝ) : Prop where
  mem_maximalAtlas : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M
  vertical : ∀ x ∈ c.source, differential (𝓡 3) (𝓡 3) c x (X x) = EuclideanSpace.single 2 1
  positive : ∀ x ∈ c.source, o.PreservesAt (Manifold.Orientation.euclidean 3) c x
  radius_pos : 0 < ρ
  ball_subset : ball 0 (4 * ρ) ⊆ c.target
  one_le : 1 ≤ L
  dist_le : ∀ y ∈ ball 0 (4 * ρ), ∀ z ∈ ball 0 (4 * ρ),
    dist (e (c.symm y)) (e (c.symm z)) ≤ L * dist y z ∧
      dist y z ≤ L * dist (e (c.symm y)) (e (c.symm z))
  pos : 0 < δ
  mem_ball : ∀ x ∈ c.source, c x ∈ ball 0 ρ → ∀ y, dist (e y) (e x) < δ →
    y ∈ c.source ∧ c y ∈ ball 0 (2 * ρ)

theorem exists_isLargeBox [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    {X : M → Space} {φ : ℝ → M → M} (hφ : IsFlowOf φ X) {e : M → E}
    (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e) (hei : Function.Injective e)
    (hed : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x)) {x : M} (hx : X x ≠ 0) :
    ∃ c ρ L δ, IsLargeBox o X e c ρ L δ ∧ x ∈ c.source ∧ c x = 0 := by
  obtain ⟨c, hc, hxc, hcx, hcX, hco⟩ := exists_verticalChart o hφ hx
  have h0 : (0 : Space) ∈ c.target := hcx ▸ c.map_source hxc
  have hci := contMDiffOn_symm_of_mem_maximalAtlas hc
  have hg : ContDiffAt ℝ ∞ (fun y => e (c.symm y)) 0 :=
    (he.contMDiffAt.comp (0 : Space) (hci.contMDiffAt (c.open_target.mem_nhds h0))).contDiffAt
  have hi : Function.Injective (fderiv ℝ (fun y => e (c.symm y)) 0) := by
    have h1 := (mdifferentiable_chart hc).symm
    have h2 : mfderiv (𝓡 3) 𝓘(ℝ, E) (fun y => e (c.symm y)) (0 : Space) =
        (mfderiv (𝓡 3) 𝓘(ℝ, E) e (c.symm 0)).comp (mfderiv (𝓡 3) (𝓡 3) c.symm (0 : Space)) :=
      mfderiv_comp (0 : Space) (he.mdifferentiableAt (by simp)) (h1.mdifferentiableAt h0)
    rw [← mfderiv_eq_fderiv, h2]
    exact (hed _).comp (h1.mfderiv_injective h0)
  obtain ⟨L, hL, h⟩ := exists_eventually_dist_le (hg.hasStrictFDerivAt (by simp)) hi
  obtain ⟨R, hR, hRL⟩ := Metric.eventually_nhds_iff_ball.1
    (h.and ((c.open_target.eventually_mem h0).prod_nhds (c.open_target.eventually_mem h0)))
  have hb {y z : Space} (hy : y ∈ ball 0 R) (hz : z ∈ ball 0 R) :
      (y, z) ∈ ball ((0 : Space), (0 : Space)) R := by
    rw [← ball_prod_same]
    exact ⟨hy, hz⟩
  have hball : ball 0 R ⊆ c.target := fun y hy => (hRL _ (hb hy hy)).2.1
  have h4 : 4 * (R / 4) = R := by ring
  -- the points near the ball of radius `R / 4`
  obtain ⟨δ, hδ, hd⟩ : ∃ δ > 0, ∀ z ∈ c.symm '' closedBall 0 (R / 4),
      ∀ y ∈ (c.symm '' ball 0 (2 * (R / 4)))ᶜ, δ ≤ dist (e y) (e z) := by
    have h1 : IsCompact (e '' (c.symm '' closedBall 0 (R / 4))) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono
        ((closedBall_subset_ball (by linarith)).trans hball))).image he.continuous
    have h2 : IsClosed (e '' (c.symm '' ball 0 (2 * (R / 4)))ᶜ) := by
      refine ((IsOpen.isClosed_compl ?_).isCompact.image he.continuous).isClosed
      exact c.symm.isOpen_image_of_subset_source isOpen_ball
        ((ball_subset_ball (by linarith)).trans hball)
    obtain ⟨δ, hδ, hd⟩ := Metric.exists_pos_forall_lt_edist h1 h2 (by
      rw [disjoint_image_iff hei, disjoint_compl_right_iff_subset]
      exact image_mono (closedBall_subset_ball (by linarith)))
    refine ⟨δ, hδ, fun z hz y hy => ?_⟩
    have h3 := hd _ (mem_image_of_mem e hz) _ (mem_image_of_mem e hy)
    rw [edist_nndist, ENNReal.coe_lt_coe] at h3
    rw [dist_comm, dist_nndist]
    exact_mod_cast h3.le
  refine ⟨c, R / 4, L, δ, ⟨hc, hcX, hco, by positivity, h4.symm ▸ hball, hL,
    fun y hy z hz => (hRL _ (hb (h4 ▸ hy) (h4 ▸ hz))).1, hδ, fun z hz hzρ y hy => ?_⟩, hxc, hcx⟩
  obtain ⟨u, hu, rfl⟩ : y ∈ c.symm '' ball 0 (2 * (R / 4)) := by
    by_contra h1
    exact (hd z ⟨c z, ball_subset_closedBall hzρ, c.left_inv hz⟩ y h1).not_gt hy
  have hut := hball (ball_subset_ball (by linarith) hu)
  rw [c.right_inv hut]
  exact ⟨c.map_target hut, hu⟩

/-- The part of a chart about a small disc. -/
def thickDisc (r : ℝ) : Set Space := {y | y 0 ^ 2 + y 1 ^ 2 < 9 ∧ |y 2| < r}

theorem isOpen_thickDisc (r : ℝ) : IsOpen (thickDisc r) := by
  have hc : ∀ l, Continuous fun y : Space => y l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
  exact (isOpen_lt (((hc 0).pow 2).add ((hc 1).pow 2)) continuous_const).inter
    (isOpen_lt (hc 2).abs continuous_const)

theorem norm_stretch_lt {r : ℝ} (hr : 0 < r) {y : Space} (hy : y ∈ thickDisc r) :
    ‖(stretch hr.ne').symm y‖ < 4 * r := by
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [stretch_symm_apply_zero, stretch_symm_apply_one, stretch_symm_apply_two,
    Real.norm_eq_abs, sq_abs]
  have h1 := sq_lt_sq' (abs_lt.1 hy.2).1 (abs_lt.1 hy.2).2
  have h2 := mul_lt_mul_of_pos_left hy.1 (pow_pos hr 2)
  nlinarith

omit [NormedSpace ℝ E] in
/-- A small chart about a point of a large box. -/
theorem IsLargeBox.exists_smallChart {o : Manifold.Orientation (𝓡 3) M} {X : M → Space} {e : M → E}
    {c : OpenPartialHomeomorph M Space} {ρ L δ : ℝ} (h : IsLargeBox o X e c ρ L δ) {p : M}
    (hp : c p ∈ ball 0 ρ) {r : ℝ} (hr : 0 < r) (hrρ : 4 * r ≤ ρ) :
    ∃ χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, χ.target = thickDisc r ∧
      (∀ x, x ∈ χ.source ↔ x ∈ c.source ∧ ∃ y ∈ thickDisc r, c x = c p + (stretch hr.ne').symm y) ∧
      (∀ x ∈ χ.source, c x = c p + (stretch hr.ne').symm (χ x)) ∧
      (∀ x ∈ χ.source, ∀ v, differential (𝓡 3) (𝓡 3) c x v =
        (stretch hr.ne').symm (differential (𝓡 3) (𝓡 3) χ x v)) ∧
      ∀ x ∈ χ.source, o.PreservesAt (Manifold.Orientation.euclidean 3) χ x := by
  set T : Space ≃ₜ Space :=
    (stretch hr.ne').symm.toHomeomorph.trans (Homeomorph.addLeft (c p)) with hT
  have hTa : ∀ y, T y = c p + (stretch hr.ne').symm y := fun y => rfl
  have hTt : ∀ y ∈ thickDisc r, T y ∈ c.target := fun y hy => h.ball_subset (by
    rw [hTa, mem_ball_zero_iff]
    have h1 := norm_add_le (c p) ((stretch hr.ne').symm y)
    have h2 := norm_stretch_lt hr hy
    rw [mem_ball_zero_iff] at hp
    linarith)
  have hTs : ContDiff ℝ ∞ T := contDiff_const.add (stretch hr.ne').symm.contDiff
  have hTi : ContDiff ℝ ∞ T.symm :=
    (stretch hr.ne').contDiff.comp (contDiff_const.add contDiff_id)
  obtain ⟨K, hKs, hK, hKi⟩ : ∃ K : OpenPartialHomeomorph Space M, K.source = thickDisc r ∧
      (∀ y, K y = c.symm (T y)) ∧ ∀ x, K.symm x = T.symm (c x) := by
    refine ⟨(T.toOpenPartialHomeomorph.restrOpen _ (isOpen_thickDisc r)).trans c.symm, ?_,
      fun y => rfl, fun x => rfl⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source]
    ext y
    simp only [Homeomorph.toOpenPartialHomeomorph_source, univ_inter]
    exact ⟨fun hy => hy.1, fun hy => ⟨hy, hTt y hy⟩⟩
  have hsrc : ∀ x, x ∈ K.target ↔ x ∈ c.source ∧ ∃ y ∈ thickDisc r, c x = T y := fun x => by
    constructor
    · intro hx
      have h1 := K.map_target hx
      rw [hKs] at h1
      have h2 := K.right_inv hx
      rw [hK] at h2
      exact ⟨h2 ▸ c.map_target (hTt _ h1), _, h1, by rw [← h2, c.right_inv (hTt _ h1), h2]⟩
    · rintro ⟨hx, y, hy, hxy⟩
      have h1 := K.map_source (hKs ▸ hy)
      rwa [hK, ← hxy, c.left_inv hx] at h1
  have hcx : ∀ x ∈ K.target, c x = c p + (stretch hr.ne').symm (K.symm x) := fun x hx => by
    rw [← hTa, hKi, T.apply_symm_apply]
  have hχ : K.symm ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := by
    refine K.symm.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact ((hTi.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas
        h.mem_maximalAtlas)).mono fun x hx => ((hsrc x).1 hx).1).congr fun x _ => hKi x
    · exact ((contMDiffOn_symm_of_mem_maximalAtlas h.mem_maximalAtlas).comp
        hTs.contMDiff.contMDiffOn fun y hy => hTt y (hKs.subset hy)).congr fun y _ => hK y
  -- the old chart is the stretched new one
  have hev : ∀ x ∈ K.target, (fun x => T (K.symm x)) =ᶠ[𝓝 x] c := fun x hx => by
    filter_upwards [K.open_target.mem_nhds hx] with y hy using (hcx y hy).symm
  have hTd : ∀ y, HasMFDerivAt (𝓡 3) (𝓡 3) T y ((stretch hr.ne').symm : Space →L[ℝ] Space) :=
    fun _ => ((stretch hr.ne').symm.hasFDerivAt.const_add (c p)).hasMFDerivAt
  have hKd : ∀ x ∈ K.target, MDifferentiableAt (𝓡 3) (𝓡 3) K.symm x := fun x hx =>
    (mdifferentiable_chart hχ).mdifferentiableAt hx
  refine ⟨K.symm, hχ, hKs, hsrc, hcx, fun x hx v => ?_, fun x hx => ?_⟩
  · exact congrArg (fun A : Space →L[ℝ] Space => A v) ((hev x hx).mfderiv_eq.symm.trans
      ((hTd _).comp x (hKd x hx).hasMFDerivAt).mfderiv)
  · refine Manifold.Orientation.PreservesAt.of_comp_left (g := T) (f := K.symm)
      (o'' := Manifold.Orientation.euclidean 3)
        ⟨(stretch hr.ne').symm.toLinearEquiv, fun v => ?_, ?_⟩
        ((h.positive x ((hsrc x).1 hx).1).congr_of_eventuallyEq (hev x hx).symm)
        (hTd _).mdifferentiableAt (hKd x hx)
    · rw [(hTd _).mfderiv]
      rfl
    · exact (Manifold.Orientation.PreservesAt.reindex_map_eq_self_iff (V := Space)
        (stretch hr.ne').symm.toLinearEquiv rfl _).2 (by rw [det_stretch_symm]; positivity)

omit [NormedSpace ℝ E] in
/-- In a large box the orbits are vertical lines. -/
theorem IsLargeBox.chart_flow [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {X : M → Space}
    {φ : ℝ → M → M} (hφ : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) {e : M → E}
    {c : OpenPartialHomeomorph M Space} {ρ L δ : ℝ} (h : IsLargeBox o X e c ρ L δ) {x : M}
    (hx : x ∈ c.source) (hxρ : c x ∈ ball 0 (2 * ρ)) {t : ℝ} (ht : |t| ≤ ρ) :
    φ t x ∈ c.source ∧ c (φ t x) = c x + t • EuclideanSpace.single 2 1 := by
  have hline : ∀ s : ℝ, |s| ≤ ρ → c x + s • EuclideanSpace.single 2 1 ∈ c.target := fun s hs => by
    refine h.ball_subset (mem_ball_zero_iff.2 ?_)
    have h1 := norm_add_le (c x) (s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h1
    linarith [mem_ball_zero_iff.1 hxρ, h.radius_pos]
  have key : ∀ a b : ℝ, a ≤ b → |a| ≤ ρ → |b| ≤ ρ →
      φ (b - a) (c.symm (c x + a • EuclideanSpace.single 2 1)) =
        c.symm (c x + b • EuclideanSpace.single 2 1) := fun a b hab ha hb =>
    RimField.flow_symm h.mem_maximalAtlas hX hφ (W := fun _ => EuclideanSpace.single 2 1)
      h.vertical (g := fun τ => c x + τ • EuclideanSpace.single 2 1)
      (fun τ => by
        simpa using ((hasDerivAt_id τ).smul_const
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add (c x)) hab
      fun τ hτ => hline τ (abs_le.2 ⟨(abs_le.1 ha).1.trans hτ.1, hτ.2.trans (abs_le.1 hb).2⟩)
  have h1 : φ t x = c.symm (c x + t • EuclideanSpace.single 2 1) := by
    have h0 : |(0 : ℝ)| ≤ ρ := by simpa using h.radius_pos.le
    rcases le_total 0 t with h2 | h2
    · have := key 0 t h2 h0 ht
      rwa [zero_smul, add_zero, c.left_inv hx, sub_zero] at this
    · have := key t 0 h2 ht h0
      rw [zero_smul, add_zero, c.left_inv hx, zero_sub] at this
      have h3 := congrArg (φ t) this
      rw [← hφ.map_add, add_neg_cancel, hφ.map_zero] at h3
      exact h3.symm
  rw [h1, c.right_inv (hline t ht)]
  exact ⟨c.map_target (hline t ht), rfl⟩

theorem norm_stretch_le {r : ℝ} (hr : 0 < r) (y : Space) :
    ‖(stretch hr.ne').symm y‖ ≤ r * ‖y‖ + |y 2| := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have h1 := EuclideanSpace.norm_sq_eq y
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at h1
  simp only [stretch_symm_apply_zero, stretch_symm_apply_one, stretch_symm_apply_two,
    Real.norm_eq_abs, sq_abs] at h1 ⊢
  have h2 : 0 ≤ r * ‖y‖ * |y 2| := by positivity
  nlinarith [sq_abs (y 2), mul_nonneg (sq_nonneg r) (sq_nonneg (y 2))]

/-- **A small disc in a large box.** -/
theorem IsLargeBox.exists_smallDisc [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {X : M → Space}
    {φ : ℝ → M → M} (hφ : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) {e : M → E}
    (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    {c : OpenPartialHomeomorph M Space} {ρ L δ : ℝ} (h : IsLargeBox o X e c ρ L δ) {p : M}
    (hp : p ∈ c.source) (hpρ : c p ∈ ball 0 ρ) {r : ℝ} (hr : 0 < r) (hrρ : 4 * r ≤ ρ) :
    ∃ χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, χ.target = thickDisc r ∧
      (∀ x ∈ χ.source, differential (𝓡 3) (𝓡 3) χ x (X x) = EuclideanSpace.single 2 1) ∧
      (∀ x ∈ χ.source, o.PreservesAt (Manifold.Orientation.euclidean 3) χ x) ∧
      (∀ x ∈ χ.source, ∀ v : Space, ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖ ≤
        L * (r * ‖differential (𝓡 3) (𝓡 3) χ x v‖ + |differential (𝓡 3) (𝓡 3) χ x v 2|)) ∧
      (∀ x ∈ χ.source, dist (e x) (e p) ≤ L * (4 * r)) ∧
      (∀ x ∈ χ.source, ∀ t, |t| ≤ ρ → φ t x ∈ χ.source →
        χ (φ t x) = χ x + t • EuclideanSpace.single 2 1) ∧
      ∀ ε ∈ Ioc 0 1, ∀ y, dist (e y) (e p) < δ → L * dist (e y) (e p) ≤ ε * r →
        ∃ t, |t| ≤ ε * r ∧ φ t y ∈ χ.source ∧ χ (φ t y) 2 = 0 ∧
          χ (φ t y) 0 ^ 2 + χ (φ t y) 1 ^ 2 ≤ ε ^ 2 := by
  obtain ⟨χ, hχ, htgt, hsrc, hcx, hd, hpos⟩ := h.exists_smallChart hpρ hr hrρ
  have hb : ∀ x ∈ χ.source, c x ∈ ball 0 (2 * ρ) ∧ dist (c x) (c p) < 4 * r := fun x hx => by
    have h1 := norm_stretch_lt hr (htgt ▸ χ.map_source hx)
    have h2 := norm_add_le (c p) ((stretch hr.ne').symm (χ x))
    rw [← hcx x hx] at h2
    rw [dist_eq_norm, hcx x hx, add_sub_cancel_left, ← hcx x hx, mem_ball_zero_iff]
    exact ⟨by linarith [mem_ball_zero_iff.1 hpρ], h1⟩
  have hinj : ∀ {y z : Space}, (stretch hr.ne').symm y = (stretch hr.ne').symm z → y = z :=
    fun hyz => (stretch hr.ne').symm.injective hyz
  have hsingle : ∀ t : ℝ, (stretch hr.ne').symm (t • EuclideanSpace.single 2 1) =
      t • EuclideanSpace.single 2 1 := fun t => by
    ext l
    fin_cases l <;> simp [stretch]
  have h24 : ball (0 : Space) (2 * ρ) ⊆ ball 0 (4 * ρ) :=
    ball_subset_ball (by linarith [h.radius_pos])
  have h14 : ball (0 : Space) ρ ⊆ ball 0 (4 * ρ) :=
    ball_subset_ball (by linarith [h.radius_pos])
  refine ⟨χ, hχ, htgt, fun x hx => hinj ?_, hpos, fun x hx v => ?_, fun x hx => ?_,
    fun x hx t ht htx => hinj ?_, fun ε hε y hyδ hy => ?_⟩
  · rw [← hd x hx, h.vertical x ((hsrc x).1 hx).1]
    simpa using (hsingle 1).symm
  · have hxc := ((hsrc x).1 hx).1
    have hg : MDifferentiableAt 𝓘(ℝ, Space) 𝓘(ℝ, E) (fun y => e (c.symm y)) (c x) :=
      MDifferentiableAt.comp (c x) (he.mdifferentiableAt (by simp))
        ((mdifferentiable_chart h.mem_maximalAtlas).symm.mdifferentiableAt (c.map_source hxc))
    have h1 : ‖fderiv ℝ (fun y => e (c.symm y)) (c x)‖ ≤ L := by
      have h2 := hg.differentiableAt.hasFDerivAt.le_of_lipschitzOn (s := ball 0 (4 * ρ))
        (C := ⟨L, by linarith [h.one_le]⟩) (isOpen_ball.mem_nhds (h24 (hb x hx).1))
        (LipschitzOnWith.of_dist_le_mul fun y hy z hz => (h.dist_le y hy z hz).1)
      exact h2
    have h2 : differential (𝓡 3) 𝓘(ℝ, E) e x v =
        fderiv ℝ (fun y => e (c.symm y)) (c x) (differential (𝓡 3) (𝓡 3) c x v) := by
      have h3 : (fun x => e (c.symm (c x))) =ᶠ[𝓝 x] e := by
        filter_upwards [c.open_source.mem_nhds hxc] with y hy
        rw [c.left_inv hy]
      rw [← mfderiv_eq_fderiv]
      exact congrArg (fun A : Space →L[ℝ] E => A v) (h3.mfderiv_eq.symm.trans
        (mfderiv_comp (g := fun y => e (c.symm y)) (f := c) x hg
          ((mdifferentiable_chart h.mem_maximalAtlas).mdifferentiableAt hxc)))
    rw [h2, hd x hx]
    refine (ContinuousLinearMap.le_of_opNorm_le _ h1 _).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_stretch_le hr _) (by linarith [h.one_le])
  · have h1 := (h.dist_le _ (h24 (hb x hx).1) _ (h14 hpρ)).1
    rw [c.left_inv ((hsrc x).1 hx).1, c.left_inv hp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hb x hx).2.le (by linarith [h.one_le]))
  · have h1 := (h.chart_flow hφ hX ((hsrc x).1 hx).1 (hb x hx).1 ht).2
    rw [hcx x hx, hcx _ htx, add_assoc, add_left_cancel_iff] at h1
    rw [h1, map_add, hsingle]
  · obtain ⟨hyc, hyρ⟩ := h.mem_ball p hp hpρ y hyδ
    have h1 := (h.dist_le _ (h24 hyρ) _ (h14 hpρ)).2
    rw [c.left_inv hyc, c.left_inv hp] at h1
    have h2 : ‖c p - c y‖ ≤ ε * r := by
      rw [← dist_eq_norm, dist_comm]
      exact h1.trans hy
    have h3 : |c p 2 - c y 2| ≤ ε * r := by simpa using (PiLp.norm_apply_le (c p - c y) 2).trans h2
    have h4 : ε * r ≤ r := mul_le_of_le_one_left hr.le hε.2
    obtain ⟨h5, h6⟩ := h.chart_flow hφ hX hyc hyρ (t := c p 2 - c y 2) (by linarith)
    set u : Space := !₂[r⁻¹ * (c y 0 - c p 0), r⁻¹ * (c y 1 - c p 1), 0] with hu
    have h7 : c (φ (c p 2 - c y 2) y) = c p + (stretch hr.ne').symm u := by
      rw [h6]
      ext l
      fin_cases l <;> simp [stretch, hu, hr.ne']
    have h8 : u 0 ^ 2 + u 1 ^ 2 ≤ ε ^ 2 := by
      have h9 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h9
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at h9
      have h10 : u 0 ^ 2 + u 1 ^ 2 = ((c p 0 - c y 0) ^ 2 + (c p 1 - c y 1) ^ 2) / r ^ 2 := by
        simp only [hu, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp
        ring
      rw [h10, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (c p 2 - c y 2)]
    have h9 : φ (c p 2 - c y 2) y ∈ χ.source := by
      refine (hsrc _).2 ⟨h5, u, ⟨?_, ?_⟩, h7⟩
      · have := pow_le_one₀ (n := 2) hε.1.le hε.2
        linarith
      · simpa [hu] using hr
    have h10 : χ (φ (c p 2 - c y 2) y) = u := hinj (add_left_cancel ((hcx _ h9).symm.trans h7))
    exact ⟨_, h3, h9, by rw [h10]; rfl, by rwa [h10]⟩

/-- The discs of `D` are small: as seen in the space `E`, the charts have the size `r`, the first
two coordinates being of this scale and the height not scaled.  The charts are positive, and an
orbit that is in a chart twice within the time `τ₀` has not left its vertical line. -/
structure IsSmallDiscs {N : ℕ} (o : Manifold.Orientation (𝓡 3) M) (e : M → E) (L τ₀ r : ℝ)
    (D : FlowDiscs M N) : Prop where
  halfHeight_le : D.halfHeight ≤ r
  positive : ∀ i, ∀ x ∈ (D.chart i).source,
    o.PreservesAt (Manifold.Orientation.euclidean 3) (D.chart i) x
  norm_differential_le : ∀ i, ∀ x ∈ (D.chart i).source, ∀ v : Space,
    ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖ ≤ L * (r * ‖differential (𝓡 3) (𝓡 3) (D.chart i) x v‖ +
      |differential (𝓡 3) (𝓡 3) (D.chart i) x v 2|)
  dist_le : ∀ i, ∀ x ∈ (D.chart i).source, ∀ y ∈ (D.chart i).source, dist (e x) (e y) ≤ L * r
  chart_flow : ∀ i, ∀ x ∈ (D.chart i).source, ∀ t, |t| ≤ τ₀ → D.flow t x ∈ (D.chart i).source →
    D.chart i (D.flow t x) = D.chart i x + t • EuclideanSpace.single 2 1

/-- The discs stay small when their radii are changed. -/
theorem IsSmallDiscs.withRadii {N : ℕ} {o : Manifold.Orientation (𝓡 3) M} {e : M → E} {L τ₀ r : ℝ}
    {D : FlowDiscs M N} (h : IsSmallDiscs o e L τ₀ r D) (hL : 0 ≤ L) (hr : 0 ≤ r) {s : Fin N → ℝ}
    (hs : ∀ i, s i ∈ Ioo (1 / 2) 1) : IsSmallDiscs o e L τ₀ r (D.withRadii s hs) := by
  have h0 i : s i ≠ 0 := (half_pos one_pos |>.trans (hs i).1).ne'
  have hd : ∀ i, ∀ x ∈ (D.chart i).source, ∀ v, differential (𝓡 3) (𝓡 3) (D.chart i) x v =
      (stretch (h0 i)).symm (differential (𝓡 3) (𝓡 3) ((D.withRadii s hs).chart i) x v) :=
    fun i x hx v => by
      have h1 : differential (𝓡 3) (𝓡 3) ((D.withRadii s hs).chart i) x =
          ((stretch (h0 i) : Space →L[ℝ] Space)).comp (differential (𝓡 3) (𝓡 3) (D.chart i) x) :=
        ((stretch (h0 i)).hasFDerivAt.hasMFDerivAt.comp x
          ((mdifferentiable_chart (D.chart_mem i)).mdifferentiableAt hx).hasMFDerivAt).mfderiv
      rw [h1]
      exact ((stretch (h0 i)).symm_apply_apply _).symm
  refine ⟨h.halfHeight_le, fun i x hx => ?_, fun i x hx v => ?_, h.dist_le,
    fun i x hx t ht hxt => ?_⟩
  · refine Manifold.Orientation.PreservesAt.of_comp_left (g := (stretch (h0 i)).symm)
      (o'' := Manifold.Orientation.euclidean 3)
        ⟨(stretch (h0 i)).symm.toLinearEquiv, fun v => ?_, ?_⟩
        ((h.positive i x hx).congr_of_eventuallyEq (.of_forall fun y => ?_))
        (stretch (h0 i)).symm.differentiableAt.mdifferentiableAt
        ((mdifferentiable_chart ((D.withRadii s hs).chart_mem i)).mdifferentiableAt hx)
    · rw [(stretch (h0 i)).symm.hasFDerivAt.hasMFDerivAt.mfderiv]
      rfl
    · exact (Manifold.Orientation.PreservesAt.reindex_map_eq_self_iff (V := Space)
        (stretch (h0 i)).symm.toLinearEquiv rfl _).2 (by
          rw [det_stretch_symm]
          exact pow_pos (half_pos one_pos |>.trans (hs i).1) 2)
    · exact ((stretch (h0 i)).symm_apply_apply (D.chart i y)).symm
  · refine (h.norm_differential_le i x hx v).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [hd i x hx v, stretch_symm_apply_two]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hr) le_rfl
    set w := differential (𝓡 3) (𝓡 3) ((D.withRadii s hs).chart i) x v
    have h1 : s i ^ 2 ≤ 1 := pow_le_one₀ (by linarith [(hs i).1]) (hs i).2.le
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [stretch_symm_apply_zero, stretch_symm_apply_one, stretch_symm_apply_two,
      Real.norm_eq_abs, sq_abs, mul_pow]
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  · refine (congrArg (stretch (h0 i)) (h.chart_flow i x hx t ht hxt)).trans ?_
    rw [map_add]
    refine congrArg _ ?_
    ext l
    fin_cases l <;> simp [stretch]

/-- **Small discs far apart that every orbit meets.**  For a nowhere zero field on a closed oriented
three-manifold there are disjoint small discs, as far apart as one likes in proportion to their
size, such that every orbit passes near the centre of a disc within any given time. -/
theorem exists_smallDiscs [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    {X : M → Space} {φ : ℝ → M → M} (hφ : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hX0 : ∀ x, X x ≠ 0) {e : M → E} (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hei : Function.Injective e)
    (hed : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x)) :
    ∃ L > 0, ∃ τ₀ > 0, ∀ C > 0, ∀ τ > 0, ∀ η > 0, ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
      ∃ (N : ℕ) (D : FlowDiscs M N), D.field = X ∧ D.flow = φ ∧ IsSmallDiscs o e L τ₀ r D ∧
        (∀ i j, i ≠ j → ∀ x ∈ (D.chart i).source, ∀ y ∈ (D.chart j).source,
          C * r ≤ dist (e x) (e y)) ∧
        ∀ x, ∃ t ∈ Icc 0 τ, ∃ i, φ t x ∈ (D.chart i).source ∧ D.chart i (φ t x) 2 = 0 ∧
          D.chart i (φ t x) 0 ^ 2 + D.chart i (φ t x) 1 ^ 2 ≤ η ^ 2 := by
  choose c ρ L δ hc hxc hcx using fun x => exists_isLargeBox o hφ he hei hed (hX0 x)
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => (c x).source ∩ c x ⁻¹' ball 0 (ρ x)) fun x _ => by
      refine ((c x).isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hxc x, ?_⟩
      rw [mem_preimage, hcx]
      exact mem_ball_self (hc x).radius_pos
  obtain ⟨L₀, hL₀⟩ := (insert 1 (s.image L)).exists_le
  simp only [Finset.mem_insert, Finset.mem_image, forall_eq_or_imp, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at hL₀
  obtain ⟨ρ₀, hρ₀, hρ0⟩ := (((Filter.eventually_all_finset s).2 fun x _ =>
    Ioo_mem_nhdsGT (lt_min (hc x).radius_pos (hc x).pos)).and self_mem_nhdsWithin).exists
  have hL1 : 0 < L₀ := by linarith [hL₀.1]
  refine ⟨8 * L₀, by positivity, ρ₀, hρ0, fun C hC τ hτ η hη => ?_⟩
  obtain ⟨ε, hε, hεη, hε1⟩ : ∃ ε > 0, ε ≤ η ∧ ε ≤ 1 :=
    ⟨min η 1, lt_min hη one_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨r₁, hr₁, hP⟩ := exists_finite_passing (Z := M) (J := 𝓡 3) he hed
    (F := fun p : ℝ × M => φ p.1 p.2) (C := (C + 8 * L₀) * L₀ / ε) (T := τ / 4) isCompact_univ
    (fun z _ => hφ.contMDiff.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
    (fun z _ => by
      rw [(hφ.isIntegralCurve z 0).mfderiv]
      intro h0
      have h1 : (1 : ℝ) • X (φ 0 z) = 0 := h0
      rw [one_smul, hφ.map_zero] at h1
      exact hX0 z h1) (by positivity) (by positivity)
  refine ⟨min r₁ (min (ρ₀ / 4) (τ / 4)), lt_min hr₁ (lt_min (div_pos hρ0 four_pos)
    (div_pos hτ four_pos)), fun r hr => ?_⟩
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨hr1, hrρ, hrτ⟩ : r < r₁ ∧ r < ρ₀ / 4 ∧ r < τ / 4 := by simpa using hr1
  have hr' : ε * r / L₀ ≤ r := by
    rw [div_le_iff₀ hL1]
    nlinarith [hL₀.1]
  obtain ⟨P, hPf, hPC, hPh⟩ := hP (ε * r / L₀) ⟨by positivity, hr'.trans_lt hr1⟩
  have hbox : ∀ p : M, ∃ x ∈ s, p ∈ (c x).source ∧ c x p ∈ ball 0 (ρ x) := fun p => by
    obtain ⟨x, hx, h1⟩ := mem_iUnion₂.1 (hs (mem_univ p))
    exact ⟨x, hx, h1⟩
  choose b hbs hbc hbρ using hbox
  choose χ hχ hχt hχv hχp hχn hχd hχf hχh using fun p => (hc (b p)).exists_smallDisc hφ hX he
    (hbc p) (hbρ p) hr0 (by linarith [(hρ₀ _ (hbs p)).2.trans_le (min_le_left _ _)])
  have := hPf.to_subtype
  let q := (Finite.equivFin P).symm
  have hLb : ∀ p, L (b p) ≤ L₀ := fun p => hL₀.2 _ (hbs p)
  have hdist : ∀ p, ∀ x ∈ (χ p).source, dist (e x) (e p) ≤ L₀ * (4 * r) := fun p x hx =>
    (hχd p x hx).trans (mul_le_mul_of_nonneg_right (hLb p) (by positivity))
  have hsep : ∀ i j, i ≠ j → ∀ x ∈ (χ (q i)).source, ∀ y ∈ (χ (q j)).source,
      C * r ≤ dist (e x) (e y) := fun i j hij x hx y hy => by
    have h1 := hPC (q i).2 (q j).2 fun h => hij (q.injective (Subtype.ext h))
    have h4 : (C + 8 * L₀) * L₀ / ε * (ε * r / L₀) = (C + 8 * L₀) * r := by field_simp
    rw [h4] at h1
    have h2 := dist_triangle4 (e (q i)) (e x) (e y) (e (q j))
    rw [dist_comm (e (q i)) (e x)] at h2
    linarith [hdist _ x hx, hdist _ y hy]
  let D : FlowDiscs M (Nat.card P) :=
    { field := X
      flow := φ
      chart := fun i => χ (q i)
      halfHeight := r / 2
      isFlow := hφ
      contMDiff_field := hX
      chart_mem := fun i => hχ _
      disjoint := fun i j hij => disjoint_left.2 fun x hx hy => by
        have := hsep i j hij x hx x hy
        rw [dist_self] at this
        exact this.not_gt (by positivity)
      vertical := fun i => hχv _
      halfHeight_pos := by positivity
      disc_subset := fun i y hy => by
        rw [hχt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩ }
  refine ⟨_, D, rfl, rfl, ⟨?_, fun i => hχp _, fun i x hx v => ?_, fun i x hx y hy => ?_,
    fun i x hx t ht => hχf _ x hx t ?_⟩, hsep, fun x => ?_⟩
  · exact half_le_self hr0.le
  · exact (hχn _ x hx v).trans (mul_le_mul_of_nonneg_right (by linarith [hLb (q i)])
      (by positivity))
  · linarith [dist_triangle_right (e x) (e y) (e (q i)), hdist _ x hx, hdist _ y hy]
  · exact ht.trans ((hρ₀ _ (hbs _)).2.le.trans (min_le_left _ _))
  · obtain ⟨t, ht, p, hp, h1⟩ := hPh (φ (τ / 2) x) (mem_univ _)
    have h2 := (hρ₀ _ (hbs p)).2.trans_le (min_le_right _ _)
    have h3 : L (b p) * dist (e (φ t (φ (τ / 2) x))) (e p) ≤ ε * r := by
      refine (mul_le_mul (hLb p) h1 dist_nonneg hL1.le).trans_eq ?_
      field_simp
    obtain ⟨t', ht', h4, h5, h6⟩ := hχh p ε ⟨hε, hε1⟩ _ (h1.trans_lt (by linarith)) h3
    rw [← hφ.map_add, ← hφ.map_add] at h4 h5 h6
    have h7 := abs_le.1 (ht'.trans (mul_le_of_le_one_left hr0.le hε1))
    refine ⟨t' + t + τ / 2, ⟨by linarith [ht.1, h7.1], by linarith [ht.2, h7.2]⟩,
      q.symm ⟨p, hp⟩, ?_⟩
    simp only [D, q.apply_symm_apply]
    exact ⟨h4, h5, h6.trans (pow_le_pow_left₀ hε.le hεη 2)⟩

omit [NormedSpace ℝ E] in
/-- Small discs that every orbit meets soon are more than one. -/
theorem exists_forall_two_le [Nonempty M] {X : M → Space} {φ : ℝ → M → M} (hφ : IsFlowOf φ X)
    {e : M → E} (he : Continuous e) (hei : Function.Injective e) {L : ℝ} (hL : 0 < L) :
    ∃ τ > 0, ∃ r₀ > 0, ∀ r < r₀, ∀ (N : ℕ) (S : Fin N → Set M),
      (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, dist (e x) (e y) ≤ L * r) →
        (∀ x, ∃ t ∈ Icc 0 τ, ∃ i, φ t x ∈ S i) → 2 ≤ N := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨y, hy⟩ : ∃ y, y ≠ x := by
    obtain ⟨z, hz, hzx⟩ := (((chartAt Space x).open_target.eventually_mem
      (mem_chart_target Space x)).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (a := chartAt Space x x) (s := {chartAt Space x x}ᶜ))).exists
    refine ⟨(chartAt Space x).symm z, fun h => hzx ?_⟩
    rw [mem_singleton_iff, ← (chartAt Space x).right_inv hz, h]
  have hd : 0 < dist (e x) (e y) := dist_pos.2 (hei.ne hy.symm)
  have h1 : ∀ z, ∀ᶠ t in 𝓝 (0 : ℝ), dist (e (φ t z)) (e z) < dist (e x) (e y) / 4 := fun z => by
    have h2 : Continuous fun t => e (φ t z) :=
      he.comp (hφ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
    have h3 := (h2.tendsto 0).eventually (ball_mem_nhds _ (show 0 < dist (e x) (e y) / 4 by
      positivity))
    rwa [hφ.map_zero] at h3
  obtain ⟨τ, hτ, h2⟩ := Metric.eventually_nhds_iff_ball.1 ((h1 x).and (h1 y))
  refine ⟨τ / 2, half_pos hτ, dist (e x) (e y) / (2 * L), by positivity, fun r hr N S hS h => ?_⟩
  by_contra! hN
  obtain ⟨t, ht, i, hi⟩ := h x
  obtain ⟨s, hs, j, hj⟩ := h y
  obtain rfl : i = j := by omega
  have hball : ∀ u ∈ Icc 0 (τ / 2), u ∈ ball (0 : ℝ) τ := fun u hu => by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hu.1]
    linarith [hu.2]
  have h3 := (h2 t (hball t ht)).1
  have h4 := (h2 s (hball s hs)).2
  have h5 := hS i _ hi _ hj
  have h6 := dist_triangle4 (e x) (e (φ t x)) (e (φ s y)) (e y)
  have h7 : L * r < dist (e x) (e y) / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hr
    linarith
  linarith [dist_comm (e x) (e (φ t x))]

end FurtherProofs.TautFoliation
