/-
Limits of functions with simple poles on a surface whose hole closes.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.RigidPoints
import Canon.Lemmas.StableMappingClass.Moduli.Charts.FamilyLimit.Averages

/-!
# Functions off a closing disc

Consider functions on a compact Riemann surface with simple poles at given points, defined off the
closed disc of radius `ε` of a chart, as `ε` tends to zero.  If they are bounded on the body of the
surface, off discs about the poles and the centre of the chart, and in the neck, they converge
along ultrafilters to a function with simple poles on the whole surface.  So when the poles are
rigid the limit is a constant.

## Main definitions

* `FurtherTheory.FloerNaturality.Placement.IsOffDisc`: the functions.
* `FurtherTheory.FloerNaturality.Placement.body`: the body.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_tendsto_const`: the limit is constant.
-/

open Filter Set Topology Function Metric Asymptotics StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

/-- A holomorphic function on a closed disc without its centre, where it has at most a simple
pole, is bounded by its bound on the circle. -/
theorem norm_le_of_pole {h : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hd : ∀ v ∈ closedBall c r, v ≠ c → DifferentiableAt ℂ h v)
    (hO : IsBigO (𝓝[≠] c) (fun v => (v - c) * h v) fun _ => (1 : ℂ))
    (hM : ∀ v ∈ sphere c r, ‖h v‖ ≤ M) {v : ℂ} (hv : v ∈ closedBall c r) (hvc : v ≠ c) :
    ‖v - c‖ * ‖h v‖ ≤ r * M := by
  set H₀ : ℂ → ℂ := fun w => (w - c) * h w
  have hd₀ : ∀ w ∈ closedBall c r, w ≠ c → DifferentiableAt ℂ H₀ w := fun w hw hwc =>
    (differentiableAt_id.sub_const c).mul (hd w hw hwc)
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] c) fun w => ‖H₀ w - H₀ c‖ := by
    obtain ⟨C, hC⟩ := isBigO_iff.1 hO
    refine ⟨C + ‖H₀ c‖, eventually_map.2 (hC.mono fun w hw => ?_)⟩
    exact (norm_sub_le _ _).trans (add_le_add_left (by simpa [H₀] using hw) _)
  set H := update H₀ c (limUnder (𝓝[≠] c) H₀)
  have hne : ∀ w, w ≠ c → H w = H₀ w := fun w hw => update_of_ne hw _ _
  have hball : DifferentiableOn ℂ H (ball c r) :=
    Complex.differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds c hr)
      (fun w hw => (hd₀ w (ball_subset_closedBall hw.1) hw.2).differentiableWithinAt)
      hb.isLittleO_sub_self_inv
  have hcont : ContinuousOn H (closedBall c r) := fun w hw => by
    by_cases hwc : w = c
    · subst hwc
      exact (hball.differentiableAt (ball_mem_nhds w hr)).continuousAt.continuousWithinAt
    · refine ((hd₀ w hw hwc).continuousAt.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [eventually_ne_nhds hwc] with y hy using hne y hy
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le (C := r * M) isBounded_ball
    (⟨hball, by rwa [closure_ball c hr.ne']⟩ : DiffContOnCl ℂ H (ball c r)) (fun w hw => by
      rw [frontier_ball c hr.ne'] at hw
      rw [hne w (ne_of_mem_sphere hw hr.ne'), norm_mul, ← dist_eq_norm, mem_sphere.1 hw]
      exact mul_le_mul_of_nonneg_left (hM w hw) hr.le) (by rwa [closure_ball c hr.ne'])
  rwa [hne v hvc, norm_mul] at hle

/-- A holomorphic function on a closed annulus is bounded by its bound on the circles. -/
theorem norm_le_of_annulus {h : ℂ → ℂ} {r R M : ℝ}
    (hd : ∀ v : ℂ, r ≤ ‖v‖ → ‖v‖ ≤ R → DifferentiableAt ℂ h v)
    (hM : ∀ v : ℂ, ‖v‖ = r ∨ ‖v‖ = R → ‖h v‖ ≤ M) {v : ℂ} (hv : r ≤ ‖v‖) (hvR : ‖v‖ ≤ R) :
    ‖h v‖ ≤ M := by
  set U : Set ℂ := {v | r < ‖v‖ ∧ ‖v‖ < R}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hcl : closure U ⊆ {v | r ≤ ‖v‖ ∧ ‖v‖ ≤ R} :=
    closure_minimal (fun v hv => ⟨hv.1.le, hv.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  by_cases hvU : v ∈ U
  · refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := U)
      (isBounded_ball.subset fun w hw => mem_ball_zero_iff.2 hw.2)
      ⟨fun w hw => (hd w hw.1.le hw.2.le).differentiableWithinAt,
        fun w hw => (hd w (hcl hw).1 (hcl hw).2).continuousAt.continuousWithinAt⟩
      (fun w hw => hM w ?_) (subset_closure hvU)
    obtain ⟨h1, h2⟩ := hcl hw.1
    by_contra hn
    rw [not_or] at hn
    exact hw.2 (by
      rw [hU.interior_eq]
      exact ⟨lt_of_le_of_ne h1 (Ne.symm hn.1), lt_of_le_of_ne h2 hn.2⟩)
  · refine hM v ?_
    by_contra hn
    rw [not_or] at hn
    exact hvU ⟨lt_of_le_of_ne hv (Ne.symm hn.1), lt_of_le_of_ne hvR hn.2⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {α : Type*}

/-- Holomorphic functions which are bounded near a point converge near it along an ultrafilter to
their pointwise limit, which is holomorphic at the point. -/
theorem mdifferentiableAt_limUnder [RiemannSurface S] (u : Ultrafilter α) {f : α → S → ℂ} {s : S}
    {U : Set S} (hU : U ∈ 𝓝 s) {M : ℝ}
    (h : ∀ᶠ a in (u : Filter α), ∀ y ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f a) y ∧ ‖f a y‖ ≤ M) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => limUnder (u : Filter α) fun a => f a y) s ∧
      ∃ V ∈ 𝓝 s, TendstoUniformlyOn f (fun y => limUnder (u : Filter α) fun a => f a y)
        (u : Filter α) V := by
  set φ := chartAt ℂ s
  have hs := mem_chart_source ℂ s
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) s
  have hn : ∀ᶠ z in 𝓝 (φ s), z ∈ φ.target ∧ φ.symm z ∈ U := by
    refine Eventually.and (φ.open_target.mem_nhds (φ.map_source hs)) ?_
    have := φ.continuousAt_symm (φ.map_source hs)
    rw [ContinuousAt, φ.left_inv hs] at this
    exact this hU
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hn
  obtain ⟨hd, hunif⟩ := differentiableOn_limUnder_of_bounded u (G := fun a => f a ∘ φ.symm)
    (isOpen_ball (x := φ s) (ε := r)) fun c hc => by
      obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 isOpen_ball c hc
      refine ⟨ρ, hρ, M, ?_⟩
      filter_upwards [h] with a ha
      refine ⟨fun z hz => ?_, fun z hz => (ha _ (hball z (hsub hz)).2).2⟩
      obtain ⟨hzt, hzU⟩ := hball z (hsub hz)
      have := FloerAnalysis.Diag.differentiableAt_comp_symm hφ (φ.map_target hzt) (ha _ hzU).1
      rw [φ.right_inv hzt] at this
      exact this.differentiableWithinAt
  refine ⟨mdifferentiableAt_of_comp_symm (hd.differentiableAt (ball_mem_nhds _ hr)), ?_⟩
  refine ⟨φ.source ∩ φ ⁻¹' closedBall (φ s) (r / 2), φ.continuousAt hs |>.preimage_mem_nhds
    (closedBall_mem_nhds _ (half_pos hr)) |> inter_mem (φ.open_source.mem_nhds hs), ?_⟩
  intro W hW
  filter_upwards [hunif _ (closedBall_subset_ball (half_lt_self hr)) (isCompact_closedBall _ _)
    W hW] with a ha y hy
  have := ha (φ y) hy.2
  simpa only [comp_apply, φ.left_inv hy.1] using this

variable {ι : Type*}

/-- The function `f` is holomorphic off the closed disc of radius `ε` of the chart `z` and the
points `x`, at which it has at most simple poles. -/
structure IsOffDisc (z : OpenPartialHomeomorph S ℂ) (x : ι → S) (ε : ℝ) (f : S → ℂ) : Prop where
  /-- The function is holomorphic. -/
  mdifferentiableAt : ∀ s ∉ z.symm '' closedBall 0 ε, s ∉ range x →
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f s
  /-- The poles are simple. -/
  isBigO : ∀ i, IsBigO (𝓝[≠] (x i))
    (fun s => (chartAt ℂ (x i) s - chartAt ℂ (x i) (x i)) * f s) fun _ => (1 : ℂ)

/-- The closed disc of radius `r` about `s` in the chart there. -/
def coordDisc (s : S) (r : ℝ) : Set S :=
  (chartAt ℂ s).symm '' closedBall (chartAt ℂ s s) r

/-- The numbers `r` are radii of discs about the points `x`, which are disjoint and miss the unit
disc of the chart `z`. -/
structure IsPoleRadii (z : OpenPartialHomeomorph S ℂ) (x : ι → S) (r : ι → ℝ) : Prop where
  /-- The radii are positive. -/
  pos : ∀ i, 0 < r i
  /-- The radii are at most one. -/
  le_one : ∀ i, r i ≤ 1
  /-- The discs lie in the charts. -/
  subset : ∀ i, closedBall (chartAt ℂ (x i) (x i)) (r i) ⊆ (chartAt ℂ (x i)).target
  /-- The discs miss the unit disc. -/
  disjoint_disc : ∀ i, Disjoint (coordDisc (x i) (r i)) (z.symm '' closedBall 0 1)
  /-- The discs are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (coordDisc (x i) (r i)) (coordDisc (x j) (r j))

/-- The *body* of the surface: what is left off the disc of radius one half of the chart and the
open discs about the points. -/
def body (z : OpenPartialHomeomorph S ℂ) (x : ι → S) (r : ι → ℝ) : Set S :=
  (z.symm '' ball 0 (1 / 2) ∪
    ⋃ i, (chartAt ℂ (x i)).symm '' ball (chartAt ℂ (x i) (x i)) (r i))ᶜ

variable {z : OpenPartialHomeomorph S ℂ} {x : ι → S} {r : ι → ℝ}

/-- Distinct points off the unit disc have such radii. -/
theorem exists_isPoleRadii [Finite ι] [T2Space S] (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hx : Injective x) (hoff : ∀ i, x i ∉ z.symm '' closedBall 0 1) :
    ∃ r, IsPoleRadii z x r := by
  obtain ⟨U, hU, hdisj⟩ := (finite_range x).t2_separation
  have hc : IsClosed (z.symm '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (z.continuousOn_symm.mono hz)).isClosed
  have hr : ∀ i, ∃ r, 0 < r ∧ r ≤ 1 ∧ ∀ v ∈ closedBall (chartAt ℂ (x i) (x i)) r,
      v ∈ (chartAt ℂ (x i)).target ∧ (chartAt ℂ (x i)).symm v ∈ U (x i) ∩
        (z.symm '' closedBall 0 1)ᶜ := fun i => by
    have hev : ∀ᶠ v in 𝓝 (chartAt ℂ (x i) (x i)), v ∈ (chartAt ℂ (x i)).target ∧
        (chartAt ℂ (x i)).symm v ∈ U (x i) ∩ (z.symm '' closedBall 0 1)ᶜ := by
      refine Eventually.and ((chartAt ℂ (x i)).open_target.mem_nhds (mem_chart_target ℂ (x i))) ?_
      have := (chartAt ℂ (x i)).continuousAt_symm (mem_chart_target ℂ (x i))
      rw [ContinuousAt, (chartAt ℂ (x i)).left_inv (mem_chart_source ℂ (x i))] at this
      exact this (((hU (x i)).2.inter hc.isOpen_compl).mem_nhds ⟨(hU (x i)).1, hoff i⟩)
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
    exact ⟨min r 1, lt_min hr one_pos, min_le_right _ _, fun v hv =>
      h (closedBall_subset_closedBall (min_le_left _ _) hv)⟩
  choose r hr h1 h using hr
  refine ⟨r, hr, h1, fun i v hv => (h i v hv).1, fun i => disjoint_left.2 ?_, fun i j hij =>
    disjoint_left.2 ?_⟩
  · rintro _ ⟨v, hv, rfl⟩ hmem
    exact (h i v hv).2.2 hmem
  · rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, he⟩
    exact disjoint_left.1 (hdisj (mem_range_self i) (mem_range_self j) (hx.ne hij))
      (h i v hv).2.1 (he ▸ (h j w hw).2.1)

/-- The body is compact. -/
theorem isCompact_body [CompactSpace S] (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hr : IsPoleRadii z x r) : IsCompact (body z x r) := by
  refine (IsOpen.isClosed_compl (IsOpen.union ?_ (isOpen_iUnion fun i => ?_))).isCompact
  · exact z.isOpen_image_symm_of_subset_target isOpen_ball
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans hz)
  · exact (chartAt ℂ (x i)).isOpen_image_symm_of_subset_target isOpen_ball
      (ball_subset_closedBall.trans (hr.subset i))

/-- The unit disc off the disc of radius one half lies in the body. -/
theorem symm_mem_body (hz : closedBall (0 : ℂ) 1 ⊆ z.target) (hr : IsPoleRadii z x r) {v : ℂ}
    (hv : 1 / 2 ≤ ‖v‖) (hv' : ‖v‖ ≤ 1) : z.symm v ∈ body z x r := by
  have hv1 : v ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hv'
  rintro (⟨w, hw, he⟩ | h)
  · have := z.symm.injOn (hz (closedBall_subset_closedBall (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (ball_subset_closedBall hw))) (hz hv1) he
    subst this
    exact (mem_ball_zero_iff.1 hw).not_ge hv
  · obtain ⟨i, w, hw, he⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hr.disjoint_disc i) ⟨w, ball_subset_closedBall hw, he⟩ ⟨v, hv1, rfl⟩

/-- The circles about the points lie in the body. -/
theorem chart_symm_mem_body (hr : IsPoleRadii z x r) {i : ι} {v : ℂ}
    (hv : v ∈ sphere (chartAt ℂ (x i) (x i)) (r i)) : (chartAt ℂ (x i)).symm v ∈ body z x r := by
  rintro (⟨w, hw, he⟩ | h)
  · exact disjoint_left.1 (hr.disjoint_disc i) ⟨v, sphere_subset_closedBall hv, rfl⟩
      ⟨w, closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hw), he⟩
  · obtain ⟨j, w, hw, he⟩ := mem_iUnion.1 h
    by_cases hij : j = i
    · subst hij
      have := (chartAt ℂ (x j)).symm.injOn (hr.subset j (ball_subset_closedBall hw))
        (hr.subset j (sphere_subset_closedBall hv)) he
      subst this
      exact (mem_ball.1 hw).ne (mem_sphere.1 hv)
    · exact disjoint_left.1 (hr.disjoint hij) ⟨w, ball_subset_closedBall hw, he⟩
        ⟨v, sphere_subset_closedBall hv, rfl⟩

/-- A point of the disc about one of the points is none of them when it is not the centre. -/
theorem notMem_range_of_mem_disc (hr : IsPoleRadii z x r) {i : ι} {v : ℂ}
    (hv : v ∈ closedBall (chartAt ℂ (x i) (x i)) (r i)) (hne : v ≠ chartAt ℂ (x i) (x i)) :
    (chartAt ℂ (x i)).symm v ∉ range x := by
  rintro ⟨j, hj⟩
  have hself : ∀ k, x k ∈ coordDisc (x k) (r k) := fun k =>
    ⟨_, mem_closedBall_self (hr.pos k).le, (chartAt ℂ (x k)).left_inv (mem_chart_source ℂ (x k))⟩
  by_cases hij : j = i
  · subst hij
    exact hne (by rw [← (chartAt ℂ (x j)).right_inv (hr.subset j hv), ← hj])
  · exact disjoint_left.1 (hr.disjoint hij) (hself j) ⟨v, hv, hj.symm⟩

section Bounds

variable [RiemannSurface S] {ε M : ℝ} {f : S → ℂ}

/-- In the disc about one of the points a function bounded on the body is bounded. -/
theorem IsOffDisc.norm_mul_le (hf : IsOffDisc z x ε f) (hε : ε ≤ 1) (hr : IsPoleRadii z x r)
    (hM : ∀ s ∈ body z x r, ‖f s‖ ≤ M) {i : ι} {v : ℂ}
    (hv : v ∈ closedBall (chartAt ℂ (x i) (x i)) (r i)) (hne : v ≠ chartAt ℂ (x i) (x i)) :
    ‖v - chartAt ℂ (x i) (x i)‖ * ‖f ((chartAt ℂ (x i)).symm v)‖ ≤ r i * M := by
  set φ := chartAt ℂ (x i)
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (x i)
  refine norm_le_of_pole (h := f ∘ φ.symm) (hr.pos i) (fun w hw hwc => ?_) ?_
    (fun w hw => hM _ (chart_symm_mem_body hr hw)) hv hne
  · have hs := φ.map_target (hr.subset i hw)
    have := FloerAnalysis.Diag.differentiableAt_comp_symm hφ hs (hf.mdifferentiableAt _
      (fun h => disjoint_left.1 (hr.disjoint_disc i) ⟨w, hw, rfl⟩
        (image_mono (closedBall_subset_closedBall hε) h)) (notMem_range_of_mem_disc hr hw hwc))
    rwa [φ.right_inv (hr.subset i hw)] at this
  · refine ((hf.isBigO i).comp_tendsto (tendsto_chartAt_symm_punctured (x i))).congr' ?_
      EventuallyEq.rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (φ.open_target.mem_nhds (mem_chart_target ℂ (x i)))] with w hw
    simp only [comp_apply]
    rw [φ.right_inv hw]

/-- A function bounded on the body and in the neck is bounded off small discs about the centre and
the points. -/
theorem IsOffDisc.norm_le (hf : IsOffDisc z x ε f) (hε : ε ≤ 1) (hr : IsPoleRadii z x r)
    (hM0 : 0 ≤ M) (hM : ∀ s ∈ body z x r, ‖f s‖ ≤ M)
    (hneck : ∀ v : ℂ, 2 * ε ≤ ‖v‖ → ‖v‖ ≤ 1 / 2 → ‖f (z.symm v)‖ ≤ M) {δ δ' : ℝ}
    (hδ : 2 * ε ≤ δ) (hδ' : 0 < δ') (hδ1 : δ' ≤ 1) {y : S} (hy : y ∉ z.symm '' closedBall 0 δ)
    (hy' : ∀ i, y ∉ coordDisc (x i) δ') : ‖f y‖ ≤ M / δ' := by
  have hle : M ≤ M / δ' := (le_div_iff₀ hδ').2 (mul_le_of_le_one_right hM0 hδ1)
  by_cases hb : y ∈ body z x r
  · exact (hM y hb).trans hle
  rcases not_not.1 hb with ⟨v, hv, rfl⟩ | h
  · refine (hneck v (hδ.trans (le_of_lt (not_le.1 fun h => hy ⟨v, ?_, rfl⟩)))
      (mem_ball_zero_iff.1 hv).le).trans hle
    exact mem_closedBall_zero_iff.2 h
  · obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 h
    have hlt : δ' < ‖v - chartAt ℂ (x i) (x i)‖ := not_le.1 fun h =>
      hy' i ⟨v, mem_closedBall_iff_norm.2 h, rfl⟩
    have hne : v ≠ chartAt ℂ (x i) (x i) := fun h => by
      rw [h, sub_self, norm_zero] at hlt
      linarith
    have h1 := hf.norm_mul_le hε hr hM (ball_subset_closedBall hv) hne
    rw [le_div_iff₀ hδ', mul_comm]
    calc δ' * ‖f ((chartAt ℂ (x i)).symm v)‖
        ≤ ‖v - chartAt ℂ (x i) (x i)‖ * ‖f ((chartAt ℂ (x i)).symm v)‖ :=
          mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)
      _ ≤ r i * M := h1
      _ ≤ M := mul_le_of_le_one_left hM0 (hr.le_one i)

end Bounds

omit [ChartedSpace ℂ S] in
/-- Small discs of a chart miss a point which is not their centre. -/
theorem eventually_notMem_disc {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} (hc : c ∈ φ.target) {s : S}
    (hs : s ≠ φ.symm c) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), s ∉ φ.symm '' closedBall c δ := by
  by_cases h : s ∈ φ.source
  · have hne : φ s ≠ c := fun h' => hs (by rw [← h', φ.left_inv h])
    obtain ⟨ρ, hρ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (φ.open_target.mem_nhds hc)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (dist_pos.2 hne))] with δ h1 h2
    rintro ⟨v, hv, rfl⟩
    rw [φ.right_inv (hsub (closedBall_subset_closedBall (le_of_lt h1) hv))] at h2
    exact absurd (mem_closedBall.1 hv) (not_le.2 h2)
  · obtain ⟨ρ, hρ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (φ.open_target.mem_nhds hc)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)] with δ h1
    rintro ⟨v, hv, rfl⟩
    exact h (φ.map_target (hsub (closedBall_subset_closedBall (le_of_lt h1) hv)))

/-- A function which is holomorphic in a chart at a point is holomorphic there. -/
theorem mdifferentiableAt_of_chart [RiemannSurface S] {f : S → ℂ} {c : ℂ}
    (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : c ∈ z.target)
    (hf : DifferentiableAt ℂ (f ∘ z.symm) c) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (z.symm c) := by
  have hs := z.map_target hc
  have hzc : z (z.symm c) = c := z.right_inv hc
  refine MDifferentiableAt.congr_of_eventuallyEq (f := (f ∘ z.symm) ∘ z)
    (MDifferentiableAt.comp (I' := 𝓘(ℂ)) (z.symm c)
      (mdifferentiableAt_iff_differentiableAt.2 (by rwa [hzc]))
      ((contMDiffAt_of_mem_maximalAtlas (n := ω) hzm hs).mdifferentiableAt (by simp))) ?_
  filter_upwards [z.open_source.mem_nhds hs] with y hy
  simp only [comp_apply, z.left_inv hy]

/-- **The limit is a constant.**  Functions off a closing disc, bounded by one on the body and in
the neck, with simple poles at rigid points, converge on the body to a constant. -/
theorem exists_tendsto_const [RiemannSurface S] [CompactSpace S] [Finite ι]
    (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hr : IsPoleRadii z x r) (hx : IsRigid x) (u : Ultrafilter α) {ε : α → ℝ}
    (hε1 : ∀ a, ε a ≤ 1) (hε : Tendsto ε (u : Filter α) (𝓝 0)) {f : α → S → ℂ}
    (hf : ∀ a, IsOffDisc z x (ε a) (f a)) (hM : ∀ a, ∀ s ∈ body z x r, ‖f a s‖ ≤ 1)
    (hneck : ∀ a, ∀ v : ℂ, 2 * ε a ≤ ‖v‖ → ‖v‖ ≤ 1 / 2 → ‖f a (z.symm v)‖ ≤ 1) :
    ∃ A : ℂ, TendstoUniformlyOn f (fun _ => A) (u : Filter α) (body z x r) := by
  classical
  have h0 : (0 : ℂ) ∈ z.target := hz (mem_closedBall_self zero_le_one)
  set G : S → ℂ := fun s => limUnder (u : Filter α) fun a => f a s with hG
  have hεδ : ∀ δ > 0, ∀ᶠ a in (u : Filter α), 2 * ε a ≤ δ := fun δ hδ => by
    filter_upwards [hε.eventually (Iio_mem_nhds (half_pos hδ))] with a ha
    linarith [show ε a < δ / 2 from ha]
  have hloc : ∀ s, s ≠ z.symm 0 → s ∉ range x →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G s ∧ ∃ V ∈ 𝓝 s, TendstoUniformlyOn f G (u : Filter α) V := by
    intro s hs hsx
    have hle : ∀ t > (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ t := fun t ht =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht)
    have hpole : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), s ∉ coordDisc (x i) δ := fun i =>
      eventually_notMem_disc (mem_chart_target ℂ (x i)) fun h => hsx ⟨i, by
        rw [h, (chartAt ℂ (x i)).left_inv (mem_chart_source ℂ (x i))]⟩
    obtain ⟨δ, h1, h2, h3, h3', h4⟩ := ((eventually_notMem_disc h0 hs).and
      ((eventually_all.2 hpole).and ((hle 1 one_pos).and ((eventually_all.2 fun i =>
        hle (r i) (hr.pos i)).and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)))))).exists
    set U : Set S := (z.symm '' closedBall 0 δ)ᶜ ∩ ((⋂ i, (coordDisc (x i) δ)ᶜ) ∩ (range x)ᶜ)
    have hU : IsOpen U := by
      refine IsOpen.inter (IsCompact.isClosed ?_).isOpen_compl (IsOpen.inter
        (isOpen_iInter_of_finite fun i => (IsCompact.isClosed ?_).isOpen_compl)
        (finite_range x).isClosed.isOpen_compl)
      · exact (isCompact_closedBall _ _).image_of_continuousOn (z.continuousOn_symm.mono
          ((closedBall_subset_closedBall h3).trans hz))
      · exact (isCompact_closedBall _ _).image_of_continuousOn
          ((chartAt ℂ (x i)).continuousOn_symm.mono
            ((closedBall_subset_closedBall (h3' i)).trans (hr.subset i)))
    refine mdifferentiableAt_limUnder u (hU.mem_nhds ⟨h1, mem_iInter.2 h2, hsx⟩) (M := 1 / δ) ?_
    filter_upwards [hεδ δ h4] with a ha y hy
    refine ⟨(hf a).mdifferentiableAt y (fun h => hy.1 (image_mono (closedBall_subset_closedBall ?_)
      h)) hy.2.2, (hf a).norm_le (hε1 a) hr zero_le_one (hM a) (hneck a) ha h4 h3 hy.1
        (mem_iInter.1 hy.2.1)⟩
    by_contra hn
    rw [not_le] at hn
    linarith [show (0 : ℝ) < δ from h4]
  have hlim : ∀ s, s ≠ z.symm 0 → s ∉ range x → Tendsto (fun a => f a s) (u : Filter α) (𝓝 (G s)) :=
    fun s hs hsx => by
      obtain ⟨-, V, hV, h⟩ := hloc s hs hsx
      exact h.tendsto_at (mem_of_mem_nhds hV)
  have hz0 : ∀ v ∈ closedBall (0 : ℂ) 1, v ≠ 0 → z.symm v ≠ z.symm 0 := fun v hv hv0 h =>
    hv0 (z.symm.injOn (hz hv) h0 h)
  have hzx : ∀ v ∈ closedBall (0 : ℂ) 1, z.symm v ∉ range x := fun v hv ⟨i, hi⟩ =>
    disjoint_left.1 (hr.disjoint_disc i) ⟨_, mem_closedBall_self (hr.pos i).le,
      (chartAt ℂ (x i)).left_inv (mem_chart_source ℂ (x i))⟩ ⟨v, hv, hi.symm⟩
  -- the limit extends over the centre
  set L := limUnder (𝓝[≠] (0 : ℂ)) (G ∘ z.symm)
  set G' : S → ℂ := fun s => if s = z.symm 0 then L else G s with hG'
  have hupd : DifferentiableOn ℂ (update (G ∘ z.symm) 0 L) (ball 0 (1 / 2)) := by
    refine Complex.differentiableOn_update_limUnder_of_bddAbove
      (ball_mem_nhds _ (by norm_num)) (fun v hv => ?_) ⟨1, ?_⟩
    · have hv1 : v ∈ closedBall (0 : ℂ) 1 :=
        closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hv.1)
      have := FloerAnalysis.Diag.differentiableAt_comp_symm hzm (z.map_target (hz hv1))
        (hloc _ (hz0 v hv1 hv.2) (hzx v hv1)).1
      rw [z.right_inv (hz hv1)] at this
      exact this.differentiableWithinAt
    · rintro _ ⟨v, hv, rfl⟩
      have hv1 : v ∈ closedBall (0 : ℂ) 1 :=
        closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hv.1)
      refine le_of_tendsto (hlim _ (hz0 v hv1 hv.2) (hzx v hv1)).norm ?_
      filter_upwards [hεδ ‖v‖ (norm_pos_iff.2 hv.2)] with a ha
      exact hneck a v ha (mem_ball_zero_iff.1 hv.1).le
  have hG'd : ∀ s ∉ range x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G' s := fun s hs => by
    by_cases h : s = z.symm 0
    · subst h
      refine mdifferentiableAt_of_chart hzm h0 ((hupd.differentiableAt
        (ball_mem_nhds _ (by norm_num))).congr_of_eventuallyEq ?_)
      filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with v hv
      by_cases hv0 : v = 0
      · subst hv0
        simp [hG']
      · simp [hG', hz0 v hv hv0, hv0]
    · refine (hloc s h hs).1.congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds h] with y hy using if_neg hy
  have hmem : (range x)ᶜ.indicator G' ∈ polarFunctions (κ := Empty) Empty.elim x := by
    refine ⟨fun s hs => ((hG'd s hs).congr_of_eventuallyEq ?_).mdifferentiableWithinAt,
      fun i => indicator_of_notMem (by simp) _, fun i => ?_, fun k => k.elim⟩
    · filter_upwards [(finite_range x).isClosed.isOpen_compl.mem_nhds hs] with y hy
      exact indicator_of_mem hy _
    · refine isBigO_iff.2 ⟨1, ?_⟩
      set φ := chartAt ℂ (x i)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (φ.open_source.mem_nhds (mem_chart_source ℂ (x i))),
        mem_nhdsWithin_of_mem_nhds ((φ.continuousAt (mem_chart_source ℂ (x i))).preimage_mem_nhds
          (closedBall_mem_nhds _ (hr.pos i))), self_mem_nhdsWithin] with y hy hyb hne
      have hyφ : φ y ≠ φ (x i) := fun h => hne (φ.injOn hy (mem_chart_source ℂ (x i)) h)
      have hyx : y ∉ range x := by
        have := notMem_range_of_mem_disc hr hyb hyφ
        rwa [φ.left_inv hy] at this
      have hyσ : y ≠ z.symm 0 := fun h => disjoint_left.1 (hr.disjoint_disc i)
        ⟨φ y, hyb, φ.left_inv hy⟩ ⟨0, mem_closedBall_self zero_le_one, h.symm⟩
      rw [indicator_of_mem (show y ∈ (range x)ᶜ from hyx), norm_one, mul_one, norm_mul,
        show G' y = G y from if_neg hyσ]
      refine le_of_tendsto ((hlim y hyσ hyx).norm.const_mul _) (Eventually.of_forall fun a => ?_)
      have h := (hf a).norm_mul_le (hε1 a) hr (hM a) hyb hyφ
      rw [φ.left_inv hy, mul_one] at h
      exact h.trans (hr.le_one i)
  obtain ⟨A, hA⟩ := hx _ hmem
  have hbody : ∀ s ∈ body z x r, s ≠ z.symm 0 ∧ s ∉ range x := fun s hs =>
    ⟨fun h => hs (Or.inl ⟨0, mem_ball_self (by norm_num), h.symm⟩), fun ⟨i, hi⟩ => hs (Or.inr
      (mem_iUnion.2 ⟨i, _, mem_ball_self (hr.pos i), by
        rw [(chartAt ℂ (x i)).left_inv (mem_chart_source ℂ (x i)), hi]⟩))⟩
  refine ⟨A, ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_body hz hr)).1 fun W hW s hs => ?_).congr_right (f := G) fun s hs => ?_⟩
  · obtain ⟨-, V, hV, h⟩ := hloc s (hbody s hs).1 (hbody s hs).2
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, h W hW⟩
  · obtain ⟨h1, h2⟩ := hbody s hs
    rw [← hA s h2, indicator_of_mem (show s ∈ (range x)ᶜ from h2)]
    exact (if_neg h1).symm

end FurtherTheory.FloerNaturality.Placement

end
