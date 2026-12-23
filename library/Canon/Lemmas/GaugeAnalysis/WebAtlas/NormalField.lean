/-
A normal field along the edges of a web that agrees near each vertex with the corner coordinate.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Canon.Lemmas.GaugeAnalysis.WebAtlas.CornerCoordinate
import Canon.Lemmas.GaugeAnalysis.WebAtlas.Transverse
import Canon.Lemmas.GaugeAnalysis.WebAtlas.VertexChart

/-!
# The normal field and the coordinates along edges

A scaffold chooses at every vertex a chart onto the model rays and a small ball.  It determines a
normal field along the edges: the join to the nearest point, blended in the balls with the lift of
the corner coordinate.  In a frame along an edge the chart coordinate of the nearest point and the
two coordinates of this field are local coordinates of space in which the web is the axis, and
any two frames give transverse coordinates differing by a complex factor or a conjugation.

## Main results

* `GaugeAnalysis.WebAtlas.Scaffold.isDiffeoAt_flatCoord`: the coordinates.
* `GaugeAnalysis.WebAtlas.Scaffold.sameCoord_frames`: their changes.
-/

open scoped ContDiff Manifold Topology RealInnerProductSpace ComplexConjugate
open Set Filter Metric InstantonWeb InstantonWeb.FlatModel Complex

noncomputable section

namespace GaugeAnalysis.WebAtlas

/-- A smooth function vanishes to first order times a field as its derivative. -/
theorem hasFDerivAt_smul_vanishing {f : E3 → ℝ} {X : E3 → E3} {X' : E3 →L[ℝ] E3} {a : E3}
    (hf : DifferentiableAt ℝ f a) (hX : HasFDerivAt X X' a) (h0 : X a = 0) :
    HasFDerivAt (fun x => f x • X x) (f a • X') a :=
  (hf.hasFDerivAt.smul hX).congr_fderiv (ContinuousLinearMap.ext fun v => by simp [h0])

/-- Charts and radii at the vertices of a web. -/
structure Scaffold (K : Web) where
  /-- The chart at a vertex. -/
  model : K.vertices → OpenPartialHomeomorph E3 E3
  /-- It sends the vertex to the origin. -/
  model_vertex : ∀ v, model v v = 0
  /-- Its domain contains no other vertex. -/
  model_unique : ∀ v : K.vertices, ∀ x ∈ (model v).source, x ∈ K.vertices → x = v
  /-- It is a diffeomorphism off the vertex. -/
  model_diffeo : ∀ v : K.vertices, ∀ x ∈ (model v).source, x ≠ v → IsDiffeoAt (model v) x
  /-- So is its inverse off the origin. -/
  model_symm_diffeo : ∀ v : K.vertices, ∀ y ∈ (model v).target, y ≠ 0 →
    IsDiffeoAt (model v).symm y
  /-- It carries the web to the model rays. -/
  model_mem_iff : ∀ v : K.vertices, ∀ x ∈ (model v).source,
    x ∈ K.carrier ↔ model v x ∈ rays modelDirections
  /-- Near the vertex it is the radial extension of a Lorentz map in smooth coordinates. -/
  model_conical : ∀ v : K.vertices, ∃ (L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)) (ψ : E3 → E3),
    (∀ a b, lorentz (L a) (L b) = lorentz a b) ∧
    (∀ x : E3, x ≠ 0 → 0 < (L (‖x‖, x)).1 ∧ ‖(L (‖x‖, x)).2‖ = (L (‖x‖, x)).1) ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ ψ 0 ∧ ∀ᶠ y in 𝓝 0, (model v).symm y = ψ (radial L y)
  /-- The radius of the ball at a vertex. -/
  radius : K.vertices → ℝ
  /-- Radii are positive. -/
  radius_pos : ∀ v, 0 < radius v
  /-- The balls lie in the charts. -/
  closedBall_subset : ∀ v : K.vertices, closedBall (v : E3) (radius v) ⊆ (model v).source
  /-- The balls are disjoint. -/
  disjoint : ∀ v w : K.vertices, v ≠ w →
    Disjoint (closedBall (v : E3) (radius v)) (closedBall (w : E3) (radius w))

/-- Scaffolds exist. -/
theorem nonempty_scaffold (K : Web) : Nonempty (Scaffold K) := by
  have hchart := fun v : K.vertices => exists_vertexChart K v.2
  choose φ h1 h2 h3 h4 h5 h6 h7 using hchart
  have hball : ∀ v : K.vertices, ∃ R > 0, closedBall (v : E3) R ⊆ (φ v).source ∧
      ∀ w : K.vertices, w ≠ v → 3 * R ≤ dist (v : E3) w := by
    intro v
    obtain ⟨ε, hε, hεs⟩ := nhds_basis_closedBall.mem_iff.1 ((φ v).open_source.mem_nhds (h1 v))
    obtain ⟨δ, hδ, hδs⟩ := nhds_basis_ball.mem_iff.1
      (((K.finite_vertices.sdiff (t := {(v : E3)})).isClosed.isOpen_compl).mem_nhds
        (show (v : E3) ∈ (K.vertices \ {(v : E3)})ᶜ from fun h => h.2 rfl))
    refine ⟨min ε (δ / 3), by positivity, (closedBall_subset_closedBall (min_le_left _ _)).trans
      hεs, fun w hw => ?_⟩
    by_contra h
    push Not at h
    refine hδs ?_ ⟨w.2, fun e => hw (Subtype.ext e)⟩
    rw [mem_ball, dist_comm]
    linarith [min_le_right ε (δ / 3)]
  choose R hR hRs hRd using hball
  exact ⟨{ model := φ, model_vertex := h2, model_unique := h3, model_diffeo := h4,
           model_symm_diffeo := h5, model_mem_iff := h6, model_conical := h7,
           radius := R, radius_pos := hR, closedBall_subset := hRs,
           disjoint := fun v w hvw => closedBall_disjoint_closedBall (by
             have := hRd v w hvw.symm
             have := hRd w v hvw
             rw [dist_comm (w : E3)] at this
             linarith [hR v, hR w]) }⟩

variable {K : Web}

namespace Scaffold

variable (S : Scaffold K)

/-- The bump function of the ball at a vertex. -/
def bump (v : K.vertices) : ContDiffBump (v : E3) :=
  ⟨S.radius v / 2, S.radius v, half_pos (S.radius_pos v), half_lt_self (S.radius_pos v)⟩

/-- The transverse coordinate near a vertex. -/
def cornerCoord (v : K.vertices) (x : E3) : ℂ := rayCoord (S.model v x)

/-- The lift of the transverse coordinate to the normal planes. -/
def cornerField (v : K.vertices) (x : E3) : E3 :=
  (S.cornerCoord v x).re • lift₁ (S.cornerCoord v) (nearest K x) +
    (S.cornerCoord v x).im • lift₂ (S.cornerCoord v) (nearest K x)

/-- The blended correction at a vertex. -/
def correction (v : K.vertices) (x : E3) : E3 :=
  S.bump v x • (S.cornerField v x - (x - nearest K x))

instance : Fintype K.vertices := K.finite_vertices.fintype

/-- The normal field. -/
def field (x : E3) : E3 := (x - nearest K x) + ∑ v, S.correction v x

/-- The coordinates along an edge in a frame. -/
def flatCoord (F : EdgeFrame K) (x : E3) : E3 :=
  pt (F.chart (nearest K x) 0) (normalCoord F S.field x).re (normalCoord F S.field x).im

variable {S}

theorem isTransverse {v : K.vertices} {q : E3} (hq : q ∈ (S.model v).source)
    (hqK : q ∈ K.carrier) (hqv : q ≠ v) : IsTransverse K (S.cornerCoord v) q := by
  have hd := S.model_diffeo v q hq hqv
  have hne : S.model v q ≠ 0 := fun h => hqv ((S.model v).injOn hq
    (S.closedBall_subset v (mem_closedBall_self (S.radius_pos v).le))
    (h.trans (S.model_vertex v).symm))
  obtain ⟨k, t, ht, he⟩ := (S.model_mem_iff v q hq).1 hqK
  have ht' : 0 < t := lt_of_le_of_ne ht fun h => hne (by rw [he, ← h, zero_smul])
  have hdom : S.model v q ∈ rayCoordDomain := he ▸ modelDirections_mem k ht'
  refine ⟨SmoothNear.comp (f := rayCoord) (g := S.model v) (smoothNear_rayCoord hdom) hd.smooth,
    ?_, ?_⟩
  · have hne' : ∀ᶠ y in 𝓝 q, S.model v y ≠ 0 :=
      hd.smooth.contDiffAt.continuousAt.eventually_ne hne
    filter_upwards [(S.model v).open_source.mem_nhds hq, hne'] with y hy hy0 hyK
    obtain ⟨k', t', ht'', he'⟩ := (S.model_mem_iff v y hy).1 hyK
    rw [cornerCoord, he']
    exact (rayCoord_ray k' (lt_of_le_of_ne ht'' fun h => hy0 (by rw [he', ← h, zero_smul]))).1
  · rw [show S.cornerCoord v = fun x => rayCoord (S.model v x) from rfl,
      fderiv_fun_comp q (smoothNear_rayCoord hdom).differentiableAt hd.differentiableAt]
    exact (he ▸ surjective_fderiv_rayCoord k ht').comp hd.bij.2

theorem notMem_vertices {F : EdgeFrame K} {a : E3} (ha : a ∈ F.chart.source) (v : K.vertices) :
    a ≠ v := fun h => F.not_vertex a ha (h ▸ v.2)

variable {F : EdgeFrame K} {a : E3}

/-- The lift of the corner coordinate is normal, vanishes on the web, and has positive symmetric
part on the normal plane. -/
theorem cornerField_props {v : K.vertices} (ha : a ∈ F.chart.source) (haK : a ∈ K.carrier)
    (hv : a ∈ (S.model v).source) :
    SmoothNear (S.cornerField v) a ∧
      (∀ᶠ x in 𝓝 a, ⟪S.cornerField v x, F.tangent (nearest K x)⟫ = 0) ∧
      S.cornerField v a = 0 ∧
      ∀ w, ⟪w, F.tangent a⟫ = 0 → w ≠ 0 → 0 < ⟪fderiv ℝ (S.cornerField v) a w, w⟫ := by
  have ht := isTransverse hv haK (notMem_vertices ha v)
  obtain ⟨-, hl1, hl2⟩ := ht.smoothNear_lift
  obtain ⟨hπ, hnear⟩ := F.eventually_nearest ha haK
  have hπa : nearest K a = a := nearest_eq_self haK
  set u := S.cornerCoord v with hu
  have hu0 : u a = 0 := ht.zero.self_of_nhds haK
  have hL1 : SmoothNear (fun x => lift₁ u (nearest K x)) a := SmoothNear.comp (by rwa [hπa]) hπ
  have hL2 : SmoothNear (fun x => lift₂ u (nearest K x)) a := SmoothNear.comp (by rwa [hπa]) hπ
  refine ⟨?_, ?_, by simp [cornerField, ← hu, hu0], ?_⟩
  · filter_upwards [ht.smooth, hL1, hL2] with x h1 h2 h3
    exact ((reCLM.contDiff.contDiffAt.comp x h1).smul h2).add
      ((imCLM.contDiff.contDiffAt.comp x h1).smul h3)
  · filter_upwards [hnear, tendsto_nearest haK ((S.model v).open_source.mem_nhds hv)]
      with x hxn hxv
    obtain ⟨hxs, hxK, -⟩ := hxn
    have hb := isTransverse (S := S) hxv hxK (notMem_vertices hxs v)
    obtain ⟨p1, p2, -⟩ := hb.lift_props
    obtain ⟨e, he, hT⟩ := hb.exists_sign F hxs hxK
    have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
    have q1 : ⟪lift₁ u (nearest K x), F.tangent (nearest K x)⟫ = 0 := by
      rw [hT, inner_smul_right] at p1
      exact (mul_eq_zero.1 p1).resolve_left he0
    have q2 : ⟪lift₂ u (nearest K x), F.tangent (nearest K x)⟫ = 0 := by
      rw [p2, hT, (cross_smul _ _ _).1, inner_smul_left, inner_cross_left, mul_zero]
    simp [cornerField, ← hu, inner_add_left, inner_smul_left, q1, q2]
  · intro w hw hw0
    have hd := ht.smooth.differentiableAt.hasFDerivAt
    have d1 : HasFDerivAt (fun x => (u x).re • lift₁ u (nearest K x))
        ((reCLM.comp (fderiv ℝ u a)).smulRight (lift₁ u a)) a :=
      ((reCLM.hasFDerivAt.comp a hd).smul hL1.differentiableAt.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun z => by simp [hu0, hπa])
    have d2 : HasFDerivAt (fun x => (u x).im • lift₂ u (nearest K x))
        ((imCLM.comp (fderiv ℝ u a)).smulRight (lift₂ u a)) a :=
      ((imCLM.hasFDerivAt.comp a hd).smul hL2.differentiableAt.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun z => by simp [hu0, hπa])
    have d : HasFDerivAt (S.cornerField v) _ a := d1.add d2
    obtain ⟨e, he, hT⟩ := ht.exists_sign F ha haK
    have hwT : ⟪w, coTangent u a⟫ = 0 := by rw [hT, inner_smul_right, hw, mul_zero]
    have := ht.positive hwT hw0
    rw [gradRe, gradIm, inner_gradVec, inner_gradVec, (fderiv_re ht.smooth.differentiableAt w).1,
      (fderiv_re ht.smooth.differentiableAt w).2] at this
    rw [d.fderiv]
    simpa [inner_add_left, inner_smul_left] using this

theorem eq_zero_or_mem_closedBall (v : K.vertices) (x : E3) :
    S.bump v x = 0 ∨ x ∈ closedBall (v : E3) (S.radius v) := by
  by_cases h : dist x v ≤ S.radius v
  · exact Or.inr h
  · exact Or.inl ((S.bump v).zero_of_le_dist (not_le.1 h).le)

theorem eventually_correction_eq_zero {v : K.vertices} {x : E3}
    (h : x ∉ closedBall (v : E3) (S.radius v)) :
    S.correction v =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy
  rw [correction, (eq_zero_or_mem_closedBall v y).resolve_right hy, zero_smul]

theorem correction_props (v : K.vertices) (ha : a ∈ F.chart.source) (haK : a ∈ K.carrier) :
    SmoothNear (S.correction v) a ∧
      (∀ᶠ x in 𝓝 a, ⟪S.correction v x, F.tangent (nearest K x)⟫ = 0) ∧
      S.correction v a = 0 ∧
      ∀ w, ⟪w, F.tangent a⟫ = 0 → w ≠ 0 →
        (S.bump v a = 0 ∧ ⟪fderiv ℝ (S.correction v) a w, w⟫ = 0) ∨
        (0 < S.bump v a ∧ -(S.bump v a * ‖w‖ ^ 2) < ⟪fderiv ℝ (S.correction v) a w, w⟫) := by
  by_cases hmem : a ∈ closedBall (v : E3) (S.radius v)
  swap
  · have e := eventually_correction_eq_zero hmem
    refine ⟨SmoothNear.congr (Eventually.of_forall fun _ => contDiffAt_const) e,
      e.mono fun x hx => by rw [hx, inner_zero_left], e.self_of_nhds, fun w _ _ => Or.inl
        ⟨(eq_zero_or_mem_closedBall v a).resolve_right hmem, by rw [e.fderiv_eq]; simp⟩⟩
  obtain ⟨hs, hperp, h0, hpos⟩ := cornerField_props (v := v) ha haK (S.closedBall_subset v hmem)
  obtain ⟨hπ, hnear⟩ := F.eventually_nearest ha haK
  have hπa : nearest K a = a := nearest_eq_self haK
  have hb : ContDiff ℝ ∞ (S.bump v) := (S.bump v).contDiff
  have hX : HasFDerivAt (fun x => S.cornerField v x - (x - nearest K x))
      (fderiv ℝ (S.cornerField v) a - (ContinuousLinearMap.id ℝ E3 - fderiv ℝ (nearest K) a)) a :=
    hs.differentiableAt.hasFDerivAt.sub
      ((hasFDerivAt_id a).sub hπ.differentiableAt.hasFDerivAt)
  have hX0 : S.cornerField v a - (a - nearest K a) = 0 := by rw [h0, hπa]; simp
  refine ⟨?_, ?_, by rw [correction, hX0, smul_zero], fun w hw hw0 => ?_⟩
  · filter_upwards [hs, hπ] with x h1 h2
    exact hb.contDiffAt.smul (h1.sub (contDiffAt_id.sub h2))
  · filter_upwards [hperp, hnear] with x h1 h2
    rw [correction, inner_smul_left, inner_sub_left, h1, h2.2.2]
    simp
  · have d := (hasFDerivAt_smul_vanishing (hb.differentiable (by simp) a) hX hX0).fderiv
    have hval : ⟪fderiv ℝ (S.correction v) a w, w⟫ =
        S.bump v a * (⟪fderiv ℝ (S.cornerField v) a w, w⟫ - ‖w‖ ^ 2) := by
      rw [show S.correction v = fun x => S.bump v x • (S.cornerField v x - (x - nearest K x))
        from rfl, d]
      have hz : ⟪fderiv ℝ (nearest K) a w, w⟫ = 0 := by
        rw [(F.fderiv_nearest ha haK).2 w, inner_smul_left, real_inner_comm w (F.tangent a), hw,
          mul_zero]
      simp [inner_smul_left, inner_sub_left, hz]
    rcases ((S.bump v).nonneg (x := a)).eq_or_lt with hz | hp
    · exact Or.inl ⟨hz.symm, by rw [hval, ← hz, zero_mul]⟩
    · refine Or.inr ⟨hp, ?_⟩
      rw [hval]
      nlinarith [mul_pos hp (hpos w hw hw0)]

/-- The field is smooth and normal near an edge, vanishes on it, and has positive symmetric part
on the normal plane. -/
theorem field_props (ha : a ∈ F.chart.source) (haK : a ∈ K.carrier) :
    SmoothNear S.field a ∧ (∀ᶠ x in 𝓝 a, ⟪S.field x, F.tangent (nearest K x)⟫ = 0) ∧
      (∀ᶠ x in 𝓝 a, x ∈ K.carrier → S.field x = 0) ∧
      ∀ w, ⟪w, F.tangent a⟫ = 0 → w ≠ 0 → 0 < ⟪fderiv ℝ S.field a w, w⟫ := by
  classical
  obtain ⟨hπ, hnear⟩ := F.eventually_nearest ha haK
  have hc := fun v => correction_props (S := S) v ha haK
  refine ⟨?_, ?_, ?_, fun w hw hw0 => ?_⟩
  · filter_upwards [hπ, eventually_all.2 fun v => (hc v).1] with x h1 h2
    exact (contDiffAt_id.sub h1).add (ContDiffAt.sum fun v _ => h2 v)
  · filter_upwards [hnear, eventually_all.2 fun v => (hc v).2.1] with x h1 h2
    simp [field, inner_add_left, sum_inner, h1.2.2, h2]
  · filter_upwards [F.chart.open_source.mem_nhds ha] with x hx hxK
    simp [field, nearest_eq_self hxK, fun v => (correction_props (S := S) v hx hxK).2.2.1]
  have d : HasFDerivAt S.field ((ContinuousLinearMap.id ℝ E3 - fderiv ℝ (nearest K) a) +
      ∑ v, fderiv ℝ (S.correction v) a) a :=
    ((hasFDerivAt_id a).sub hπ.differentiableAt.hasFDerivAt).add
      (HasFDerivAt.fun_sum fun v _ => (hc v).1.differentiableAt.hasFDerivAt)
  have hz : ⟪fderiv ℝ (nearest K) a w, w⟫ = 0 := by
    rw [(F.fderiv_nearest ha haK).2 w, inner_smul_left, real_inner_comm w (F.tangent a), hw,
      mul_zero]
  rw [d.fderiv]
  simp only [add_apply, sub_apply,
    ContinuousLinearMap.id_apply, FunLike.coe_sum, Finset.sum_apply, inner_add_left,
    inner_sub_left, sum_inner, hz, sub_zero, real_inner_self_eq_norm_sq]
  have hwpos : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 hw0) 2
  by_cases h : ∃ v, 0 < S.bump v a
  · obtain ⟨v, hv⟩ := h
    have hmem := (eq_zero_or_mem_closedBall v a).resolve_left hv.ne'
    rw [Finset.sum_eq_single v (fun u _ huv => ?_) (fun h => absurd (Finset.mem_univ v) h)]
    · rcases (hc v).2.2.2 w hw hw0 with ⟨h0, -⟩ | ⟨-, h1⟩
      · exact absurd h0 hv.ne'
      · nlinarith [(S.bump v).le_one (x := a)]
    · rcases (hc u).2.2.2 w hw hw0 with ⟨-, h1⟩ | ⟨h0, -⟩
      · exact h1
      · exact absurd ((eq_zero_or_mem_closedBall u a).resolve_left h0.ne')
          (Set.disjoint_left.1 (S.disjoint v u (Ne.symm huv)) hmem)
  · push Not at h
    rw [Finset.sum_eq_zero fun v _ => ?_]
    · linarith
    · rcases (hc v).2.2.2 w hw hw0 with ⟨-, h1⟩ | ⟨h0, -⟩
      · exact h1
      · exact absurd h0 (h v).not_gt

/-- The coordinates along an edge are local coordinates in which the web is the axis. -/
theorem isDiffeoAt_flatCoord (ha : a ∈ F.chart.source) (haK : a ∈ K.carrier) :
    IsDiffeoAt (S.flatCoord F) a ∧
      S.flatCoord F a = axisPoint (F.chart a 0) ∧
      ∀ᶠ x in 𝓝 a, x ∈ K.carrier ↔ normalCoord F S.field x = 0 := by
  obtain ⟨hs, hperp, hzero, hpos⟩ := field_props (S := S) ha haK
  obtain ⟨hπ, hnear⟩ := F.eventually_nearest ha haK
  have hπa : nearest K a = a := nearest_eq_self haK
  have hV0 : S.field a = 0 := hzero.self_of_nhds haK
  have hm : ∀ (m : E3 → E3), (∀ y ∈ F.chart.source, ContDiffAt ℝ ∞ m y) →
      SmoothNear (fun x => m (nearest K x)) a := fun m hm => by
    refine SmoothNear.comp ?_ hπ
    rw [hπa]
    filter_upwards [F.chart.open_source.mem_nhds ha] with y hy using hm y hy
  have hm1 := hm F.normal₁ fun y hy => F.contDiffAt_normal₁ hy
  have hm2 := hm F.normal₂ fun y hy => F.contDiffAt_normal₂ hy
  have hch : SmoothNear (fun x => F.chart (nearest K x) 0) a := by
    filter_upwards [hπ, tendsto_nearest haK (F.chart.open_source.mem_nhds ha)] with x h1 h2
    exact (contDiffAt_apply 0 _).comp x (ContDiffAt.comp x
      (F.smooth.contDiffAt (F.chart.open_source.mem_nhds h2)) h1)
  have hr : SmoothNear (fun x => ⟪S.field x, F.normal₁ (nearest K x)⟫) a := by
    filter_upwards [hs, hm1] with x h1 h2 using h1.inner ℝ h2
  have hi : SmoothNear (fun x => ⟪S.field x, F.normal₂ (nearest K x)⟫) a := by
    filter_upwards [hs, hm2] with x h1 h2 using h1.inner ℝ h2
  have hsm : SmoothNear (S.flatCoord F) a := by
    filter_upwards [hch, hr, hi] with x h1 h2 h3
    refine contDiffAt_euclidean.2 fun k => ?_
    fin_cases k
    · exact h1
    · exact h2
    · exact h3
  have hdiff : IsDiffeoAt (S.flatCoord F) a := by
    refine ⟨hsm, bijective_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)⟩
    have hcomp : ∀ k : Fin 3, fderiv ℝ (fun x => S.flatCoord F x k) a v = 0 := fun k => by
      have := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp a
        hsm.differentiableAt.hasFDerivAt).fderiv
      rw [show (fun x => S.flatCoord F x k) =
        (EuclideanSpace.proj (𝕜 := ℝ) k : E3 →L[ℝ] ℝ) ∘ S.flatCoord F from rfl, this]
      simp [hv]
    have hw : ∀ m : E3 → E3, SmoothNear (fun x => m (nearest K x)) a →
        fderiv ℝ (fun x => ⟪S.field x, m (nearest K x)⟫) a v =
          ⟪fderiv ℝ S.field a v, m a⟫ := fun m hm => by
      rw [fderiv_inner_apply ℝ hs.differentiableAt hm.differentiableAt, hV0, hπa, inner_zero_left,
        zero_add]
    have e1 := (hw F.normal₁ hm1).symm.trans (hcomp 1)
    have e2 := (hw F.normal₂ hm2).symm.trans (hcomp 2)
    have e0 : fderiv ℝ F.chart a (fderiv ℝ (nearest K) a v) 0 = 0 := by
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp a
        ((show HasFDerivAt F.chart _ (nearest K a) from
          hπa.symm ▸ (F.isDiffeoAt_chart ha).differentiableAt.hasFDerivAt).comp a
            hπ.differentiableAt.hasFDerivAt)).fderiv
      have := hcomp 0
      rw [show (fun x => S.flatCoord F x 0) =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ) ∘ (F.chart ∘ nearest K) from rfl,
        h] at this
      simpa [hπa] using this
    -- the tangential part
    have hπv : fderiv ℝ (nearest K) a v = 0 := by
      by_contra hne
      have hl : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
      have h0 : a + (0 : ℝ) • v = a := by simp
      have hc := (show HasFDerivAt (nearest K) _ (a + (0 : ℝ) • v) from
        h0.symm ▸ hπ.differentiableAt.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hl
      refine F.coord_velocity_ne_zero hc
        (Eventually.of_forall fun t => (nearest_spec ⟨a, haK⟩ _).1) ?_ (by simpa using hne) ?_
      · simpa [hπa] using ha
      · simpa [hπa] using e0
    obtain ⟨hT, -⟩ := F.fderiv_nearest ha haK
    set n := v - ⟪v, F.tangent a⟫ • F.tangent a with hn
    have hnT : ⟪n, F.tangent a⟫ = 0 := by
      rw [hn, inner_sub_left, inner_smul_left, F.inner_tangent_self ha]; simp
    have hVT : fderiv ℝ S.field a (F.tangent a) = 0 := by
      have hh := F.curve_chart ha haK
      have hc := F.hasDerivAt_curve (F.axis_mem_target ha haK)
      have ht : Tendsto F.curve (𝓝 (F.chart a 0)) (𝓝 a) := by
        simpa [hh] using hc.continuousAt.tendsto
      have e : (fun t => S.field (F.curve t)) =ᶠ[𝓝 (F.chart a 0)] fun _ => (0 : E3) := by
        filter_upwards [ht.eventually hzero, F.eventually_axis_mem ha haK] with t h1 h2
          using h1 (F.curve_mem h2).2.1
      have h := ((show HasFDerivAt S.field _ (F.curve (F.chart a 0)) from
        hh.symm ▸ hs.differentiableAt.hasFDerivAt).comp_hasDerivAt _ hc).unique
        ((hasDerivAt_const _ (0 : E3)).congr_of_eventuallyEq e)
      rw [hh] at h
      rw [EdgeFrame.tangent, unit, map_smul, h, smul_zero]
    have hn0 : n = 0 := by
      by_contra hne
      have h := hpos n hnT hne
      rw [F.eq_frame ha n, hnT] at h
      simp only [zero_smul, zero_add] at h
      rw [← real_inner_comm, inner_add_left, inner_smul_left, inner_smul_left] at h
      have hDn : fderiv ℝ S.field a (⟪n, F.normal₁ a⟫ • F.normal₁ a +
          ⟪n, F.normal₂ a⟫ • F.normal₂ a) = fderiv ℝ S.field a v := by
        have := F.eq_frame ha n
        rw [hnT, zero_smul, zero_add] at this
        rw [← this, hn, map_sub, map_smul, hVT, smul_zero, sub_zero]
      rw [hDn, real_inner_comm _ (F.normal₁ a), real_inner_comm _ (F.normal₂ a), e1, e2] at h
      simp at h
    have hv' : v = ⟪v, F.tangent a⟫ • F.tangent a := sub_eq_zero.1 (hn ▸ hn0)
    rw [hv', map_smul, hT] at hπv
    rw [hv']
    exact hπv
  have hval : S.flatCoord F a = axisPoint (F.chart a 0) := by
    refine coord_ext fun k => ?_
    fin_cases k <;> simp [flatCoord, normalCoord, axisPoint, hπa, hV0]
  refine ⟨hdiff, hval, ?_⟩
  obtain ⟨U, hU, hinj⟩ := hdiff.injOn_nhds
  filter_upwards [hU, tendsto_nearest haK hU, hnear, tendsto_nearest haK hzero, hzero] with
    x hx hπx hxn hz2 hz1
  constructor
  · intro hxK
    apply Complex.ext <;> simp [normalCoord, hz1 hxK]
  · intro hw
    have he : x = nearest K x := by
      refine hinj hx hπx (coord_ext fun k => ?_)
      have h0 : S.field (nearest K x) = 0 := hz2 hxn.2.1
      fin_cases k
      · simp [flatCoord, nearest_eq_self hxn.2.1]
      · have := congrArg Complex.re hw
        simp [flatCoord, normalCoord, h0] at this ⊢
        exact this
      · have := congrArg Complex.im hw
        simp [flatCoord, normalCoord, h0] at this ⊢
        exact this
    rw [he]
    exact hxn.2.1

/-- Two frames give transverse coordinates that differ by a factor or a conjugation. -/
theorem sameCoord_frames {G : EdgeFrame K} (ha : a ∈ F.chart.source) (haG : a ∈ G.chart.source)
    (haK : a ∈ K.carrier) :
    SameCoord (normalCoord F S.field) (normalCoord G S.field) a := by
  obtain ⟨-, hperp, -, -⟩ := field_props (S := S) haG haK
  have h1 : SmoothNear G.normal₁ a := by
    filter_upwards [G.chart.open_source.mem_nhds haG] with y hy using G.contDiffAt_normal₁ hy
  refine exists_multiplier F ha haK (N₁ := G.normal₁) (N₂ := G.normal₂) (T := G.tangent) h1
    (G.contDiffAt_tangent haG).continuousAt
    (fun h => by simpa [h] using G.inner_normal₁_self haG) ?_ ?_
  · filter_upwards [F.chart.open_source.mem_nhds ha, G.chart.open_source.mem_nhds haG]
      with q hqF hqG hqK
    obtain ⟨e, he, hT⟩ := F.exists_sign_tangent G hqF hqG hqK
    refine ⟨?_, rfl, e, he, hT⟩
    have := G.inner_normal₁_tangent q
    rw [hT, inner_smul_right] at this
    exact (mul_eq_zero.1 this).resolve_left (by rcases he with rfl | rfl <;> norm_num)
  · filter_upwards [hperp, tendsto_nearest haK (G.chart.open_source.mem_nhds haG)] with x hx hxs
    have := G.eq_frame hxs (S.field x)
    rw [hx, zero_smul, zero_add] at this
    exact this

/-- In the half ball of a vertex the transverse coordinate is that of the corner. -/
theorem sameCoord_corner {v : K.vertices} (ha : a ∈ F.chart.source) (haK : a ∈ K.carrier)
    (hv : a ∈ ball (v : E3) (S.radius v / 2)) :
    SameCoord (normalCoord F S.field) (S.cornerCoord v) a := by
  have hcl : a ∈ closedBall (v : E3) (S.radius v) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (half_le_self (S.radius_pos v).le))) hv
  have hsrc := S.closedBall_subset v hcl
  have ht := isTransverse (S := S) hsrc haK (notMem_vertices ha v)
  obtain ⟨hT, hl1, -⟩ := ht.smoothNear_lift
  refine exists_multiplier F ha haK (N₁ := lift₁ (S.cornerCoord v))
    (N₂ := lift₂ (S.cornerCoord v)) (T := coTangent (S.cornerCoord v)) hl1
    hT.contDiffAt.continuousAt ht.lift_props.2.2 ?_ ?_
  · filter_upwards [F.chart.open_source.mem_nhds ha, (S.model v).open_source.mem_nhds hsrc]
      with q hqF hqv hqK
    have hb := isTransverse (S := S) hqv hqK (notMem_vertices hqF v)
    obtain ⟨p1, p2, -⟩ := hb.lift_props
    obtain ⟨e, he, hTe⟩ := hb.exists_sign F hqF hqK
    refine ⟨?_, p2, e, he, hTe⟩
    rw [hTe, inner_smul_right] at p1
    exact (mul_eq_zero.1 p1).resolve_left (by rcases he with rfl | rfl <;> norm_num)
  · filter_upwards [isOpen_ball.mem_nhds hv] with x hx
    rw [field, Finset.sum_eq_single v (fun w _ hw => ?_) (fun h => absurd (Finset.mem_univ v) h),
      correction, (S.bump v).one_of_mem_closedBall (ball_subset_closedBall hx)]
    · simp [cornerField]
    · rw [correction, (eq_zero_or_mem_closedBall w x).resolve_right
        (Set.disjoint_left.1 (S.disjoint v w (Ne.symm hw))
          ((ball_subset_closedBall.trans (closedBall_subset_closedBall
            (half_le_self (S.radius_pos v).le))) hx)), zero_smul]

end Scaffold

end GaugeAnalysis.WebAtlas

end
