/-
Holonomies around a knot, far out on a sum along a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.Near
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TubeHolonomy

/-!
# Holonomies around a knot

A connection on the cylinder over a three-manifold which is flat in a tube about a knot, with a
twist, has a holonomy other than `1` around each loop in the tube which goes around once.  A
parallel section over the universal cover of the tube and its translate by one period have a
constant distance, so there is one lower bound for all these loops and all gauges.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.turn_mul_transport`: parallel sections along a
  curve.
* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.exists_le_norm_transport_sub_one`: the bound.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

namespace MetricBundle.IsParallelAlong

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {X : Type*} [TopologicalSpace X] {f : X → M} {u v : X → V}

omit [FiniteDimensional ℝ E] in
theorem sub (hu : F.IsParallelAlong f u) (hv : F.IsParallelAlong f v) :
    F.IsParallelAlong f fun z => u z - v z := fun x => by
  obtain ⟨s, hs, hus⟩ := hu x
  obtain ⟨t, ht, hvt⟩ := hv x
  refine ⟨fun y => s y + (-1 : ℝ) • t y, ?_, ?_⟩
  · filter_upwards [hs, ht] with y h1 h2 using h1.add (h2.const_smul (-1))
  · filter_upwards [hus, hvt] with z h1 h2
    rw [h1, h2, neg_one_smul, sub_eq_add_neg]

omit [FiniteDimensional ℝ E] in
/-- Parallel sections have constant length. -/
theorem norm_eq_of_continuous [BoundarylessManifold I M] [PreconnectedSpace X]
    (hu : F.IsParallelAlong f u) (hf : Continuous f) (x y : X) : ‖u x‖ = ‖u y‖ := by
  have h1 : IsLocallyConstant fun x => ‖u x‖ := (IsLocallyConstant.iff_eventually_eq _).2
    fun x => by
      obtain ⟨s, hs, hus⟩ := hu x
      obtain ⟨O, hO, h1, hxO, hOc⟩ := PropertyP.exists_isOpen_isPreconnected (I := I) hs
      filter_upwards [hus, hf.continuousAt.preimage_mem_nhds (h1.mem_nhds hxO)] with z h2 hz
      rw [h2, hus.self_of_nhds]
      exact norm_eq_of_deriv_eq_zero h1 hOc (fun y hy => (hO hy).1.isDiffAt)
        (fun y hy i => congrArg (fun a : PiLp 2 fun _ : Fin n => V => a i) (hO hy).2) hz hxO
  exact h1.apply_eq_of_preconnectedSpace x y

end MetricBundle.IsParallelAlong

variable {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {k : T.Index} {γ : ℝ → M}

/-- **Parallel sections along a curve** are conjugated by the holonomy. -/
theorem QuaternionBundle.turn_mul_transport (hA : F.IsConnection A) (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (hk : ∀ t, γ t ∈ T.source k) {ξ : ℝ → ℍ[ℝ]} (h0 : ∀ t, ξ t ≠ 0)
    (hξ : (F.between hA hA).IsParallelAlong γ ξ) (t : ℝ) :
    F.turn k (γ t) (ξ t) * PropertyP.transport (F.alongCurve k A γ) t =
      PropertyP.transport (F.alongCurve k A γ) t * F.turn k (γ 0) (ξ 0) := by
  have hα := isImaginaryPath_alongCurve hA hγ hk
  set α := F.alongCurve k A γ with hα'
  let q (s : ℝ) : ℍ[ℝ] := F.turn k (γ s) (ξ s)
  have hq (s : ℝ) : HasDerivAt q (q s * α s - α s * q s) s := by
    obtain ⟨w, hw, hξw⟩ := hξ s
    have h1 := hw.self_of_nhds
    have h2 : ξ s = w (γ s) := hξw.self_of_nhds
    have h3 : F.defect A A w (γ s) = 0 := QuaternionBundle.gradient_between hA hA w ▸ h1.2
    have h4 := hasDerivAt_read_gaugeTransform (A := A) (hγ.mdifferentiableAt (by simp)) (hk s)
      (w := w) (show F.IsSmoothAt w (γ s) from h1.1).isDiffAt (h2 ▸ h0 s)
    have h5 : F.alongCurve k (F.gaugeTransform w A) γ s = α s := by
      have h6 : F.gaugeTransform w A (γ s) = A (γ s) := PiLp.ext fun i => by
        have h7 := gaugeTransform_sub_apply (F := F) (A := A) (B := A) (h2 ▸ h0 s) i
        rwa [h3, PiLp.zero_apply, mul_zero, sub_eq_zero] at h7
      simp only [hα', alongCurve, h6]
    have h6 : q s = F.read k w (γ s) := congrArg (F.turn k (γ s)) h2
    rw [h5, ← h6] at h4
    exact h4.congr_of_eventuallyEq (hξw.mono fun r hr => congrArg (F.turn k (γ r)) hr)
  have h (s : ℝ) : HasDerivAt
      (fun s => star (PropertyP.transport α s) * q s * PropertyP.transport α s) 0 s := by
    refine (((hα.hasDerivAt_star_transport s).mul (hq s)).mul
      (PropertyP.hasDerivAt_transport hα.continuous s)).congr_deriv ?_
    rw [Pi.mul_apply]
    noncomm_ring
  have h4 := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
  rw [PropertyP.transport_zero hα.continuous, star_one, one_mul, mul_one] at h4
  have h6 := congrArg (PropertyP.transport α t * ·) h4
  simpa only [← mul_assoc, hα.transport_mul_star, one_mul] using h6

end General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}

/-- **Far out on the sum** the holonomies around the knot of a connection with a twist are not close
to one. -/
theorem CircleSum.IsSplit.exists_le_norm_transport_sub_one {L E' H' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L]
    {T' : MetricFrame I' L 4} {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ : ℝ}
    {S : CircleSum N.Slice L M u ℓ} {G : T.Stretch} {Q : (M → FormSpace) → M → FormSpace}
    {F' : QuaternionBundle T'} {Q' : (L → FormSpace) → L → FormSpace} (h : S.IsSplit W G Q F' Q')
    {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : N.term.IsCritical B)
    (hB' : N.bundle.HasTwist (S.tube '' {p | ‖p.2‖ < S.size 2}) B) :
    ∃ c > 0, ∀ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (k : T₁.Index)
      (A : M → FormSpace) (γ : ℝ → M) (t ν : ℝ) (z : Circle) (v : ℝ → ℂ),
      F.IsIdentification F₁.toMetricBundle (.refl M) → ContMDiff 𝓘(ℝ) I ∞ γ →
      (∀ s, γ (s + 1) = γ s) → (∀ s, γ s ∈ T₁.source k) → S.size 2 < |t| → |ν| = 1 →
      (∀ s, ‖v s‖ < S.size 2 ∧
        γ s = S.outer (t, S.tube (z * Circle.exp (2 * Real.pi * ν * s), v s))) →
      (∀ y, A (S.outer (t, y)) = liftForm (B y)) →
        c ≤ ‖PropertyP.transport (F₁.alongCurve k A γ) 1 - 1‖ := by
  have hb : 0 < S.size 2 := S.size_pos.trans (S.strictMono_size (by decide))
  have h0 (p : Circle × ℂ) (hp : ‖p.2‖ < S.size 2) := h.curvature_tube hB hp.le
  let x₀ : {x : ℝ × ℂ | ‖x.2‖ < S.size 2} := ⟨(0, 0), by simpa using hb⟩
  obtain ⟨g, hg, hg1⟩ := hB'.exists_ne S.isTube one_pos hB.1 h0 x₀.2
  let σ (x : {x : ℝ × ℂ | ‖x.2‖ < S.size 2}) : {x : ℝ × ℂ | ‖x.2‖ < S.size 2} :=
    ⟨(x.1.1 + 1, x.1.2), x.2⟩
  have hσ : Continuous σ := by fun_prop
  have hf : Continuous (torusCover S.tube 1 (S.size 2)) :=
    S.isTube.isLocalHomeomorph_tubeCover.continuous.comp (g := tubeCover S.tube)
      (f := fun x : {x : ℝ × ℂ | ‖x.2‖ < S.size 2} =>
        (⟨(2 * Real.pi / 1 * x.1.1, x.1.2), x.2⟩ : TubeCover (S.size 2))) (by fun_prop)
  have hfσ : torusCover S.tube 1 (S.size 2) ∘ σ = torusCover S.tube 1 (S.size 2) := by
    funext x
    simp only [Function.comp_apply, torusCover, tubeCover, σ, div_one, mul_add, mul_one,
      Circle.periodic_exp _]
  have : PreconnectedSpace {x : ℝ × ℂ | ‖x.2‖ < S.size 2} := by
    refine isPreconnected_iff_preconnectedSpace.1 (Convex.isPreconnected ?_)
    simpa [Metric.ball, preimage] using
      (convex_ball (0 : ℂ) (S.size 2)).linear_preimage (LinearMap.snd ℝ ℝ ℂ)
  have hd := (hfσ ▸ hg.comp hσ).sub hg
  have h1 (x) : ‖g (σ x) - g x‖ = ‖g (σ x₀) - g x₀‖ := hd.norm_eq_of_continuous hf x x₀
  have h2 (x) : ‖g x‖ = ‖g x₀‖ := hg.norm_eq_of_continuous hf x x₀
  have h3 : 0 < ‖g (σ x₀) - g x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hg1)
  have h4 : 0 < ‖g x₀‖ := by
    have h5 := norm_sub_le (g (σ x₀)) (g x₀)
    rw [h2] at h5
    linarith
  refine ⟨‖g (σ x₀) - g x₀‖ / (2 * ‖g x₀‖), by positivity, ?_⟩
  intro T₁ F₁ k A γ t ν z v hF hγ hγ1 hk ht hν hv hA
  have hj : N.bundle.toMetricBundle.cylinder.IsIdentification F₁.toMetricBundle S.outer := by
    simpa using h.isIdentification_outer.trans hF
  have hs (y : N.Slice) : (t, y) ∈ S.outer.source := by
    rw [S.source_outer]
    exact fun h => (ht.trans_le h.1).not_ge (S.strictMono_size.monotone (by decide))
  have hγt (s : ℝ) : γ s ∈ S.outer.target := (hv s).2 ▸ S.outer.map_source (hs _)
  -- the loop over the universal cover of the solid torus
  obtain ⟨a, ha⟩ := Circle.exp_surjective z
  let ζ (s : ℝ) : {x : ℝ × ℂ | ‖x.2‖ < S.size 2} := ⟨(a / (2 * Real.pi) + ν * s, v s), (hv s).1⟩
  have hζ (s : ℝ) : (S.outer.symm (γ s)).2 = torusCover S.tube 1 (S.size 2) (ζ s) := by
    rw [(hv s).2, S.outer.left_inv (hs _)]
    simp only [torusCover, ζ]
    rw [← ha, ← Circle.exp_add]
    congr 3
    field_simp
  have hφ (s : ℝ) : ContinuousAt (fun x => (S.outer.symm x).2) (γ s) :=
    continuousAt_snd.comp (S.outer.symm.continuousAt (hγt s))
  have hζc : Continuous ζ := by
    have h5 : Continuous fun s => S.tube (Circle.exp (2 * Real.pi / 1 * (ζ s).1.1), v s) :=
      (continuous_iff_continuousAt.2 fun s => (hφ s).comp hγ.continuous.continuousAt).congr hζ
    have h6 := (S.isTube.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
      S.isTube.injective).isInducing.continuous_iff.2 h5
    exact ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
      (continuous_snd.comp h6)).subtype_mk _
  -- a connection which agrees with the given one along the loop
  obtain ⟨A₁, hA₁, hAγ⟩ : ∃ A₁, F₁.IsConnection A₁ ∧ ∀ s, A₁ =ᶠ[𝓝 (γ s)] S.constant B := by
    have h5 (x : M) (i : Fin 4) : (S.constant B x i).re = 0 :=
      Fin.cases rfl (fun i => hB.1.2 _ i) i
    have h6 : N.bundle.cylinder.IsConnection fun q => liftForm (B q.2) :=
      hB.1.path.isConnection_pathForm
    obtain ⟨f, hf, hfγ⟩ := MetricBundle.exists_isSmooth_eventuallyEq (F := F₁.imaginaryForms)
      (Function.Periodic.compact_of_continuous hγ1 one_ne_zero hγ.continuous).isClosed
      S.outer.open_target (range_subset_iff.2 hγt) fun x hx =>
        QuaternionBundle.isParallel_imaginaryPart.isSmoothAt
          ((hj.symm.forms.isSmoothAt_comp_iff (f := fun q => liftForm (B q.2)) hx).2
            (h6.1.isSmoothAt _))
    refine ⟨_, QuaternionBundle.isConnection_toForm hf, fun s => ?_⟩
    filter_upwards [hfγ _ (mem_range_self s)] with x hx
    rw [hx]
    exact toForm_imaginaryPart (h5 x)
  have hξ : (F₁.between hA₁ hA₁).IsParallelAlong γ (g ∘ ζ) := fun s => by
    obtain ⟨w, hw, hgw⟩ := hg (ζ s)
    refine ⟨fun x => w (S.outer.symm x).2, ?_, ?_⟩
    · rw [← hζ] at hw
      filter_upwards [S.outer.open_target.mem_nhds (hγt s), hAγ s, (hφ s).eventually hw]
        with x hx hxA hxw
      have h5 := hxw.2
      rw [QuaternionBundle.gradient_between] at h5
      have h6 := QuaternionBundle.isSmoothAt_comp_snd hxw.1
      have h7 := QuaternionBundle.defect_comp (A := fun q => liftForm (B q.2))
        (B := fun q => liftForm (B q.2)) hj.symm hx h6.isDiffAt
      rw [QuaternionBundle.defect_liftForm hxw.1, h5, show liftForm 0 = 0 from
        PiLp.ext (Fin.cases rfl fun _ => rfl)] at h7
      refine ⟨(hj.symm.isSmoothAt_comp_iff (f := fun q => w q.2) hx).2 h6, ?_⟩
      rw [QuaternionBundle.gradient_between, ← h7]
      exact PiLp.ext fun i => by
        rw [QuaternionBundle.defect_apply, QuaternionBundle.defect_apply, hxA]
        rfl
    · filter_upwards [hζc.continuousAt.eventually hgw] with r hr
      exact hr.trans (congrArg w (hζ r).symm)
  have h5 := QuaternionBundle.turn_mul_transport hA₁ hγ hk (fun s => norm_pos_iff.1 (by
    rwa [Function.comp_apply, h2])) hξ 1
  have h6 : F₁.alongCurve k A₁ γ = F₁.alongCurve k A γ := funext fun s => by
    have h7 : A₁ (γ s) = A (γ s) := by
      rw [(hAγ s).self_of_nhds, CircleSum.constant, (hv s).2, S.outer.left_inv (hs _), hA]
    simp only [QuaternionBundle.alongCurve, h7]
  have h7 : γ 1 = γ 0 := by simpa using hγ1 0
  have h8 : v 1 = v 0 := by
    have h9 := (hζ 1).symm.trans ((congrArg (fun x => (S.outer.symm x).2) h7).trans (hζ 0))
    exact congrArg Prod.snd (S.isTube.injective h9)
  have h9 : ‖g (ζ 1) - g (ζ 0)‖ = ‖g (σ x₀) - g x₀‖ := by
    rcases eq_or_eq_neg_of_abs_eq hν with rfl | rfl
    · rw [← h1 (ζ 0)]
      congr 3
      exact Subtype.ext (Prod.ext (by simp [ζ, σ]) h8)
    · rw [← h1 (ζ 1), norm_sub_rev]
      congr 3
      exact Subtype.ext (Prod.ext (by simp [ζ, σ]) h8.symm)
  have h10 : ‖PropertyP.transport (F₁.alongCurve k A₁ γ) 1‖ = 1 :=
    (QuaternionBundle.isImaginaryPath_alongCurve hA₁ hγ hk).norm_transport 1
  rw [← h6]
  set a := PropertyP.transport (F₁.alongCurve k A₁ γ) 1
  rw [h7, Function.comp_apply, Function.comp_apply] at h5
  set q := F₁.turn k (γ 0) (g (ζ 0)) with hq
  set q' := F₁.turn k (γ 0) (g (ζ 1)) with hq'
  have h11 : ‖q' - q‖ = ‖g (σ x₀) - g x₀‖ := by
    rw [hq, hq', ← map_sub, LinearIsometryEquiv.norm_map, h9]
  have h12 : ‖q‖ = ‖g x₀‖ := ((F₁.turn k (γ 0)).norm_map _).trans (h2 _)
  have h13 : (q' - q) * a = (a - 1) * q - q * (a - 1) := by
    rw [sub_mul, h5]
    noncomm_ring
  have h14 := (congrArg norm h13).trans_le (norm_sub_le _ _)
  rw [norm_mul, norm_mul, norm_mul, h10, h11, h12] at h14
  rw [div_le_iff₀ (by positivity)]
  linarith

end FurtherProofs.InstantonKnot
