/-
Spanning surfaces in the exterior of a link.
-/
import Canon.Knot.SpanningSurface
import Canon.Lemmas.FurtherTheory.Faithful.Charts.ImplicitKernel
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.TopManifold.SubtypeChart
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Spanning surfaces in the exterior of a link

A spanning surface of a link can also be taken in the exterior of the link: it is then a surface,
properly embedded in the exterior, whose boundary meets each meridian transversally in one point.
These are the parts in the exterior of the surfaces bounded by the link, see the files
`Canon/Lemmas/Knot/ExteriorSurface/Extension.lean` and
`Canon/Lemmas/Knot/ExteriorSurface/Restriction.lean`.

## Main definition

* `Knot.Tube.IsExteriorSurface`

## Main result

* `Knot.Tube.IsExteriorSurface.exists_point`: near the boundary the surface meets each circle of the
  tube in one point, which depends smoothly on the circle.
-/

open Filter Metric Set Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n} {T : Tube L} {S : Set M} {i : Fin n}

/-- The subset `S` of the exterior of the tube is a **spanning surface of the link in the
exterior**: a compact surface, properly embedded in the exterior, each of whose components has
non-empty boundary, and whose boundary meets each meridian of the boundary tori transversally in one
point. -/
structure IsExteriorSurface (T : Tube L) (S : Set M) : Prop where
  /-- The surface is compact. -/
  isCompact : IsCompact S
  /-- It lies in the exterior. -/
  subset_exterior : S ⊆ T.exterior
  /-- Each component has points on the boundary tori. -/
  nonempty_inter : ∀ p ∈ S, (connectedComponentIn S p ∩ ⋃ i, T.boundaryTorus i).Nonempty
  /-- Off the boundary tori it is a smooth surface without boundary. -/
  isSurfaceAt : ∀ p ∈ S \ ⋃ i, T.boundaryTorus i, IsSurfaceAt S p
  /-- It meets each meridian in one point. -/
  existsUnique : ∀ i t, ∃! u : Circle, T i (t, u) ∈ S
  /-- There it is a half-plane in a chart in which the exterior is a half-space, and it crosses the
  meridian. -/
  exists_chart : ∀ i t (u : Circle), T i (t, u) ∈ S → ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M,
    T i (t, u) ∈ φ.source ∧
    φ '' (φ.source ∩ S) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
    φ '' (φ.source ∩ T.exterior) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ y 1} ∧
    deriv (fun θ : ℝ => φ (T i (t, (u * Circle.exp θ : Circle))) 0) 0 ≠ 0

/-- Near a point of the boundary the surface is the graph of a smooth angle. -/
theorem IsExteriorSurface.exists_eventually_section (h : T.IsExteriorSurface S) {t₀ : ℝ}
    {u₀ : Circle} (h₀ : T i (t₀, u₀) ∈ S) : ∃ ψ : ℝ × ℝ → ℝ, ψ (t₀, 1) = 0 ∧
      (∀ᶠ q in 𝓝 (t₀, (1 : ℝ)), ContDiffAt ℝ ∞ ψ q) ∧
      ∀ᶠ v : (ℝ × ℝ) × ℝ in 𝓝 ((t₀, 1), 0), 1 ≤ v.1.2 →
        (T i (v.1.1, √v.1.2 * (u₀ * Circle.exp v.2 : Circle)) ∈ S ↔ ψ v.1 = v.2) := by
  obtain ⟨φ, hφ, hp, h1, h2, h3⟩ := h.exists_chart i t₀ u₀ h₀
  let w : (ℝ × ℝ) × ℝ → ℝ × ℂ := fun v => (v.1.1, √v.1.2 * (u₀ * Circle.exp v.2 : Circle))
  let A : (ℝ × ℝ) × ℝ → ℝ := fun v => φ (T i (w v)) 0
  have hw {v : (ℝ × ℝ) × ℝ} (hv : 0 < v.1.2) : ContDiffAt ℝ ∞ w v := by
    have h4 : ContDiffAt ℝ ∞ (fun v : (ℝ × ℝ) × ℝ => √v.1.2) v :=
      (contDiffAt_fst.snd).sqrt hv.ne'
    have h5 : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × ℝ => ((u₀ * Circle.exp v.2 : Circle) : ℂ) := by
      simp only [Circle.coe_mul, Circle.coe_exp]
      exact contDiff_const.mul ((Complex.contDiff_exp.restrict_scalars ℝ (𝕜' := ℂ)).comp
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))
    exact (contDiffAt_fst.fst).prodMk
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp v h4).mul h5.contDiffAt)
  have hw0 : w ((t₀, 1), 0) = (t₀, (u₀ : ℂ)) := by simp [w]
  have hTw {v : (ℝ × ℝ) × ℝ} (hv : 0 < v.1.2) : ContinuousAt (fun v => T i (w v)) v :=
    (T.contMDiff_self i).continuous.continuousAt.comp (hw hv).continuousAt
  have hev : ∀ᶠ v in 𝓝 ((t₀, (1 : ℝ)), (0 : ℝ)), 0 < v.1.2 ∧ T i (w v) ∈ φ.source := by
    refine (continuous_fst.snd.continuousAt.eventually (lt_mem_nhds one_pos)).and
      ((hTw one_pos).eventually (φ.open_source.mem_nhds ?_))
    simp only [hw0]
    exact hp
  have hA : ∀ᶠ v in 𝓝 ((t₀, (1 : ℝ)), (0 : ℝ)), ContDiffAt ℝ ∞ A v := by
    filter_upwards [hev] with v hv
    have h4 : ContDiffAt ℝ ∞ (fun v => φ (T i (w v))) v := by
      rw [← contMDiffAt_iff_contDiffAt]
      exact (contMDiffAt_of_mem_maximalAtlas hφ hv.2).comp v
        ((T.contMDiff_self i _).comp v (hw hv.1).contMDiffAt)
    exact (EuclideanSpace.proj (0 : Fin 3) : _ →L[ℝ] ℝ).contDiff.contDiffAt.comp v h4
  have hA0 := hA.self_of_nhds
  -- the derivative along the meridian does not vanish
  have hi : (fderiv ℝ A ((t₀, 1), 0) ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have h4 : HasDerivAt (fun θ => A ((t₀, 1), θ)) (fderiv ℝ A ((t₀, 1), 0) (0, 1)) 0 :=
      (hA0.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id _))
    have h5 : fderiv ℝ A ((t₀, 1), 0) (0, 1) ≠ 0 := by
      rw [← h4.deriv]
      simpa [A, w] using h3
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h5),
      ContinuousLinearMap.ext_ring (by simp)⟩
  obtain ⟨ψ, hψ0, hψ⟩ := FurtherTheory.Faithful.exists_smooth_implicit hA hi
  have hAu : A ((t₀, 1), 0) = 0 := by
    have h4 := ((TopManifold.mem_iff_of_image_source_inter_eq φ h1 hp).1 h₀).1
    simpa [A, w] using h4
  refine ⟨ψ, hψ0, hψ.mono fun q hq => hq.1, ?_⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hψc : ContinuousAt ψ (t₀, 1) := hψ.self_of_nhds.1.continuousAt
  have h4 := hA0.eventually_apply_eq_iff_implicitFunction hn hi
  have h5 : Tendsto (fun v : (ℝ × ℝ) × ℝ => (v.1, ψ v.1)) (𝓝 ((t₀, 1), 0)) (𝓝 ((t₀, 1), 0)) := by
    have h6 : ContinuousAt (fun v : (ℝ × ℝ) × ℝ => (v.1, ψ v.1)) ((t₀, 1), 0) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.fst) (x := ((t₀, (1 : ℝ)), (0 : ℝ))) hψc
        continuousAt_fst)
    simpa only [ContinuousAt, hψ0] using h6
  filter_upwards [hev, h4, h5.eventually h4, continuousAt_fst.eventually hψ]
    with v hv hv4 hv5 hv6 hv1
  have hex : T i (w v) ∈ T.exterior := T.apply_mem_exterior_iff.2 (by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.one_le_sqrt.2 hv1)
  have h7 : T i (w v) ∈ S ↔ A v = 0 := by
    rw [TopManifold.mem_iff_of_image_source_inter_eq φ h1 hv.2]
    exact and_iff_left ((TopManifold.mem_iff_of_image_source_inter_eq φ h2 hv.2).1 hex)
  have h8 := hv5.1 hv6.2.1
  rw [hAu] at hv4
  rw [← h8, ← hv4]
  exact h7

/-- Near a point of the boundary the surface meets each circle in one point, which depends smoothly
on the circle. -/
theorem IsExteriorSurface.exists_eventually_point (h : T.IsExteriorSurface S) (i : Fin n) (t₀ : ℝ)
    {a : ℝ → Circle} (ha : ∀ t, T i (t, a t) ∈ S) :
    ∃ σ : ℝ × ℝ → Circle, ∀ᶠ q in 𝓝 (t₀, (1 : ℝ)), ContDiffAt ℝ ∞ (fun q => (σ q : ℂ)) q ∧
      0 < ((σ q : ℂ) * conj (a q.1 : ℂ)).re ∧
        (1 ≤ q.2 → ∀ u : Circle, T i (q.1, √q.2 * u) ∈ S ↔ u = σ q) := by
  have := L.t2Space
  have hau t (u : Circle) (hu : T i (t, u) ∈ S) : u = a t := (h.existsUnique i t).unique hu (ha t)
  obtain ⟨ψ, hψ0, hψ, hψS⟩ := h.exists_eventually_section (ha t₀)
  let σ (q : ℝ × ℝ) : Circle := a t₀ * Circle.exp (ψ q)
  have hσ : ∀ᶠ q in 𝓝 (t₀, (1 : ℝ)), ContDiffAt ℝ ∞ (fun q => (σ q : ℂ)) q := by
    filter_upwards [hψ] with q hq
    simp only [σ, Circle.coe_mul, Circle.coe_exp]
    exact contDiffAt_const.mul
      ((Complex.contDiff_exp.restrict_scalars ℝ (𝕜' := ℂ)).contDiffAt.comp q
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp q hq).mul contDiffAt_const))
  have hσ0 : σ (t₀, 1) = a t₀ := by simp [σ, hψ0]
  have hσc : ContinuousAt σ (t₀, 1) :=
    continuousAt_const.mul (Circle.exp.continuous.continuousAt.comp hψ.self_of_nhds.continuousAt)
  -- the surface meets the circles in the points `σ`
  have hS : ∀ᶠ q in 𝓝 (t₀, (1 : ℝ)), ∀ u ∈ (univ : Set Circle),
      1 ≤ q.2 → (T i (q.1, √q.2 * u) ∈ S ↔ u = σ q) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
    by_cases hu : u = a t₀
    · let θ (z : (ℝ × ℝ) × Circle) : ℝ := Complex.arg (z.2 * (a t₀)⁻¹ : Circle)
      have hθ (z) : a t₀ * Circle.exp (θ z) = z.2 := by
        rw [Circle.exp_arg, mul_comm, inv_mul_cancel_right]
      have hθ0 : θ ((t₀, 1), u) = 0 := by simp [θ, hu]
      have hθc : ContinuousAt θ ((t₀, 1), u) := by
        refine ContinuousAt.comp (f := fun z : (ℝ × ℝ) × Circle => ((z.2 * (a t₀)⁻¹ : Circle) : ℂ))
          (Complex.continuousAt_arg ?_) (by fun_prop)
        simp [hu]
      have h1 : Tendsto (fun z : (ℝ × ℝ) × Circle => (z.1, θ z)) (𝓝 ((t₀, 1), u))
          (𝓝 ((t₀, 1), 0)) := by
        have h2 := continuousAt_fst.prodMk hθc
        rwa [ContinuousAt, hθ0] at h2
      have h2 : Tendsto (fun z : (ℝ × ℝ) × Circle => ψ z.1) (𝓝 ((t₀, 1), u)) (𝓝 0) := by
        have h3 : ContinuousAt (fun z : (ℝ × ℝ) × Circle => ψ z.1) ((t₀, 1), u) :=
          ContinuousAt.comp (f := Prod.fst) (x := ((t₀, (1 : ℝ)), u)) hψ.self_of_nhds.continuousAt
            continuousAt_fst
        rwa [ContinuousAt, hψ0] at h3
      filter_upwards [h1.eventually hψS, h2.eventually (Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos)
        Real.pi_pos)] with z hz hz' hz1
      have h3 := hz hz1
      simp only [hθ] at h3
      rw [h3]
      constructor
      · intro h4
        rw [← hθ z, ← h4]
      · intro h4
        have h5 : Complex.arg (Circle.exp (ψ z.1)) = ψ z.1 := Circle.arg_exp hz'.1 hz'.2.le
        rw [← h5]
        simp only [θ, h4, σ, mul_comm (a t₀), mul_inv_cancel_right]
    · have h1 : ∀ᶠ z : (ℝ × ℝ) × Circle in 𝓝 ((t₀, 1), u), T i (z.1.1, √z.1.2 * z.2) ∉ S := by
        have h2 : Continuous fun z : (ℝ × ℝ) × Circle => T i (z.1.1, √z.1.2 * z.2) :=
          (T.contMDiff_self i).continuous.comp (by fun_prop)
        refine h2.continuousAt.eventually
          (h.isCompact.isClosed.isOpen_compl.mem_nhds fun h3 => hu ?_)
        exact hau t₀ u (by simpa using h3)
      have h2 : ∀ᶠ z : (ℝ × ℝ) × Circle in 𝓝 ((t₀, 1), u), z.2 ≠ σ z.1 := by
        have h3 : ContinuousAt (fun z : (ℝ × ℝ) × Circle => σ z.1) ((t₀, 1), u) :=
          ContinuousAt.comp (f := Prod.fst) (x := ((t₀, (1 : ℝ)), u)) hσc continuousAt_fst
        exact (continuousAt_snd.ne_iff_eventually_ne h3).1 (by simpa [hσ0] using hu)
      filter_upwards [h1, h2] with z hz hz' _
      exact iff_of_false hz hz'
  have h1 : ContinuousAt (fun q : ℝ × ℝ => (q.1, (1 : ℝ))) (t₀, 1) := by fun_prop
  have ha1 : ∀ᶠ q in 𝓝 (t₀, (1 : ℝ)), a q.1 = σ (q.1, 1) := by
    filter_upwards [h1.eventually hS] with q hq
    exact (hq _ (mem_univ _) le_rfl).1 (by simpa using ha q.1)
  have hpos : ∀ᶠ q in 𝓝 (t₀, (1 : ℝ)), 0 < ((σ q : ℂ) * conj (σ (q.1, 1) : ℂ)).re := by
    have h2 : ContinuousAt (fun q => ((σ q : ℂ) * conj (σ (q.1, 1) : ℂ)).re) (t₀, 1) := by
      have h3 : ContinuousAt (fun q => (σ q : ℂ)) (t₀, 1) := by fun_prop
      exact Complex.continuous_re.continuousAt.comp
        (h3.mul (Complex.continuous_conj.continuousAt.comp
        (ContinuousAt.comp (f := fun q : ℝ × ℝ => (q.1, (1 : ℝ))) (x := (t₀, (1 : ℝ))) h3 h1)))
    refine h2.eventually (lt_mem_nhds ?_)
    simp [Complex.mul_conj]
  refine ⟨σ, ?_⟩
  filter_upwards [hσ, hS, ha1, hpos] with q h2 h3 h4 h5
  exact ⟨h2, h4 ▸ h5, fun h6 u => h3 u (mem_univ u) h6⟩

/-- Near the boundary the surface meets each circle in one point, which is a smooth function of the
circle that extends over the whole solid torus. -/
theorem IsExteriorSurface.exists_point (h : T.IsExteriorSurface S) (i : Fin n) :
    ∃ c : ℝ × ℝ → ℂ, ContDiff ℝ ∞ c ∧ (∀ q, ‖c q‖ = 1) ∧
      (∀ t s, c (t + 2 * Real.pi, s) = c (t, s)) ∧ ∀ᶠ s in 𝓝[≥] (1 : ℝ),
        ∀ t (u : Circle), T i (t, √s * u) ∈ S ↔ (u : ℂ) = c (t, s) := by
  choose a ha hau using h.existsUnique i
  have hT {t t' : ℝ} (ht : Circle.exp t = Circle.exp t') (w : ℂ) : T i (t, w) = T i (t', w) := by
    obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.1 ht
    have h1 : Function.Periodic (fun t => T i (t, w)) (2 * Real.pi) := fun t => T.periodic i t w
    exact h1.int_mul k t'
  have haT {t t' : ℝ} (ht : Circle.exp t = Circle.exp t') : a t = a t' :=
    hau t' _ (by simpa only [hT ht] using ha t)
  let P (σ : ℝ × ℝ → Circle) (q : ℝ × ℝ) : Prop := ContDiffAt ℝ ∞ (fun q => (σ q : ℂ)) q ∧
      0 < ((σ q : ℂ) * conj (a q.1 : ℂ)).re ∧
        (1 ≤ q.2 → ∀ u : Circle, T i (q.1, √q.2 * u) ∈ S ↔ u = σ q)
  have hP t₀ : ∃ σ, ∀ᶠ q in 𝓝 (t₀, (1 : ℝ)), P σ q := h.exists_eventually_point i t₀ ha
  -- the points are smooth near each circle of small radius
  have hρ : ∀ᶠ s in 𝓝 (1 : ℝ), ∀ t ∈ Icc (-Real.pi) Real.pi, ∃ σ, ∀ᶠ q in 𝓝 (t, s), P σ q := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t₀ _ => ?_
    obtain ⟨σ, hσ⟩ := hP t₀
    have h1 : Tendsto Prod.swap (𝓝 ((1 : ℝ), t₀)) (𝓝 (t₀, 1)) := continuous_swap.tendsto _
    filter_upwards [h1.eventually hσ.eventually_nhds] with q hq
    exact ⟨σ, hq⟩
  obtain ⟨ρ, hρ1, hρ⟩ : ∃ ρ > 1, ∀ s ∈ Icc 1 ρ, ∀ z : Circle,
      ∃ σ, ∀ᶠ q in 𝓝 (Complex.arg z, s), P σ q := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hρ
    refine ⟨1 + ε / 2, by linarith, fun s hs z => hball ?_ _
      ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
    linarith [hs.2]
  -- the values that are allowed on a circle form a convex set
  let Z (y : Circle × ℝ) : Set ℂ := {v | 0 < (v * conj (a (Complex.arg y.1) : ℂ)).re ∧
    (y.2 ∈ Icc 1 ρ → ∃ u : Circle, v = u ∧ T i (Complex.arg y.1, √y.2 * u) ∈ S)}
  have hZ (y) : Convex ℝ (Z y) := by
    by_cases hy : y.2 ∈ Icc 1 ρ
    · refine Set.Subsingleton.convex fun v hv v' hv' => ?_
      obtain ⟨σ, hσ⟩ := hρ _ hy y.1
      obtain ⟨u, rfl, hu⟩ := hv.2 hy
      obtain ⟨u', rfl, hu'⟩ := hv'.2 hy
      have h1 := hσ.self_of_nhds.2.2 hy.1
      rw [(h1 u).1 hu, (h1 u').1 hu']
    · have h1 : Z y = {v | 0 < (v * conj (a (Complex.arg y.1) : ℂ)).re} :=
        Set.ext fun v => and_iff_left fun h2 => (hy h2).elim
      rw [h1]
      exact convex_halfSpace_gt (f := fun v : ℂ => (v * conj (a (Complex.arg y.1) : ℂ)).re)
        ⟨fun v v' => by rw [add_mul, Complex.add_re], fun r v => by simp [mul_assoc]⟩ 0
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤)
    ((𝓡 1).prod 𝓘(ℝ, ℝ)) hZ fun ⟨z₀, s₀⟩ => by
    obtain ⟨r, hr, σ, hσ, hs⟩ : ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ ∃ σ,
        (∀ᶠ q in 𝓝 (Complex.arg z₀, r s₀), P σ q) ∧ ∀ᶠ s in 𝓝 s₀, s ∈ Icc 1 ρ → r s = s := by
      by_cases h1 : s₀ ∈ Icc 1 ρ
      · obtain ⟨σ, hσ⟩ := hρ s₀ h1 z₀
        exact ⟨id, contDiff_id, σ, hσ, .of_forall fun _ _ => rfl⟩
      · obtain ⟨σ, hσ⟩ := hP (Complex.arg z₀)
        refine ⟨fun _ => 1, contDiff_const, σ, hσ, ?_⟩
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h1] with s hs h2 using (hs h2).elim
    let τ (z : Circle) : ℝ := Complex.arg z₀ + (Complex.log (z * z₀⁻¹ : Circle)).im
    have hτ z : Circle.exp (τ z) = z := by
      simp only [τ, Complex.log_im, Circle.exp_add, Circle.exp_arg]
      rw [mul_comm, inv_mul_cancel_right]
    have hτs : ∀ᶠ z in 𝓝 z₀, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ τ z := by
      have h2 : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => ((z * z₀⁻¹ : Circle) : ℂ) := by
        have := finrank_real_complex_fact'
        exact (contMDiff_coe_sphere (E := ℂ)).comp (contMDiff_mul_right (I := 𝓡 1) (a := z₀⁻¹))
      have h3 : ((z₀ * z₀⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane := by simp
      filter_upwards [h2.continuous.continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds h3)] with z hz
      have h4 : ContDiffAt ℝ ∞ (fun v : ℂ => Complex.arg z₀ + (Complex.log v).im)
          (z * z₀⁻¹ : Circle) := contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp _
        ((Complex.contDiffAt_log hz).restrict_scalars ℝ))
      exact ContMDiffAt.comp (g := fun v : ℂ => Complex.arg z₀ + (Complex.log v).im) z
        h4.contMDiffAt h2.contMDiffAt
    let G (y : Circle × ℝ) : ℝ × ℝ := (τ y.1, r y.2)
    have hG : ∀ᶠ y in 𝓝 (z₀, s₀), ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ G y := by
      filter_upwards [continuousAt_fst.eventually hτs] with y hy
      exact (hy.comp y contMDiffAt_fst).prodMk_space
        (hr.contMDiff.contMDiffAt.comp y contMDiffAt_snd)
    have hG0 : G (z₀, s₀) = (Complex.arg z₀, r s₀) := by simp [G, τ]
    have h1 : ∀ᶠ y in 𝓝 (z₀, s₀), P σ (G y) :=
      hG.self_of_nhds.continuousAt.eventually (hG0.symm ▸ hσ)
    have h2 := hG.and (h1.and (continuousAt_snd.eventually hs))
    refine ⟨_, h2, fun y => σ (G y), fun y hy => ?_, fun y hy => ⟨?_, fun h3 => ⟨_, rfl, ?_⟩⟩⟩
    · exact (hy.2.1.1.contMDiffAt.comp y hy.1).contMDiffWithinAt
    · have h3 := hy.2.1.2.1
      rwa [haT (t' := Complex.arg y.1) (by rw [hτ, Circle.exp_arg])] at h3
    · have h4 : (G y).2 = y.2 := hy.2.2 h3
      have h5 := (hy.2.1.2.2 (h3.1.trans_eq h4.symm) _).2 rfl
      have h6 : Circle.exp (G y).1 = Circle.exp (Complex.arg y.1) := by
        rw [Circle.exp_arg]
        exact hτ y.1
      rwa [h4, hT h6] at h5
  have hg0 y : g y ≠ 0 := fun h1 => by
    have h2 := (hg y).1
    rw [h1, zero_mul, Complex.zero_re] at h2
    exact h2.false
  have hgd : ContDiff ℝ ∞ fun q : ℝ × ℝ => g (Circle.exp q.1, q.2) := by
    rw [← contMDiff_iff_contDiff]
    exact g.contMDiff.comp ((contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
      contDiff_snd.contMDiff)
  refine ⟨fun q => ‖g (Circle.exp q.1, q.2)‖⁻¹ • g (Circle.exp q.1, q.2),
    ((hgd.norm ℝ fun q => hg0 _).inv fun q => norm_ne_zero_iff.2 (hg0 _)).smul hgd, fun q => ?_,
    fun t s => by simp only [Circle.exp_add_two_pi], ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hg0 _))]
  · filter_upwards [Icc_mem_nhdsGE hρ1] with s hs t u
    obtain ⟨v, hv, hvS⟩ := (hg (Circle.exp t, s)).2 hs
    obtain ⟨σ, hσ⟩ := hρ s hs (Circle.exp t)
    have h1 := hσ.self_of_nhds.2.2 hs.1
    have h2 : Circle.exp t = Circle.exp (Complex.arg (Circle.exp t)) := (Circle.exp_arg _).symm
    simp only [hv, Circle.norm_coe, inv_one, one_smul, Circle.coe_inj, hT h2]
    rw [h1, ← (h1 v).1 hvS]

end Knot.Tube
