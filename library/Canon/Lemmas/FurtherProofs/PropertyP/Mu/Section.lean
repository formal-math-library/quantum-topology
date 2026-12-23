/-
Transport along paths from a base point to the points of a framed manifold, and weighted sums of
such transports.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.TransportDependence

/-!
# Transport from a base point

A path system is a smooth family of paths from a base point `x₀` to the translates `g x` of the
points of an open set by one element `g` of the group of a twist.  The transport of a connection
along the path to `g x`, carried back by `g`, is a map from the fibre at `x₀` to that at `x`.  Sums
of such transports with real weights are functions to the quaternions on which gauge transformations
`u` act by `s ↦ u⁻¹ s u(x₀)`, and they are as smooth as the connection in parameters and points.

## Main definitions

* `FurtherProofs.PropertyP.PathSystem e G x₀`: paths from a base point.
* `FurtherProofs.PropertyP.PathSystem.holonomy`,
  `FurtherProofs.PropertyP.PathSystem.holonomyDeriv`: the transports and their first variation.
* `FurtherProofs.PropertyP.transportSum`, `FurtherProofs.PropertyP.transportSumDeriv`: the
  weighted sums and their first variation.

## Main results

* `FurtherProofs.PropertyP.IsTransportWeight.transportSum_gaugeTransform`: equivariance.
* `FurtherProofs.PropertyP.IsTransportWeight.contMDiffAt_transportSum`: smoothness.
* `FurtherProofs.PropertyP.IsTransportWeight.exists_hasFDerivAt_transportSum`: the derivative in
  the connection.
* `FurtherProofs.PropertyP.IsTransportWeight.exists_norm_transportSum_sub_le`: a Lipschitz
  constant.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] (e : ι → (x : M) → TangentSpace I x)
  (G : Type*) [Group G] [MulAction G M] (x₀ : M)

/-- The path `p` has at the time `s` the velocity with the components `v` in the frame. -/
def HasVelocityAt (p : ℝ → M) (v : ι → ℝ) (s : ℝ) : Prop :=
  HasMFDerivAt 𝓘(ℝ, ℝ) I p s (ContinuousLinearMap.toSpanSingleton ℝ (∑ i, v i • e i (p s)))

/-- A smooth family of paths from a base point to the translates of the points of an open set by one
element of the group. -/
structure PathSystem where
  /-- The points to whose translates the paths run. -/
  source : Set M
  /-- The element of the group. -/
  element : G
  /-- The paths. -/
  point : ℝ × M → M
  /-- The components of the velocity in the frame. -/
  velocity : ι → ℝ × M → ℝ
  isOpen_source : IsOpen source
  contMDiffOn_point : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ point (univ ×ˢ source)
  contMDiffOn_velocity (i : ι) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (velocity i) (univ ×ˢ source)
  hasVelocityAt {x : M} (hx : x ∈ source) (s : ℝ) :
    HasVelocityAt e (fun r => point (r, x)) (fun i => velocity i (s, x)) s
  point_zero {x : M} (hx : x ∈ source) : point (0, x) = x₀
  point_one {x : M} (hx : x ∈ source) : point (1, x) = element • x

variable {e}

/-- **The derivative of a function along a path.** -/
theorem HasVelocityAt.hasDerivAt_comp {p : ℝ → M} {v : ι → ℝ} {s : ℝ} (h : HasVelocityAt e p v s)
    {f : M → ℍ[ℝ]} (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f (p s)) :
    HasDerivAt (fun r => f (p r)) (∑ i, v i • frameDeriv e i f (p s)) s := by
  obtain ⟨D, hD, hD1⟩ : ∃ D : ℝ →L[ℝ] ℍ[ℝ], HasFDerivAt (fun r => f (p r)) D s ∧
      D 1 = ∑ i, v i • frameDeriv e i f (p s) := by
    refine ⟨_, (hf.hasMFDerivAt.comp s h).hasFDerivAt, ?_⟩
    refine (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) f (p s)) (one_smul ℝ _)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  exact hD1 ▸ hD.hasDerivAt

variable {G x₀} (γ : PathSystem e G x₀)

namespace PathSystem

/-- The form with components `A` in the frame, evaluated along the path to `x`. -/
def along (A : ι → M → ℍ[ℝ]) (x : M) (s : ℝ) : ℍ[ℝ] :=
  ∑ i, γ.velocity i (s, x) • A i (γ.point (s, x))

/-- The transport along the path to `x`, carried back by the element of the group. -/
def holonomy (q : G → ℍ[ℝ]) (A : ι → M → ℍ[ℝ]) (x : M) : ℍ[ℝ] :=
  (q γ.element)⁻¹ * transport (γ.along A x) 1

variable {γ} {A B : ι → M → ℍ[ℝ]} {x : M}

theorem continuous_point (hx : x ∈ γ.source) : Continuous fun s : ℝ => γ.point (s, x) :=
  γ.contMDiffOn_point.continuousOn.comp_continuous (by fun_prop) fun _ => ⟨mem_univ _, hx⟩

theorem continuous_velocity (hx : x ∈ γ.source) (i : ι) :
    Continuous fun s : ℝ => γ.velocity i (s, x) :=
  (γ.contMDiffOn_velocity i).continuousOn.comp_continuous (by fun_prop) fun _ => ⟨mem_univ _, hx⟩

theorem continuous_along (hA : ∀ i, Continuous (A i)) (hx : x ∈ γ.source) :
    Continuous (γ.along A x) :=
  continuous_finsetSum _ fun i _ =>
    (continuous_velocity hx i).smul ((hA i).comp (continuous_point hx))

theorem isImaginaryPath_along (hA : ∀ i, Continuous (A i)) (hre : ∀ i y, (A i y).re = 0)
    (hx : x ∈ γ.source) : IsImaginaryPath (γ.along A x) :=
  ⟨continuous_along hA hx, fun s => by
    rw [along, ← realPart_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ => by simp [hre]⟩

variable {q : G → ℍ[ℝ]}

/-- Transports are unit quaternions. -/
theorem norm_holonomy (hq : ‖q γ.element‖ = 1) (hA : ∀ i y, (A i y).re = 0) (x : M) :
    ‖γ.holonomy q A x‖ = 1 := by
  rw [holonomy, norm_mul, norm_inv, hq, inv_one, one_mul]
  by_cases h : Continuous (γ.along A x)
  · refine IsImaginaryPath.norm_transport ⟨h, fun s => ?_⟩ 1
    rw [along, ← realPart_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ => by simp [hA]
  · rw [transport, dif_neg h, Pi.one_apply, norm_one]

/-- **The transports are equivariant**: a function which intertwines two connections intertwines
the transports. -/
theorem mul_holonomy (hq : q γ.element ≠ 0) (hA : ∀ i, Continuous (A i))
    (hA' : ∀ i y, (A i y).re = 0) (hB : ∀ i, Continuous (B i)) (hB' : ∀ i y, (B i y).re = 0)
    {f : M → ℍ[ℝ]} (hf : MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) f) (hft : IsTwisted q f)
    (h : ∀ i y, frameDeriv e i f y + A i y * f y = f y * B i y) (hx : x ∈ γ.source) :
    f x * γ.holonomy q B x = γ.holonomy q A x * f x₀ := by
  have hD : (fun i => frameDeriv e i f) = fun i y => f y * B i y - A i y * f y :=
    funext fun i => funext fun y => eq_sub_of_add_eq (h i y)
  have hc : ∀ i, Continuous fun y => f y * B i y - A i y * f y := fun i =>
    (hf.continuous.mul (hB i)).sub ((hA i).mul hf.continuous)
  have h1 := (isImaginaryPath_along hA hA' hx).norm_mul_transport_sub_le
    (isImaginaryPath_along hB hB' hx) (f := fun s => f (γ.point (s, x)))
    (f' := γ.along (fun i => frameDeriv e i f) x)
    (fun s _ => (γ.hasVelocityAt hx s).hasDerivAt_comp (hf _))
    (hD ▸ continuous_along hc hx).continuousOn
  have h2 : ∀ s, γ.along (fun i => frameDeriv e i f) x s +
      γ.along A x s * f (γ.point (s, x)) - f (γ.point (s, x)) * γ.along B x s = 0 := fun s => by
    rw [hD]
    simp only [along, smul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm]
    abel
  simp only [h2, pathSize, norm_zero, intervalIntegral.integral_zero, norm_le_zero_iff,
    sub_eq_zero, γ.point_one hx, γ.point_zero hx, hft γ.element x] at h1
  rw [holonomy, holonomy, mul_assoc _ _ (f x₀), ← h1]
  simp only [mul_assoc, inv_mul_cancel_left₀ hq]

/-- Gauge transformations act on the transports. -/
theorem holonomy_gaugeTransform [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [BoundarylessManifold I M] (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (hA : IsConnection I q A) {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q) (hx : x ∈ γ.source) :
    γ.holonomy q (gaugeTransform e u A) x = (u x)⁻¹ * γ.holonomy q A x * u x₀ := by
  have hu0 : ∀ y, u y ≠ 0 := fun y => norm_ne_zero_iff.1 (by simp [hu.2.1 y])
  have hB := hA.gaugeTransform ht he hu
  rw [mul_assoc, ← mul_holonomy (ht.ne_zero _) (fun i => (hA i).1.continuous) (fun i => (hA i).2.1)
    (fun i => (hB i).1.continuous) (fun i => (hB i).2.1) (hu.1.mdifferentiable (by simp))
    (isTwisted_of_mem_gaugeGroup ht hu) (fun i y => ?_) hx, inv_mul_cancel_left₀ (hu0 x)]
  simp only [gaugeTransform, mul_add, mul_assoc, mul_inv_cancel_left₀ (hu0 y)]
  rw [add_comm]

section Dependence

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {A : Z → ι → M → ℍ[ℝ]} {z : Z}

/-- A family of forms along the paths is as smooth as the family. -/
theorem contDiffAt_along {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ζ : P → Z}
    {ξ : P → M} {p : P} {s : ℝ} {n : ℕ} (hζ : ContDiffAt ℝ n ζ p)
    (hξ : ContMDiffAt 𝓘(ℝ, P) I ∞ ξ p) (hp : ξ p ∈ γ.source) (h : ∀ i, ContMDiffAt
      (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℍ[ℝ]) n (fun y => A y.1 i y.2) (ζ p, γ.point (s, ξ p))) :
    ContDiffAt ℝ n (fun y : P × ℝ => γ.along (A (ζ y.1)) (ξ y.1) y.2) (p, s) := by
  have h1 : ContMDiffAt 𝓘(ℝ, P × ℝ) (𝓘(ℝ, ℝ).prod I) ∞ (fun y : P × ℝ => (y.2, ξ y.1)) (p, s) :=
    contDiff_snd.contMDiff.contMDiffAt.prodMk
      (ContMDiffAt.comp (I' := 𝓘(ℝ, P)) _ hξ contDiff_fst.contMDiff.contMDiffAt)
  have h2 : univ ×ˢ γ.source ∈ 𝓝 ((s, ξ p) : ℝ × M) :=
    (isOpen_univ.prod γ.isOpen_source).mem_nhds ⟨mem_univ _, hp⟩
  refine ContDiffAt.sum fun i _ => ?_
  have h3 := ((γ.contMDiffOn_velocity i).contMDiffAt h2).comp (p, s)
    (f := fun y : P × ℝ => (y.2, ξ y.1)) h1
  have h4 := (γ.contMDiffOn_point.contMDiffAt h2).comp (p, s)
    (f := fun y : P × ℝ => (y.2, ξ y.1)) h1
  have h5 : ContMDiffAt 𝓘(ℝ, P × ℝ) (𝓘(ℝ, Z).prod I) n
      (fun y : P × ℝ => (ζ y.1, γ.point (y.2, ξ y.1))) (p, s) :=
    (hζ.comp (p, s) contDiffAt_fst).contMDiffAt.prodMk (h4.of_le (mod_cast le_top))
  have h6 := ContMDiffAt.comp_of_eq (h i) h5 rfl
  exact (h3.contDiffAt.of_le (mod_cast le_top)).smul h6.contDiffAt

/-- **The transports are as smooth as the connection** in parameters and points. -/
theorem contMDiffAt_holonomy [IsManifold I ∞ M] [BoundarylessManifold I M] (n : ℕ)
    (hc : ∀ᶠ z in 𝓝 z, ∀ i, Continuous (A z i)) (hre : ∀ᶠ z in 𝓝 z, ∀ i y, (A z i y).re = 0)
    (hx : x ∈ γ.source) (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i,
      ContMDiffAt (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℍ[ℝ]) n (fun y => A y.1 i y.2) (z, γ.point (s, x))) :
    ContMDiffAt (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℍ[ℝ]) n (fun y => γ.holonomy q (A y.1) y.2) (z, x) := by
  set φ := extChartAt I x with hφ
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm (φ x) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt (mem_interior_iff_mem_nhds.1
      (I.isInteriorPoint_iff.1 (BoundarylessManifold.isInteriorPoint (x := x))))
  have hx' : φ.symm (φ x) = x := extChartAt_to_inv x
  have h1 : ContMDiffAt 𝓘(ℝ, Z × E) I ∞ (fun p : Z × E => φ.symm p.2) (z, φ x) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E)) _ hsymm contDiff_snd.contMDiff.contMDiffAt
  have key := contDiffAt_transport (z₀ := (z, φ x))
    (b := fun p : Z × E => γ.along (A p.1) (φ.symm p.2)) n (by
      filter_upwards [(continuous_fst.tendsto (z, φ x)).eventually hc,
        (continuous_fst.tendsto (z, φ x)).eventually hre,
        h1.continuousAt.eventually_mem (γ.isOpen_source.mem_nhds (hx'.symm ▸ hx))] with p h1 h2 h3
      exact isImaginaryPath_along h1 h2 h3)
    fun s hs => contDiffAt_along (ζ := Prod.fst) contDiffAt_fst h1 (hx'.symm ▸ hx)
      (hx'.symm ▸ h s hs)
  have h2 : ContMDiffAt (𝓘(ℝ, Z).prod I) 𝓘(ℝ, Z × E) n (fun y : Z × M => (y.1, φ y.2)) (z, x) :=
    contMDiffAt_fst.prodMk_space (contMDiffAt_extChartAt.comp (z, x) contMDiffAt_snd)
  refine (((ContinuousLinearMap.mul ℝ ℍ[ℝ] (q γ.element)⁻¹).contDiff.contDiffAt.comp _
    key).contMDiffAt.comp (z, x) h2).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually_mem (extChartAt_source_mem_nhds (I := I) x)]
    with y hy
  simp only [Function.comp_apply, holonomy, hφ, (extChartAt I x).left_inv hy]
  rfl

variable (γ) in
/-- The first variation of the transport along the path to `x`. -/
def holonomyDeriv (q : G → ℍ[ℝ]) (A a : ι → M → ℍ[ℝ]) (x : M) : ℍ[ℝ] :=
  (q γ.element)⁻¹ * transportDeriv (γ.along A x) (γ.along a x)

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
/-- The first variation depends on the form along the path. -/
theorem holonomyDeriv_congr (q : G → ℍ[ℝ]) (A : ι → M → ℍ[ℝ]) {a b : ι → M → ℍ[ℝ]}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, a i (γ.point (s, x)) = b i (γ.point (s, x))) :
    γ.holonomyDeriv q A a x = γ.holonomyDeriv q A b x := by
  refine congrArg (fun y => (q γ.element)⁻¹ * -(transport (γ.along A x) 1 * y))
    (intervalIntegral.integral_congr fun s hs => ?_)
  rw [uIcc_of_le zero_le_one] at hs
  simp only [dressed, along, h s hs]

/-- **The derivative of the transports** in the connection is the first variation. -/
theorem exists_hasFDerivAt_holonomy (hc : ∀ᶠ z in 𝓝 z, ∀ i, Continuous (A z i))
    (hre : ∀ᶠ z in 𝓝 z, ∀ i y, (A z i y).re = 0) (hx : x ∈ γ.source)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i,
      ContMDiffAt (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℍ[ℝ]) 1 (fun y => A y.1 i y.2) (z, γ.point (s, x))) :
    ∃ D : Z →L[ℝ] ℍ[ℝ], HasFDerivAt (fun z => γ.holonomy q (A z) x) D z ∧ ∀ v,
      D v = γ.holonomyDeriv q (A z) (fun i y => fderiv ℝ (fun z => A z i y) z v) x := by
  have hb : ∀ᶠ z in 𝓝 z, IsImaginaryPath (γ.along (A z) x) := by
    filter_upwards [hc, hre] with z h1 h2
    exact isImaginaryPath_along h1 h2 hx
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (fun p : Z × ℝ => γ.along (A p.1) x p.2) (z, s) :=
    fun s hs => by
      simpa using contDiffAt_along (n := 1) (ζ := id) (ξ := fun _ : Z => x) contDiffAt_id
        contMDiffAt_const hx (by simpa using h s hs)
  refine ⟨_, (ContinuousLinearMap.mul ℝ ℍ[ℝ] (q γ.element)⁻¹).hasFDerivAt.comp z
    ((contDiffAt_transport 1 hb (by simpa using hs)).differentiableAt (by simp)).hasFDerivAt,
    fun v => congrArg ((q γ.element)⁻¹ * ·) ((fderiv_transport hb hs v).trans ?_)⟩
  refine congrArg (fun y => -(transport (γ.along (A z) x) 1 * y))
    (intervalIntegral.integral_congr fun s hs => ?_)
  rw [uIcc_of_le zero_le_one] at hs
  refine congrArg (fun y => star (transport (γ.along (A z) x) s) * y * transport _ s) ?_
  have h1 : ∀ i, DifferentiableAt ℝ (fun z => A z i (γ.point (s, x))) z := fun i =>
    (ContMDiffAt.comp z (h s hs i) (contMDiffAt_id.prodMk
      contMDiffAt_const)).contDiffAt.differentiableAt (by simp)
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (h1 i).hasFDerivAt.const_smul (γ.velocity i (s, x))
  refine (congrArg (fun D : Z →L[ℝ] ℍ[ℝ] => D v) h2.fderiv).trans ?_
  simp [along]

end Dependence

/-- **The transports are Lipschitz**, uniformly for the points of a compact set. -/
theorem exists_norm_holonomy_sub_le (hq : ‖q γ.element‖ = 1) {L : Set M} (hL : IsCompact L)
    (hLs : L ⊆ γ.source) : ∃ C, 0 ≤ C ∧ ∀ A B : ι → M → ℍ[ℝ], (∀ i, Continuous (A i)) →
      (∀ i y, (A i y).re = 0) → (∀ i, Continuous (B i)) → (∀ i y, (B i y).re = 0) →
      ∀ ε, 0 ≤ ε → (∀ x ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, ∀ i,
        ‖A i (γ.point (s, x)) - B i (γ.point (s, x))‖ ≤ ε) →
      ∀ x ∈ L, ‖γ.holonomy q A x - γ.holonomy q B x‖ ≤ C * ε := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hL).exists_bound_of_continuousOn
    (f := fun z : ℝ × M => ∑ i, ‖γ.velocity i z‖) (s := Icc (0 : ℝ) 1 ×ˢ L)
    (continuousOn_finsetSum _ fun i _ => ((γ.contMDiffOn_velocity i).continuousOn.mono
      (prod_mono (subset_univ _) hLs)).norm)
  refine ⟨|C|, abs_nonneg C, fun A B hA hA' hB hB' ε hε h x hx => ?_⟩
  have ha := isImaginaryPath_along hA hA' (hLs hx)
  have hb := isImaginaryPath_along hB hB' (hLs hx)
  rw [holonomy, holonomy, ← mul_sub, norm_mul, norm_inv, hq, inv_one, one_mul]
  refine (ha.norm_transport_sub_le hb ⟨zero_le_one, le_rfl⟩).trans ?_
  refine (intervalIntegral.integral_mono_on zero_le_one
    ((ha.continuous.sub hb.continuous).norm.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) fun s hs => ?_).trans_eq
      ((intervalIntegral.integral_const (|C| * ε)).trans (by simp))
  have h1 := (le_abs_self _).trans ((hC (s, x) ⟨hs, hx⟩).trans (le_abs_self C))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 hε)
  simp only [along, Pi.sub_apply, ← Finset.sum_sub_distrib, ← smul_sub, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h x hx s hs i) (norm_nonneg _)

end PathSystem

/-! ### Weighted sums -/

variable {κ : Type*} [Fintype κ]

/-- The sum of the transports along path systems with real weights. -/
def transportSum (q : G → ℍ[ℝ]) (γ : κ → PathSystem e G x₀) (w : κ → M → ℝ) (A : ι → M → ℍ[ℝ])
    (x : M) : ℍ[ℝ] :=
  ∑ k, w k x • (γ k).holonomy q A x

/-- The first variation of the sum of the transports. -/
def transportSumDeriv (q : G → ℍ[ℝ]) (γ : κ → PathSystem e G x₀) (w : κ → M → ℝ)
    (A a : ι → M → ℍ[ℝ]) (x : M) : ℍ[ℝ] :=
  ∑ k, w k x • (γ k).holonomyDeriv q A a x

variable {q : G → ℍ[ℝ]} {γ : κ → PathSystem e G x₀} {w : κ → M → ℝ} {x : M}

/-- **Gauge transformations act on the sums of transports**, if the weights vanish off the sources
of the path systems. -/
theorem transportSum_gaugeTransform [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [BoundarylessManifold I M] (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    {A : ι → M → ℍ[ℝ]} (hA : IsConnection I q A) {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q)
    (hw : ∀ k, x ∉ (γ k).source → w k x = 0) :
    transportSum q γ w (gaugeTransform e u A) x = (u x)⁻¹ * transportSum q γ w A x * u x₀ := by
  rw [transportSum, transportSum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hx : x ∈ (γ k).source
  · rw [PathSystem.holonomy_gaugeTransform ht he hA hu hx, mul_smul_comm, smul_mul_assoc]
  · simp [hw k hx]

/-- Smooth weights with support in the sources of path systems. -/
structure IsTransportWeight (γ : κ → PathSystem e G x₀) (w : κ → M → ℝ) : Prop where
  contMDiff (k : κ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w k)
  tsupport_subset (k : κ) : tsupport (w k) ⊆ (γ k).source

namespace IsTransportWeight

omit [Fintype κ] in
theorem eq_zero (hw : IsTransportWeight γ w) {k : κ} (hx : x ∉ (γ k).source) : w k x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hw.tsupport_subset k h)

/-- **Gauge transformations act on the sums of transports.** -/
theorem transportSum_gaugeTransform [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [BoundarylessManifold I M] (hw : IsTransportWeight γ w) (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) {A : ι → M → ℍ[ℝ]} (hA : IsConnection I q A) {u : M → ℍ[ℝ]}
    (hu : u ∈ gaugeGroup I q) (x : M) :
    transportSum q γ w (gaugeTransform e u A) x = (u x)⁻¹ * transportSum q γ w A x * u x₀ :=
  PropertyP.transportSum_gaugeTransform ht he hA hu fun _ => hw.eq_zero

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {A : Z → ι → M → ℍ[ℝ]} {z : Z}

/-- **The sums of transports are as smooth as the connection** in parameters and points. -/
theorem contMDiffAt_transportSum [IsManifold I ∞ M] [BoundarylessManifold I M]
    (hw : IsTransportWeight γ w) (n : ℕ) (hc : ∀ᶠ z in 𝓝 z, ∀ i, Continuous (A z i))
    (hre : ∀ᶠ z in 𝓝 z, ∀ i y, (A z i y).re = 0) (h : ∀ k, x ∈ tsupport (w k) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ i,
        ContMDiffAt (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℍ[ℝ]) n (fun y => A y.1 i y.2) (z, (γ k).point (s, x))) :
    ContMDiffAt (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℍ[ℝ]) n (fun y => transportSum q γ w (A y.1) y.2) (z, x) := by
  unfold transportSum
  refine contMDiffAt_finsetSum fun k _ => ?_
  by_cases hx : x ∈ tsupport (w k)
  · exact ((hw.contMDiff k).of_le (mod_cast le_top)).contMDiffAt.comp (z, x) contMDiffAt_snd |>.smul
      (PathSystem.contMDiffAt_holonomy n hc hre (hw.tsupport_subset k hx) (h k hx))
  · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually
      ((isClosed_tsupport (w k)).isOpen_compl.mem_nhds hx)] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

/-- **The derivative of the sums of transports** in the connection is the first variation. -/
theorem exists_hasFDerivAt_transportSum (hw : IsTransportWeight γ w)
    (hc : ∀ᶠ z in 𝓝 z, ∀ i, Continuous (A z i)) (hre : ∀ᶠ z in 𝓝 z, ∀ i y, (A z i y).re = 0)
    (h : ∀ k, x ∈ tsupport (w k) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ i,
      ContMDiffAt (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℍ[ℝ]) 1 (fun y => A y.1 i y.2) (z, (γ k).point (s, x))) :
    ∃ D : Z →L[ℝ] ℍ[ℝ], HasFDerivAt (fun z => transportSum q γ w (A z) x) D z ∧ ∀ v,
      D v = transportSumDeriv q γ w (A z) (fun i y => fderiv ℝ (fun z => A z i y) z v) x := by
  have h1 : ∀ k, ∃ D : Z →L[ℝ] ℍ[ℝ],
      HasFDerivAt (fun z => w k x • (γ k).holonomy q (A z) x) D z ∧ ∀ v, D v = w k x •
        (γ k).holonomyDeriv q (A z) (fun i y => fderiv ℝ (fun z => A z i y) z v) x := fun k => by
    by_cases hx : x ∈ tsupport (w k)
    · obtain ⟨D, hD, hD'⟩ := PathSystem.exists_hasFDerivAt_holonomy (q := q) hc hre
        (hw.tsupport_subset k hx) (h k hx)
      exact ⟨w k x • D, hD.const_smul (w k x), fun v => congrArg (w k x • ·) (hD' v)⟩
    · refine ⟨0, ?_, fun v => ?_⟩ <;> simp only [image_eq_zero_of_notMem_tsupport hx, zero_smul]
      · exact hasFDerivAt_const _ _
      · rfl
  choose D hD hD' using h1
  refine ⟨∑ k, D k, HasFDerivAt.fun_sum fun k _ => hD k, fun v => ?_⟩
  rw [sum_apply]
  exact Finset.sum_congr rfl fun k _ => hD' k v

/-- **The sums of transports are Lipschitz**, uniformly for the points of a compact set. -/
theorem exists_norm_transportSum_sub_le (hw : IsTransportWeight γ w) (hq : ∀ g, ‖q g‖ = 1)
    {L : Set M} (hL : IsCompact L) : ∃ C, 0 ≤ C ∧ ∀ A B : ι → M → ℍ[ℝ], (∀ i, Continuous (A i)) →
      (∀ i y, (A i y).re = 0) → (∀ i, Continuous (B i)) → (∀ i y, (B i y).re = 0) →
      ∀ ε, 0 ≤ ε → (∀ k, ∀ x ∈ L ∩ tsupport (w k), ∀ s ∈ Icc (0 : ℝ) 1, ∀ i,
        ‖A i ((γ k).point (s, x)) - B i ((γ k).point (s, x))‖ ≤ ε) →
      ∀ x ∈ L, ‖transportSum q γ w A x - transportSum q γ w B x‖ ≤ C * ε := by
  choose C hC0 hC using fun k => PathSystem.exists_norm_holonomy_sub_le (γ := γ k)
    (hq (γ k).element) (hL.inter_right (isClosed_tsupport (w k)))
    (inter_subset_right.trans (hw.tsupport_subset k))
  choose W hW using fun k =>
    hL.exists_bound_of_continuousOn (hw.contMDiff k).continuous.continuousOn
  refine ⟨∑ k, |W k| * C k, Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hC0 k),
    fun A B hA hA' hB hB' ε hε h x hx => ?_⟩
  rw [transportSum, transportSum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← smul_sub, norm_smul, mul_assoc]
  by_cases hx' : x ∈ tsupport (w k)
  · exact mul_le_mul ((hW k x hx).trans (le_abs_self _))
      (hC k A B hA hA' hB hB' ε hε (h k) x ⟨hx, hx'⟩) (norm_nonneg _) (abs_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hx', norm_zero, zero_mul]
    exact mul_nonneg (abs_nonneg _) (mul_nonneg (hC0 k) hε)

end IsTransportWeight

/-- Two sums of transports joined by a segment. -/
theorem transportSum_sumElim {κ' : Type*} [Fintype κ'] (q : G → ℍ[ℝ]) (γ : κ → PathSystem e G x₀)
    (γ' : κ' → PathSystem e G x₀) (w : κ → M → ℝ) (w' : κ' → M → ℝ) (t : ℝ) (A : ι → M → ℍ[ℝ])
    (x : M) : transportSum q (Sum.elim γ γ')
      (Sum.elim (fun k x => (1 - t) * w k x) fun k x => t * w' k x) A x =
        (1 - t) • transportSum q γ w A x + t • transportSum q γ' w' A x := by
  simp only [transportSum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.smul_sum,
    smul_smul]

end FurtherProofs.PropertyP
