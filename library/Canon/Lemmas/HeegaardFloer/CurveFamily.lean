/-
Tangent lines and velocities of families of embedded closed curves on a Riemann surface.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Tactic

/-!
# Families of embedded closed curves

A family of smooth, embedded, pairwise disjoint closed curves on a Riemann surface, as the
attaching circles of a Heegaard diagram.  The tangent vectors of such a curve at a point, in the
sense of velocities of paths in its image, are the real multiples of its velocity there, also
when the paths may run in the union of the family.

## Main results

* `HeegaardFloer.CurveFamily.isTangentVector_range_iff`: the tangent vectors of a curve.
* `HeegaardFloer.CurveFamily.isTangentVector_iUnion_iff`: the tangent vectors of the union of a
  family at a point of one of its curves.
* `HeegaardFloer.CurveFamily.continuousAt_coordVelocity`: the velocity, read in a fixed chart,
  is continuous.
-/

noncomputable section

namespace HeegaardFloer

namespace CurveFamily

open Set Filter Function
open scoped Manifold Topology ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- A family of embedded, pairwise disjoint, continuously differentiable closed curves with
non-vanishing velocity. -/
structure IsCurveFamily (c : Fin d → Circle → S) : Prop where
  /-- The curves are simple. -/
  injective : ∀ k, Injective (c k)
  /-- Distinct curves are disjoint. -/
  disjoint : Pairwise (Function.onFun Disjoint (range ∘ c))
  /-- The curves are continuously differentiable. -/
  contMDiff : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c k (Circle.exp θ)
  /-- The velocity does not vanish. -/
  velocity_ne_zero : ∀ k s, velocity (c k) s ≠ 0

/-- At a common point of a curve of `a` and a curve of `b` the velocities are independent over
the reals. -/
def Crosses (a b : Fin d → Circle → S) : Prop :=
  ∀ i j s t, a i s = b j t → (conj (velocity (a i) s) * velocity (b j) t).im ≠ 0

/-- The exponential is a quotient map of the line onto the circle. -/
theorem isQuotientMap_exp : Topology.IsQuotientMap Circle.exp :=
  (IsOpenQuotientMap.mk Circle.exp_surjective Circle.exp.continuous
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap).isQuotientMap

/-- A curve of a family is continuous. -/
theorem IsCurveFamily.continuous {c : Fin d → Circle → S} (hc : IsCurveFamily c) (k : Fin d) :
    Continuous (c k) :=
  isQuotientMap_exp.continuous_iff.2 (hc.contMDiff k).continuous

variable [RiemannSurface S]

/-- The velocity of a closed curve at `s`, read in the chart at `x`. -/
def coordVelocity (c : Circle → S) (x : S) (s : Circle) : ℂ :=
  tangentCoordChange 𝓘(ℂ) (c s) x (c s) (velocity c s)

section Curve

variable {c : Circle → S} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))

include hc in
/-- Near a parameter whose point lies in the chart at `x`, the curve read in that chart is
continuously differentiable. -/
theorem contDiffAt_chart {x : S} {θ : ℝ} (hx : c (Circle.exp θ) ∈ (chartAt ℂ x).source) :
    ContDiffAt ℝ 1 (fun θ : ℝ => chartAt ℂ x (c (Circle.exp θ))) θ := by
  have h := (contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 1)
    (IsManifold.chart_mem_maximalAtlas x) hx).comp θ (hc θ)
  exact contMDiffAt_iff_contDiffAt.1 h

include hc in
/-- The velocity is the derivative of the curve in the chart at its point. -/
theorem hasDerivAt_velocity (θ : ℝ) :
    HasDerivAt (fun φ : ℝ => chartAt ℂ (c (Circle.exp θ)) (c (Circle.exp φ)))
      (velocity c (Circle.exp θ)) θ := by
  have h := ((contDiffAt_chart hc (mem_chart_source ℂ (c (Circle.exp θ)))).differentiableAt
    one_ne_zero).hasDerivAt
  refine h.congr_deriv ?_
  have : (fun φ : ℝ => chartAt ℂ (c (Circle.exp θ)) (c (Circle.exp θ * Circle.exp φ))) =
      fun φ : ℝ => chartAt ℂ (c (Circle.exp θ)) (c (Circle.exp (θ + φ))) := by
    funext φ
    rw [Circle.exp_add]
  unfold velocity
  rw [this, deriv_comp_const_add
    (fun φ : ℝ => chartAt ℂ (c (Circle.exp θ)) (c (Circle.exp φ))), add_zero]

include hc in
/-- The derivative of the curve read in the chart at `x` is its velocity in that chart. -/
theorem hasDerivAt_coordVelocity {x : S} {θ : ℝ}
    (hx : c (Circle.exp θ) ∈ (chartAt ℂ x).source) :
    HasDerivAt (fun φ : ℝ => chartAt ℂ x (c (Circle.exp φ)))
      (coordVelocity c x (Circle.exp θ)) θ := by
  set p := c (Circle.exp θ) with hp
  have hT := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ)) (x := p) (y := x) (z := p)
    ⟨mem_extChartAt_source p, by rw [extChartAt_source]; exact hx⟩
  simp only [mfld_simps, hasFDerivWithinAt_univ] at hT
  have h := (hT.restrictScalars ℝ).comp_hasDerivAt θ (hasDerivAt_velocity hc θ)
  refine h.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun φ : ℝ => c (Circle.exp φ)) θ := hc.continuous.continuousAt
  filter_upwards [hcont.preimage_mem_nhds
    ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with φ hφ
  simp only [Function.comp_apply]
  rw [(chartAt ℂ p).left_inv hφ]

include hc in
/-- The velocity read in a fixed chart is continuous. -/
theorem continuousAt_coordVelocity {x : S} {s : Circle} (hx : c s ∈ (chartAt ℂ x).source) :
    ContinuousAt (coordVelocity c x) s := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  have ho : IsOpenMap Circle.exp := Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
  have hev : ∀ᶠ φ in 𝓝 θ, c (Circle.exp φ) ∈ (chartAt ℂ x).source :=
    hc.continuous.continuousAt.preimage_mem_nhds ((chartAt ℂ x).open_source.mem_nhds hx)
  have hd : ContinuousAt (deriv fun φ : ℝ => chartAt ℂ x (c (Circle.exp φ))) θ := by
    have hopen : IsOpen {φ : ℝ | c (Circle.exp φ) ∈ (chartAt ℂ x).source} :=
      (chartAt ℂ x).open_source.preimage hc.continuous
    exact (ContDiffOn.continuousOn_deriv_of_isOpen
      (fun φ hφ => (contDiffAt_chart hc hφ).contDiffWithinAt) hopen le_rfl).continuousAt
      (hopen.mem_nhds hx)
  have h : ContinuousAt (fun φ : ℝ => coordVelocity c x (Circle.exp φ)) θ := by
    refine hd.congr ?_
    filter_upwards [hev] with φ hφ
    exact (hasDerivAt_coordVelocity hc hφ).deriv
  rw [ContinuousAt, ← (ho.map_nhds_eq (Circle.exp.continuous.continuousAt (x := θ))),
    tendsto_map'_iff]
  exact h

include hc in
/-- A real multiple of the velocity is a tangent vector of the curve. -/
theorem isTangentVector_range_real_mul (s : Circle) (r : ℝ) :
    IsTangentVector (range c) (c s) ((r : ℂ) * velocity c s) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  refine ⟨fun t => c (Circle.exp (θ + r * t)), by simp, fun t => ⟨_, rfl⟩,
    (hc.continuous.comp (f := fun t : ℝ => θ + r * t) (by fun_prop)).continuousAt, ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => θ + r * t) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul r).const_add θ
  have h2 := (hasDerivAt_velocity hc θ).scomp_of_eq (0 : ℝ) h1 (by simp)
  rw [Complex.real_smul] at h2
  exact h2

include hc in
/-- The tangent vectors of a simple closed curve at a point are the real multiples of its
velocity. -/
theorem isTangentVector_range_iff (hinj : Injective c)
    (hv : ∀ s, velocity c s ≠ 0) {s : Circle} {τ : ℂ} :
    IsTangentVector (range c) (c s) τ ↔ ∃ r : ℝ, τ = (r : ℂ) * velocity c s := by
  refine ⟨?_, fun ⟨r, hr⟩ => hr ▸ isTangentVector_range_real_mul hc s r⟩
  rintro ⟨γ, h0, hγ, hcont, hd⟩
  choose σ hσ using hγ
  have hcc : Continuous c := isQuotientMap_exp.continuous_iff.2 hc.continuous
  have hemb := hcc.isClosedEmbedding hinj
  have hσ0 : σ 0 = s := hinj ((hσ 0).trans h0)
  have hσc : ContinuousAt σ 0 := by
    rw [hemb.isInducing.continuousAt_iff]
    exact hcont.congr (Filter.Eventually.of_forall fun t => (hσ t).symm)
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective s
  set θ : ℝ → ℝ := fun t => θ₀ + Complex.arg ((σ t / Circle.exp θ₀ : Circle) : ℂ) with hθ
  have hexp : ∀ t, Circle.exp (θ t) = σ t := fun t => by
    rw [hθ, Circle.exp_add, Circle.exp_arg, mul_div_cancel]
  have hq : ContinuousAt (fun t => (σ t / Circle.exp θ₀ : Circle)) 0 :=
    ((continuous_id.div' continuous_const).continuousAt).comp hσc
  have harg : ContinuousAt (fun z : Circle => Complex.arg (z : ℂ)) 1 :=
    ContinuousAt.comp (g := Complex.arg) (f := fun z : Circle => (z : ℂ))
      (Complex.continuousAt_arg (by simp [Complex.one_mem_slitPlane]))
      continuous_subtype_val.continuousAt
  have hθ0 : θ 0 = θ₀ := by simp [hθ, hσ0]
  have hθt : Tendsto θ (𝓝 0) (𝓝 θ₀) := by
    have h1 : ContinuousAt θ 0 := by
      refine continuousAt_const.add ?_
      exact ContinuousAt.comp_of_eq (g := fun z : Circle => Complex.arg (z : ℂ))
        (f := fun t => σ t / Circle.exp θ₀) harg hq (by simp [hσ0])
    simpa [ContinuousAt, hθ0] using h1
  set F : ℝ → ℂ := fun φ => chartAt ℂ (c (Circle.exp θ₀)) (c (Circle.exp φ)) with hF
  set v := velocity c (Circle.exp θ₀) with hvdef
  have hγF : (fun t => chartAt ℂ (c (Circle.exp θ₀)) (γ t)) = fun t => F (θ t) :=
    funext fun t => by simp [hF, hexp, hσ]
  rw [hγF] at hd
  have ho : (fun t => F (θ t) - F θ₀ - (θ t - θ₀) • v) =o[𝓝 0] fun t => θ t - θ₀ :=
    ((hasDerivAt_velocity hc θ₀).isLittleO).comp_tendsto hθt
  -- the parameter grows at most linearly in the time
  have hO : (fun t => θ t - θ₀) =O[𝓝 0] fun t => t := by
    have h1 : (fun t => θ t - θ₀) =O[𝓝 0] fun t => (θ t - θ₀) • v :=
      (Asymptotics.isBigO_of_le' (c := ‖v‖⁻¹) _ fun t => by
        rw [norm_smul, mul_comm, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hv _)), mul_one])
    have h2 : (fun t => (θ t - θ₀) • v) =O[𝓝 0] fun t => F (θ t) - F θ₀ := by
      have := (ho.trans_isBigO h1).right_isBigO_add
      simpa using this
    have h3 : (fun t => F (θ t) - F θ₀) =O[𝓝 0] fun t => t := by
      have := hd.isBigO_sub
      simpa [hθ0] using this
    exact (h1.trans h2).trans h3
  refine ⟨(τ / v).re, ?_⟩
  have him : (τ / v).im = 0 := by
    have h1 : (fun t => F (θ t) - F θ₀ - t • τ) =o[𝓝 0] fun t => t := by
      simpa [hθ0] using hd.isLittleO
    have h2 : (fun t => (θ t - θ₀) • v - t • τ) =o[𝓝 0] fun t => t := by
      have := h1.sub (ho.trans_isBigO hO)
      simpa using this
    have h3 : (fun t : ℝ => t * (τ / v).im) =o[𝓝 0] fun t => t := by
      refine (Asymptotics.IsBigO.of_bound ‖v‖⁻¹ (Eventually.of_forall fun t => ?_)).trans_isLittleO
        h2
      have h4 : (((θ t - θ₀) • v - t • τ) / v).im = -(t * (τ / v).im) := by
        rw [sub_div, Complex.real_smul, Complex.real_smul, mul_div_assoc, mul_div_assoc,
          div_self (hv _), mul_one, Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul,
          zero_sub]
      calc ‖t * (τ / v).im‖ = |(((θ t - θ₀) • v - t • τ) / v).im| := by
            rw [h4, abs_neg, Real.norm_eq_abs]
        _ ≤ ‖((θ t - θ₀) • v - t • τ) / v‖ := Complex.abs_im_le_norm _
        _ = ‖v‖⁻¹ * ‖(θ t - θ₀) • v - t • τ‖ := by rw [norm_div, div_eq_inv_mul]
    by_contra hne
    have h5 : (fun t : ℝ => t) =o[𝓝 0] fun t => t :=
      ((Asymptotics.isBigO_self_const_mul' (c := (τ / v).im) (IsUnit.mk0 _ hne)
        (fun t : ℝ => t) (𝓝 0)).congr_right fun t => mul_comm _ _).trans_isLittleO h3
    have h6 := (Asymptotics.isLittleO_iff.1 h5) (half_pos one_pos)
    rw [Metric.eventually_nhds_iff] at h6
    obtain ⟨ε, hε, h6⟩ := h6
    have h7 := h6 (y := ε / 2)
      (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith)
    rw [Real.norm_eq_abs, abs_of_pos (half_pos hε)] at h7
    linarith
  have hre : ((τ / v).re : ℂ) = τ / v := by
    apply Complex.ext <;> simp [him]
  rw [hre, div_mul_cancel₀ _ (hv _)]

end Curve

variable {c : Fin d → Circle → S}

/-- At a point of one curve of a family the tangent vectors of the union of the family are
those of the curve. -/
theorem isTangentVector_iUnion_iff (hc : IsCurveFamily c) {k : Fin d} {s : Circle} {τ : ℂ} :
    IsTangentVector (⋃ j, range (c j)) (c k s) τ ↔
      ∃ r : ℝ, τ = (r : ℂ) * velocity (c k) s := by
  rw [← isTangentVector_range_iff (hc.contMDiff k) (hc.injective k) (hc.velocity_ne_zero k)]
  constructor
  · rintro ⟨γ, h0, hγ, hcont, hd⟩
    have hout : ∀ᶠ t in 𝓝 0, γ t ∈ range (c k) := by
      have ho : IsOpen (⋃ (j : Fin d) (_ : j ≠ k), range (c j))ᶜ :=
        (isClosed_biUnion_finset (s := Finset.univ.filter (· ≠ k)) fun j _ =>
          (isCompact_range (hc.continuous j)).isClosed).isOpen_compl |> fun h => by simpa using h
      have hm : γ 0 ∈ (⋃ (j : Fin d) (_ : j ≠ k), range (c j))ᶜ := by
        rw [h0]
        simp only [mem_compl_iff, mem_iUnion, not_exists]
        exact fun j hj hm => Set.disjoint_left.1 (hc.disjoint hj) hm ⟨s, rfl⟩
      filter_upwards [hcont.preimage_mem_nhds (ho.mem_nhds hm)] with t ht
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hγ t)
      by_cases h : j = k
      · exact h ▸ hj
      · exact absurd (mem_iUnion₂.2 ⟨j, h, hj⟩) ht
    classical
    refine ⟨fun t => if γ t ∈ range (c k) then γ t else c k s, by simp [h0],
      fun t => ?_, hcont.congr ?_, hd.congr_of_eventuallyEq ?_⟩
    · dsimp only
      split_ifs with h
      · exact h
      · exact ⟨s, rfl⟩
    all_goals
      filter_upwards [hout] with t ht
      simp [ht]
  · rintro ⟨γ, h0, hγ, h⟩
    exact ⟨γ, h0, fun t => mem_iUnion.2 ⟨k, hγ t⟩, h⟩

end CurveFamily

end HeegaardFloer
