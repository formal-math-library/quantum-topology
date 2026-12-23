/-
Decay of the velocity of twisted solutions near regular critical points.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeJets
import Canon.Lemmas.TopologicalTheories.InstantonFloer.SliceDecay
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TwistedGap

/-!
# Decay of the velocity of twisted solutions

Let the Hessian be bounded below on the twisted forms at a connection.  Then it is so at the
connections near it, up to gauge transformations.  Hence the velocity of a slow path of twisted
connections which solves the gradient equation, and which is near such connections at each time,
decays exponentially from both ends of the interval.

## Main results

* `FurtherProofs.PropertyP.exists_velocity_le_acceleration`: the velocity is bounded by its
  derivative.
* `FurtherProofs.PropertyP.exists_decay_of_acceleration`: the decay.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory Module FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily l2Inner hessian vectorField)

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] {e : OrientedFrame o} (P : PerturbationFamily e)

/-- **Decay.**  Let the square mean of the velocity of a slow solution be bounded by that of its
derivative.  Then the square mean of the velocity is at most the sum of two exponentials falling
from the ends. -/
theorem exists_decay_of_acceleration : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (π : P.Element) (A : ℝ → Form M), IsSmoothPath A →
      (∀ t, InstantonFloer.Closed.IsConnection (A t)) →
      ∀ (a b C ε r : ℝ), (∀ s ∈ Ioo a b, formVelocity A s = vectorField P π (A s)) → 0 < C →
        0 < ε → (∀ s ∈ Ioo a b, ∀ i x, ‖formVelocity A s i x‖ ≤ ε) →
        (∀ s ∈ Ioo a b, l2Inner e (formVelocity A s) (formVelocity A s) ≤
          C * l2Inner e (formVelocity (formVelocity A) s) (formVelocity (formVelocity A) s)) →
        r ^ 2 + K * (1 + P.norm π) * ε ≤ 4 / C → ∀ t ∈ Icc a b,
          l2Inner e (formVelocity A t) (formVelocity A t) ≤
            l2Inner e (formVelocity A a) (formVelocity A a) * Real.exp (-r * (t - a)) +
            l2Inner e (formVelocity A b) (formVelocity A b) * Real.exp (-r * (b - t)) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_slice_second_deriv_le P
  refine ⟨2 * K, by positivity,
    fun π A hA hA' a b C ε r hflow hC hε hsup hgap hr t ht => ?_⟩
  set v := formVelocity A
  set w := formVelocity v with hwdef
  have hv := isSmoothPath_formVelocity hA
  have hw := isSmoothPath_formVelocity hv
  refine le_add_exp_of_sq_mul_le_deriv2 (f := fun s => l2Inner e (v s) (v s)) (μ := r)
    (f' := fun s => l2Inner e (w s) (v s) + l2Inner e (v s) (w s))
    (f'' := fun s => (l2Inner e (formVelocity w s) (v s) + l2Inner e (w s) (w s)) +
      (l2Inner e (w s) (w s) + l2Inner e (v s) (formVelocity w s)))
    (fun s _ => hasDerivAt_l2Inner e hv hv s)
    (fun s _ => (hasDerivAt_l2Inner e hw hv s).add (hasDerivAt_l2Inner e hv hw s))
    (fun s hs => ?_) (l2Inner_self_nonneg _) (l2Inner_self_nonneg _) ht
  have hnhds := Ioo_mem_nhds hs.1 hs.2
  have h1 := hK π A hA hA' s ε (mem_of_superset hnhds hflow) hε (mem_of_superset hnhds hsup)
  have h2 := hgap s hs
  have hcomm : l2Inner e (formVelocity w s) (v s) = l2Inner e (v s) (formVelocity w s) :=
    integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ => real_inner_comm _ _)
  have h0 := l2Inner_self_nonneg (e := e) (v s)
  have h3 : 4 / C * l2Inner e (v s) (v s) ≤ 4 * l2Inner e (w s) (w s) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    linarith
  rw [hcomm]
  nlinarith [(abs_le.1 h1).1, mul_le_mul_of_nonneg_right hr h0]

variable {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Twisted gauge transformations are gauge transformations. -/
theorem mem_closed_gaugeGroup {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup (𝓡 3) q) :
    u ∈ InstantonFloer.Closed.gaugeGroup M := ⟨hu.1, hu.2.1⟩

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The velocity of a path of twisted connections is twisted. -/
theorem IsConnectionPath.formVelocity {A : ℝ → Form M} (hA : IsConnectionPath (𝓡 3) q A) :
    IsConnectionPath (𝓡 3) q (formVelocity A) := by
  have h1 : IsSmoothPath A := hA.contMDiff
  have h2 := isConnection_formVelocity h1 fun t => (hA.isConnection t).closed
  refine ⟨fun t i => ⟨(h2 t i).1, (h2 t i).2, fun g x => ?_⟩, isSmoothPath_formVelocity h1⟩
  have h3 : HasDerivAt (fun s => q g * A s i x * (q g)⁻¹)
      (q g * FarTopology.InstantonClosed.formVelocity A t i x * (q g)⁻¹) t :=
    ((hasDerivAt_formVelocity h1 t i x).const_mul (q g)).mul_const (q g)⁻¹
  exact ((hasDerivAt_formVelocity h1 t i (g • x)).congr_of_eventuallyEq
    (.of_forall fun s => ((hA.isConnection s i).2.2 g x).symm)).unique h3

omit [CompactSpace M] [T2Space M] in
/-- The square mean of a form does not change under a gauge transformation. -/
theorem l2Inner_conj {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup (𝓡 3) q) {b c : Form M}
    (h : ∀ i x, c i x = star (u x) * b i x * u x) : l2Inner e c c = l2Inner e b b := by
  simp only [l2Inner, real_inner_self_eq_norm_sq, h, norm_star_mul_mul (mem_closed_gaugeGroup hu)]

variable {P} {π : P.Element}

/-- **The velocity is bounded by its derivative** for twisted solutions near a connection at which
the kernel of the Hessian contains no twisted form. -/
theorem exists_velocity_le_acceleration [Finite G] (ht : IsTwist e.toFun q) {γ : Form M}
    (hγ : InstantonFloer.Closed.IsConnection γ)
    (hreg : ∀ b, IsConnection (𝓡 3) q b → hessian P π γ (0, b) = 0 → b = 0) :
    ∃ R > 0, ∃ C > 0, ∀ A, IsConnectionPath (𝓡 3) q A → ∀ t,
      (∀ᶠ s in 𝓝 t, formVelocity A s = vectorField P π (A s)) →
        (∃ u ∈ gaugeGroup (𝓡 3) q,
          ∀ i x, ‖gaugeTransform e.toFun u (A t) i x - γ i x‖ ≤ R) →
        l2Inner e (formVelocity A t) (formVelocity A t) ≤
          C * l2Inner e (formVelocity (formVelocity A) t) (formVelocity (formVelocity A) t) := by
  obtain ⟨C₀, hC₀, hgap⟩ := exists_gap_of_isTwisted P ht hγ hreg
  obtain ⟨K, hK0, hK⟩ := exists_sqMean_hessian_sub_le P
  set L := K * (1 + P.norm π ^ 2)
  have hL : 0 ≤ L := by positivity
  refine ⟨min 1 (4 * C₀ * L + 1)⁻¹, by positivity, 4 * C₀, by positivity,
    fun A hA t hflow ⟨u, hu, hnear⟩ => ?_⟩
  set R := min (1 : ℝ) (4 * C₀ * L + 1)⁻¹
  have hR : 0 < R := by positivity
  have hu' := mem_closed_gaugeGroup hu
  have hA' : IsSmoothPath A := hA.contMDiff
  have hAc := fun s => (hA.isConnection s).closed
  -- the path in the gauge in which it is near
  set A₁ : ℝ → Form M := fun s => gaugeTransform e.toFun u (A s)
  have hA₁ : IsConnectionPath (𝓡 3) q A₁ :=
    ⟨fun s => (hA.isConnection s).gaugeTransform ht e.isFrame hu,
      (isSmoothPath_gaugeTransform (e := e) hA' hu').1⟩
  have hflow₁ : ∀ᶠ s in 𝓝 t, formVelocity A₁ s = vectorField P π (A₁ s) := by
    filter_upwards [hflow] with s hs
    exact (formVelocity_gaugeTransform (P := P) (π := π) hA' hAc hu' hs).1
  have h1 : l2Inner e (formVelocity A₁ t) (formVelocity A₁ t) =
      l2Inner e (formVelocity A t) (formVelocity A t) :=
    l2Inner_conj hu fun i x => congrFun (congrFun (congrFun
      (formVelocity_iterate_gaugeTransform (e := e) hA' hu' 0) t) i) x
  have h2 : l2Inner e (formVelocity (formVelocity A₁) t) (formVelocity (formVelocity A₁) t) =
      l2Inner e (formVelocity (formVelocity A) t) (formVelocity (formVelocity A) t) :=
    l2Inner_conj hu fun i x => congrFun (congrFun (congrFun
      (formVelocity_iterate_gaugeTransform (e := e) hA' hu' 1) t) i) x
  rw [← h1, ← h2]
  set b := formVelocity A₁ t
  have hb : IsConnection (𝓡 3) q b := hA₁.formVelocity.isConnection t
  have hAt := (hA₁.isConnection t).closed
  set x := hessianEnd P π hAt (formField e b hb.closed)
  set y := hessianEnd P π hγ (formField e b hb.closed)
  have hx : ‖x‖ ^ 2 = l2Inner e (formVelocity (formVelocity A₁) t)
      (formVelocity (formVelocity A₁) t) := by
    have h3 := (hA₁.formVelocity.formVelocity.isConnection t).closed
    rw [← norm_sq_formField h3]
    congr 2
    refine toPair_injective ?_
    rw [toPair_hessianEnd, toPair_formField, toPair_formField]
    exact hessian_velocity hA₁.contMDiff (fun s => (hA₁.isConnection s).closed) hflow₁
  have hxy : ‖x - y‖ ^ 2 ≤ L * R ^ 2 * l2Inner e b b := by
    have h3 := hK π γ (A₁ t + (-1 : ℝ) • γ) (0, b) R hγ (hAt.add (hγ.smul _))
      (isSmoothPair_zero_form hb.closed) hR fun i z => by
        simpa [← sub_eq_add_neg] using hnear i z
    rw [show γ + (A₁ t + (-1 : ℝ) • γ) = A₁ t by module] at h3
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_pairInner, map_sub, toPair_hessianEnd,
      toPair_hessianEnd, toPair_formField, ← norm_sq_formField hb.closed,
      ← real_inner_self_eq_norm_sq, inner_eq_integral_pairInner, toPair_formField]
    exact h3
  have h3 := hgap b hb
  have h4 : ‖y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖x - y‖ ^ 2 := by
    have h5 := norm_sub_le x (x - y)
    rw [sub_sub_cancel] at h5
    nlinarith [pow_le_pow_left₀ (norm_nonneg y) h5 2, sq_nonneg (‖x‖ - ‖x - y‖)]
  have h0 := l2Inner_self_nonneg (e := e) b
  have hR1 : 4 * C₀ * L * R ^ 2 ≤ 1 := by
    have h5 : R * (4 * C₀ * L + 1) ≤ 1 := by
      have h6 := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (4 * C₀ * L + 1)⁻¹)
        (by positivity : (0 : ℝ) ≤ 4 * C₀ * L + 1)
      rwa [inv_mul_cancel₀ (by positivity)] at h6
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (4 * C₀ * L + 1)⁻¹ : R ≤ 1)
      (by positivity : (0 : ℝ) ≤ 4 * C₀ * L * R)]
  rw [hx] at h4
  nlinarith [mul_le_mul_of_nonneg_left h4 hC₀.le, mul_le_mul_of_nonneg_left hxy hC₀.le,
    mul_le_mul_of_nonneg_right hR1 h0]

end FurtherProofs.PropertyP
