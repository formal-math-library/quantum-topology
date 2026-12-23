import Canon.Lemmas.FurtherNotions.RelativeVanishingCycle.Embedded
import Canon.Lemmas.FurtherNotions.RelativeVanishingCycle.TimeChange
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Lines
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Metric
import Canon.Lemmas.SymplecticKhovanov.Potential.FlatCycles
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Relative vanishing cycles and the gradient flow

Let `f` be a holomorphic function on a complex manifold that is embedded in a vector space with a
Kähler potential, and so has a Kähler metric.  Over the positive numbers the velocity of parallel
transport of the fibres of `f` towards zero is a positive multiple of minus the gradient of the real
part of `f`.  So a line of one flow is a line of the other with another time: the time of the
gradient flow grows to infinity when the line approaches a critical point, and the value of `f` is
the time of parallel transport.

So if zero is the only critical value of `f`, then the relative vanishing cycle of a compact set `K`
of critical points in the fibre over a value `t > 0` is the set of points of the fibre whose lines
of descent converge to points of `K`.  An example is the function `z₁² + ⋯ + zₙ²` on `X × ℂⁿ`.

## Main definitions

* `FurtherNotions.VanishingCycle.IsDescentLine`: lines of the flow of minus the gradient.
* `FurtherNotions.VanishingCycle.stableSet`: the points that this flow carries into a set.

## Main results

* `FurtherNotions.VanishingCycle.exists_isDescentLine` and
  `FurtherNotions.VanishingCycle.exists_isTransportLine`: the two flows have the same lines into a
  critical point.
* `KahlerPotential.isRelativeVanishingCycle_iff_stableSet` and
  `FurtherNotions.VanishingCycle.isRelativeVanishingCycle_iff_stableSet`: relative vanishing cycles are
  given by the gradient flow.
* `KahlerPotential.isRelativeVanishingCycle_quadric_iff` and
  `FurtherNotions.VanishingCycle.isRelativeVanishingCycle_quadric_iff`: the setting of Seidel and Smith.
-/

open Function Set Filter Topology Metric EmbeddedKahler Manifold
open KahlerPotential (IsKahlerPotential metric kahlerForm)
open scoped ContDiff InnerProductSpace Manifold

namespace FurtherNotions.VanishingCycle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The velocity of a curve of solutions of `G = ((1 - s) t, 0)`. -/
theorem fderiv_apply_velocity {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {G : E → ℂ × W}
    {t : ℂ} {s r : ℝ} {u : ℝ → E} {V : E} (hr : r ∈ Ico s 1) (hG : DifferentiableAt ℂ G (u r))
    (hu : ∀ᶠ x in 𝓝[Ico s 1] r, G (u x) = ((1 - x) • t, 0))
    (hV : HasDerivWithinAt u V (Ico s 1) r) : fderiv ℂ G (u r) V = (-t, 0) := by
  have h1 : HasDerivWithinAt (G ∘ u) (fderiv ℂ G (u r) V) (Ico s 1) r :=
    (hG.hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt r hV
  have h2 : HasDerivAt (fun r : ℝ => (((1 - r) • t, 0) : ℂ × W)) (-t, 0) r := by
    have h3 : HasDerivAt (fun r : ℝ => (1 - r) • t) (-t) r := by
      simpa using ((hasDerivAt_id r).const_sub 1).smul_const t
    exact h3.prodMk (hasDerivAt_const r 0)
  exact (uniqueDiffOn_Ico s 1 r hr).eq_deriv _ h1
    (h2.hasDerivWithinAt.congr_of_eventuallyEq hu (hu.self_of_nhdsWithin hr))

section Embedding

variable {V H M : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace H]
  {I : ModelWithCorners ℂ V H} [TopologicalSpace M] [ChartedSpace H M] {j : M → E} {f : M → ℂ}

/-- The curve `c` on the manifold embedded by `j` follows the flow of minus the gradient of the real
part of `f`, for the metric `g` of the vector space, at all times `τ ≥ 0`. -/
def IsDescentLine (I : ModelWithCorners ℂ V H) (j : M → E) (g : E → E → E → ℝ) (f : M → ℂ)
    (c : ℝ → M) : Prop :=
  ∀ τ ∈ Ici (0 : ℝ), ∃ v, HasDerivWithinAt (j ∘ c) v (Ici 0) τ ∧
    ∀ ξ : TangentSpace I (c τ), g (j (c τ)) v (mvfderiv I j (c τ) ξ) = -(mvfderiv I f (c τ) ξ).re

/-- The points that the flow of minus the gradient of the real part of `f` carries into `K`. -/
def stableSet (I : ModelWithCorners ℂ V H) (j : M → E) (g : E → E → E → ℝ) (f : M → ℂ)
    (K : Set M) : Set M :=
  {m | ∃ c : ℝ → M, c 0 = m ∧ IsDescentLine I j g f c ∧ ∃ k ∈ K, Tendsto c atTop (𝓝 k)}

variable [FiniteDimensional ℂ E] [I.Boundaryless] (hj : IsSmoothEmbedding I 𝓘(ℂ, E) ω j)
  (hf : ContMDiff I 𝓘(ℂ) ω f)
include hj hf

omit [FiniteDimensional ℂ E] in
/-- Near a critical point the derivative of the function is at most a constant times the
distance. -/
theorem exists_norm_mvfderiv_le {k : M} (hk : mvfderiv I f k = 0) :
    ∃ L > 0, ∀ᶠ m in 𝓝 k, ∀ ξ : TangentSpace I m,
      ‖mvfderiv I f m ξ‖ ≤ L * ‖j m - j k‖ * ‖mvfderiv I j m ξ‖ := by
  obtain ⟨N, G, h, hkN, -, hc⟩ := exists_isPresentation hj hf (univ_mem (f := 𝓝 k))
  obtain ⟨L, S, hS, hL⟩ := ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hkN)).fderiv_right
    (m := 1) (by simp)).exists_lipschitzOnWith
  refine ⟨L + 1, by positivity, ?_⟩
  filter_upwards [hj.isEmbedding.continuous.continuousAt.preimage_mem_nhds
    (inter_mem hS (h.isOpen.mem_nhds hkN))] with m hm ξ
  have h1 := hL.norm_sub_le hm.1 (mem_of_mem_nhds hS)
  have h2 := h.fderiv_mvfderiv hm.2 ((hj.contMDiff m).mdifferentiableAt (by simp))
    ((hf m).mdifferentiableAt (by simp)) ξ
  calc ‖mvfderiv I f m ξ‖ = ‖((fderiv ℂ G (j m) - fderiv ℂ G (j k)) (mvfderiv I j m ξ)).1‖ := by
        simp [hc hk, h2]
    _ ≤ ‖(fderiv ℂ G (j m) - fderiv ℂ G (j k)) (mvfderiv I j m ξ)‖ := norm_fst_le _
    _ ≤ ‖fderiv ℂ G (j m) - fderiv ℂ G (j k)‖ * ‖mvfderiv I j m ξ‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ (L + 1) * ‖j m - j k‖ * ‖mvfderiv I j m ξ‖ := by
      gcongr
      exact h1.trans (mul_le_mul_of_nonneg_right (lt_add_one _).le (norm_nonneg _))

variable {Φ : E → ℝ} (hΦ : IsKahlerPotential Φ)
include hΦ

/-- Near a critical point the derivative of the function along a vector, times the length of the
vector, is at most the square of the length times a constant and the distance. -/
theorem exists_norm_sq_mul_le {k : M} (hk : mvfderiv I f k = 0) :
    ∃ L > 0, ∀ᶠ m in 𝓝 k, ∀ ξ : TangentSpace I m, ‖mvfderiv I j m ξ‖ * ‖mvfderiv I f m ξ‖ ≤
      L * ‖j m - j k‖ * metric Φ (j m) (mvfderiv I j m ξ) (mvfderiv I j m ξ) := by
  obtain ⟨L, hL, hfL⟩ := exists_norm_mvfderiv_le hj hf hk
  obtain ⟨C, hC, hCk⟩ := hΦ.exists_norm_sq_le (j k)
  refine ⟨L * C, by positivity, ?_⟩
  filter_upwards [hfL, hj.isEmbedding.continuous.continuousAt.eventually hCk] with m h1 h2 ξ
  calc ‖mvfderiv I j m ξ‖ * ‖mvfderiv I f m ξ‖
      ≤ ‖mvfderiv I j m ξ‖ * (L * ‖j m - j k‖ * ‖mvfderiv I j m ξ‖) := by
        gcongr
        exact h1 ξ
    _ = L * ‖j m - j k‖ * ‖mvfderiv I j m ξ‖ ^ 2 := by ring
    _ ≤ L * ‖j m - j k‖ * (C * metric Φ (j m) (mvfderiv I j m ξ) (mvfderiv I j m ξ)) := by
        gcongr
        exact h2 _
    _ = L * C * ‖j m - j k‖ * metric Φ (j m) (mvfderiv I j m ξ) (mvfderiv I j m ξ) := by ring

/-- The velocity of a line of parallel transport is continuous and a multiple of the gradient. -/
theorem continuousWithinAt_velocity {t : ℝ} (ht : 0 < t) {u v : ℝ → E}
    (hu : ∀ s ∈ Ico (0 : ℝ) 1, u s ∈ j '' (f ⁻¹' {(1 - s) • (t : ℂ)}) ∧
      HasDerivWithinAt u (v s) (Ico 0 1) s ∧
        ∀ w ∈ tangent (j '' (f ⁻¹' {(1 - s) • (t : ℂ)})) (u s), kahlerForm Φ (u s) (v s) w = 0)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ContinuousWithinAt v (Ico 0 1) s ∧ v s ≠ 0 ∧ ∀ m, j m = u s →
      (∃ ξ : TangentSpace I m, mvfderiv I j m ξ = v s ∧ mvfderiv I f m ξ = -t) ∧
        ∀ ξ : TangentSpace I m, t * metric Φ (u s) (v s) (mvfderiv I j m ξ) =
          -(metric Φ (u s) (v s) (v s) * (mvfderiv I f m ξ).re) := by
  obtain ⟨m₀, -, hm₀⟩ := (hu s hs).1
  obtain ⟨N, G, h, hm, -, -⟩ := exists_isPresentation hj hf (univ_mem (f := 𝓝 m₀))
  rw [hm₀] at hm
  have hfd : FiniteDimensional ℂ (hj.isImmersion.isImmersionAt m₀).complement :=
    FiniteDimensional.of_injective
      ((hj.isImmersion.isImmersionAt m₀).equiv.toLinearMap ∘ₗ LinearMap.inr ℂ _ _)
      ((hj.isImmersion.isImmersionAt m₀).equiv.injective.comp fun x y hxy => congrArg Prod.snd hxy)
  have := FiniteDimensional.complete ℂ E
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hΦ2 := contDiff_infty.1 hΦ.contDiff 2
  obtain ⟨Ω, hΩ, hΩΦ⟩ := KahlerPotential.exists_continuous_kahlerForm hΦ2
  obtain ⟨R, hR⟩ := KahlerPotential.exists_orthogonalLift (E := E)
    (W := ℂ × (hj.isImmersion.isImmersionAt m₀).complement) (-(t : ℂ), 0)
  have hN : ∀ᶠ r in 𝓝[Ico 0 1] s, u r ∈ N :=
    (hu s hs).2.1.continuousWithinAt.preimage_mem_nhdsWithin (h.isOpen.mem_nhds hm)
  -- the velocity in the equations
  have h1 : ∀ r ∈ Ico (0 : ℝ) 1, u r ∈ N → fderiv ℂ G (u r) (v r) = (-(t : ℂ), 0) :=
      fun r hr hrN => by
    refine fderiv_apply_velocity hr (h.hasStrictFDerivAt hrN).differentiableAt ?_ (hu r hr).2.1
    filter_upwards [(hu r hr).2.1.continuousWithinAt.preimage_mem_nhdsWithin
      (h.isOpen.mem_nhds hrN), self_mem_nhdsWithin] with x hx hx'
    exact (h.mem_image_iff hx).1 (hu x hx').1
  have h2 : ∀ r ∈ Ico (0 : ℝ) 1, u r ∈ N → Surjective (fderiv ℂ G (u r)) := by
    rintro r hr hrN ⟨a, w⟩
    obtain ⟨x, rfl⟩ := h.surjective _ hrN w
    refine ⟨x - ((t : ℂ)⁻¹ * (a - (fderiv ℂ G (u r) x).1)) • v r, ?_⟩
    rw [map_sub, map_smul, h1 r hr hrN]
    ext <;> simp
    field_simp
    ring
  have h3 : ∀ r ∈ Ico (0 : ℝ) 1, u r ∈ N → ∀ w, fderiv ℂ G (u r) w = 0 → Ω (u r) (v r) w = 0 :=
    fun r hr hrN w hw => (hΩΦ _ _ _).trans <| (hu r hr).2.2 w <| (mem_tangent_iff
      ((h.hasStrictFDerivAt hrN).restrictScalars ℝ) (h2 r hr hrN) (by
        filter_upwards [h.isOpen.mem_nhds hrN] with x hx
        rw [h.mem_image_iff hx, (h.mem_image_iff hrN).1 (hu r hr).1])).2 hw
  have h4 : ∀ r ∈ Ico (0 : ℝ) 1, u r ∈ N → v r = R (fderiv ℂ G (u r), Ω (u r)) :=
    fun r hr hrN => by
      obtain ⟨-, hR1, hR2⟩ := hR _ (Ω (u r)) (h2 r hr hrN) fun v hv =>
        (hΦ.pos (u r) v hv).trans_eq (hΩΦ _ _ _).symm
      have h5 : fderiv ℂ G (u r) (v r - R (fderiv ℂ G (u r), Ω (u r))) = 0 := by
        rw [map_sub, h1 r hr hrN, hR1, sub_self]
      have h6 : fderiv ℂ G (u r) (Complex.I • (v r - R (fderiv ℂ G (u r), Ω (u r)))) = 0 := by
        rw [map_smul, h5, smul_zero]
      by_contra hne
      have h7 := hΦ.pos (u r) _ (sub_ne_zero.2 hne)
      rw [← hΩΦ, map_sub, sub_apply, h3 r hr hrN _ h6, hR2 _ h6, sub_zero] at h7
      exact lt_irrefl _ h7
  refine ⟨?_, fun h0 => ?_, fun m hmu => ?_⟩
  · have h5 : ContinuousAt (fderiv ℂ G) (u s) :=
      ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hm)).fderiv_right (m := 0)
        (by simp)).continuousAt
    have h6 : ContinuousAt (fun y => R (fderiv ℂ G y, Ω y)) (u s) :=
      ContinuousAt.comp (g := R) (x := u s) (hR _ _ (h2 s hs hm) fun v hv =>
        (hΦ.pos (u s) v hv).trans_eq (hΩΦ _ _ _).symm).1 (h5.prodMk hΩ.continuousAt)
    refine (h6.comp_continuousWithinAt
      (hu s hs).2.1.continuousWithinAt).congr_of_eventuallyEq ?_ (h4 s hs hm)
    filter_upwards [hN, self_mem_nhdsWithin] with r hr hr'
    exact h4 r hr' hr
  · have h5 := h1 s hs hm
    rw [h0, map_zero] at h5
    exact ht' (by simpa using congrArg Prod.fst h5)
  · have h5 : fderiv ℂ G (j m) (v s) = (-(t : ℂ), 0) := hmu ▸ h1 s hs hm
    rw [← hmu] at hm
    have h6 := h.fderiv_mvfderiv hm ((hj.contMDiff m).mdifferentiableAt (by simp))
      ((hf m).mdifferentiableAt (by simp))
    refine ⟨?_, fun ξ => ?_⟩
    · obtain ⟨ξ, hξ⟩ := h.exists_tangent m hm _ (congrArg Prod.snd h5)
      exact ⟨ξ, hξ, congrArg Prod.fst ((h6 ξ).symm.trans (hξ ▸ h5))⟩
    · have h7 : metric Φ (u s) (v s) (mvfderiv I j m ξ + (mvfderiv I f m ξ / t) • v s) = 0 := by
        refine (hΩΦ _ _ _).symm.trans (h3 s hs (hmu ▸ hm) _ ?_)
        rw [map_smul, map_add, map_smul, ← hmu, h6, h5]
        ext <;> simp [div_mul_cancel₀ _ ht']
      rw [KahlerPotential.metric_add_right hΦ2, KahlerPotential.metric_smul_self hΦ2,
        Complex.div_ofReal_re] at h7
      field_simp at h7
      linarith

/-- **Parallel transport into a critical point is the gradient flow**, with another time. -/
theorem exists_isDescentLine {k : M} (hk : f k = 0 ∧ mvfderiv I f k = 0) {t : ℝ} (ht : 0 < t)
    {u : ℝ → E} (hu : KahlerPotential.IsTransportLine Φ
      (fun s => j '' (f ⁻¹' {(1 - s) • (t : ℂ)})) 0 u (Ico 0 1))
    (hlim : Tendsto u (𝓝[<] 1) (𝓝 (j k))) :
    ∃ c, IsDescentLine I j (metric Φ) f c ∧ Tendsto c atTop (𝓝 k) ∧ j (c 0) = u 0 ∧
      ∀ s ∈ Ico (0 : ℝ) 1, ∃ τ ∈ Ici (0 : ℝ), j (c τ) = u s := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have : Nonempty M := ⟨k⟩
  have hΦ2 := contDiff_infty.1 hΦ.contDiff 2
  choose! hmem v hv ho using hu
  choose! c hc hjc using hmem
  have hvel := fun s hs => continuousWithinAt_velocity hj hf hΦ ht (u := u) (v := v)
    (fun r hr => ⟨⟨c r, hc r hr, hjc r hr⟩, hv r hr, fun w hw => by simpa using ho r hr w hw⟩)
    (s := s) hs
  -- the time of the gradient flow
  let b : ℝ → ℝ := fun s => metric Φ (u s) (v s) (v s)
  have hb : ∀ s ∈ Ico (0 : ℝ) 1, 0 < b s := fun s hs => hΦ.pos _ _ (hvel s hs).2.1
  have hbc : ContinuousOn b (Ico 0 1) := by
    obtain ⟨Ω, hΩ, hΩΦ⟩ :=
      KahlerPotential.exists_continuous_kahlerForm (contDiff_infty.1 hΦ.contDiff 2)
    have h1 : ContinuousOn v (Ico 0 1) := fun s hs => (hvel s hs).1
    have h2 : ContinuousOn u (Ico 0 1) := fun s hs => (hv s hs).continuousWithinAt
    exact (((hΩ.comp_continuousOn h2).clm_apply h1).clm_apply (h1.const_smul Complex.I)).congr
      fun s _ => (hΩΦ _ _ _).symm
  let a : ℝ → ℝ := fun r => b (max r 0) / t
  have hav : ∀ s ∈ Ico (0 : ℝ) 1, a s = b s / t := fun s hs => by
    simp only [a, max_eq_left hs.1]
  have ha : ContinuousOn a (Iio 1) :=
    (hbc.comp (by fun_prop) fun r hr => ⟨le_max_right _ _, max_lt hr one_pos⟩).div_const t
  let T : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, a r
  have hT : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt T (a s) (Ico 0 1) s := fun s hs =>
    (intervalIntegral.integral_hasDerivAt_right
      (ha.mono (ordConnected_Iio.uIcc_subset (mem_Iio.2 one_pos) hs.2)).intervalIntegrable
      (ha.stronglyMeasurableAtFilter isOpen_Iio s hs.2)
      (ha.continuousAt (Iio_mem_nhds hs.2))).hasDerivWithinAt
  have hck : Tendsto c (𝓝[<] 1) (𝓝 k) := by
    rw [hj.isEmbedding.tendsto_nhds_iff]
    refine hlim.congr' ?_
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact (hjc r hr).symm
  have hTlim : Tendsto T (𝓝[<] 1) atTop := by
    obtain ⟨L, hL, hfL⟩ := exists_norm_sq_mul_le hj hf hΦ hk.2
    obtain ⟨s₁, hs₁, hs⟩ := mem_nhdsLT_iff_exists_Ico_subset.1
      (inter_mem (hck.eventually hfL) (Ico_mem_nhdsLT (zero_lt_one' ℝ)))
    -- the line approaches the critical point at most exponentially in the new time
    have h1 : ∀ s ∈ Ico s₁ 1, ‖v s‖ ≤ L * a s * ‖u s - j k‖ := fun s hs' => by
      obtain ⟨h2, h3⟩ := hs hs'
      obtain ⟨ξ, hξ, hfξ⟩ := ((hvel s h3).2.2 (c s) (hjc s h3)).1
      have h5 : ‖mvfderiv I j (c s) ξ‖ * ‖mvfderiv I f (c s) ξ‖ ≤ _ := h2 ξ
      rw [hfξ, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le, hξ, hjc s h3] at h5
      rw [hav s h3, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ ht]
      exact h5.trans_eq (by ring)
    have h2 := monotoneOn_norm_sq_mul_exp (convex_Ico s₁ 1) (j k)
      (fun s hs' => (hv s (hs hs').2).mono fun r hr => (hs hr).2)
      (fun s hs' => ((hT s (hs hs').2).mono fun r hr => (hs hr).2).const_mul L) h1
    have h3 : ∀ s ∈ Ico (0 : ℝ) 1, 0 < ‖u s - j k‖ ^ 2 := fun s hs' => by
      have h4 : c s ≠ k := fun h5 => by
        have h6 : f (c s) = (1 - s) • (t : ℂ) := hc s hs'
        rw [h5, hk.1] at h6
        exact smul_ne_zero (sub_pos.2 hs'.2).ne' ht' h6.symm
      have h5 : u s - j k ≠ 0 := sub_ne_zero.2 (hjc s hs' ▸ hj.isEmbedding.injective.ne h4)
      positivity
    have h4 : Tendsto (fun s => ‖u s - j k‖ ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using (hlim.sub_const (j k)).norm.pow 2, ?_⟩
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with s hs' using h3 s hs'
    have h5 : Tendsto (fun s => Real.exp (2 * (L * T s))) (𝓝[<] 1) atTop := by
      refine tendsto_atTop_mono' _ ?_ (h4.inv_tendsto_nhdsGT_zero.const_mul_atTop
        (mul_pos (h3 s₁ (hs ⟨le_rfl, hs₁⟩).2) (Real.exp_pos (2 * (L * T s₁)))))
      filter_upwards [Ico_mem_nhdsLT hs₁] with s hs'
      rw [Pi.inv_apply, ← div_eq_mul_inv, div_le_iff₀ (h3 s (hs hs').2), mul_comm (Real.exp _)]
      exact h2 ⟨le_rfl, hs₁⟩ hs' hs'.1
    exact (tendsto_const_mul_atTop_of_pos hL).1
      ((tendsto_const_mul_atTop_of_pos two_pos).1 (Real.tendsto_exp_comp_atTop.1 h5))
  have himg : T '' Ico 0 1 = Ici 0 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact intervalIntegral.integral_nonneg hs.1 fun r hr =>
        (hav r ⟨hr.1, hr.2.trans_lt hs.2⟩ ▸ div_pos (hb r ⟨hr.1, hr.2.trans_lt hs.2⟩) ht).le
    · have h1 := isPreconnected_Ico.intermediate_value_Ici (a := 0) ⟨le_rfl, one_pos⟩
        (le_principal_iff.2 (Ico_mem_nhdsLT (zero_lt_one' ℝ)))
        (fun s hs => (hT s hs).continuousWithinAt) hTlim
      simpa [T] using h1
  obtain ⟨σ, hσm, hσT, hσ⟩ := exists_timeChange (convex_Ico 0 1) hT
    (fun s hs => hav s hs ▸ div_pos (hb s hs) ht) himg
  have hσlim : Tendsto σ atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩, ?_⟩
    · obtain ⟨b', hb', hb1⟩ := exists_between (max_lt hb one_pos)
      have hb0 : b' ∈ Ico (0 : ℝ) 1 := ⟨(le_max_right _ _).trans hb'.le, hb1⟩
      have hT0 : T b' ∈ Ici 0 := himg ▸ mem_image_of_mem T hb0
      filter_upwards [eventually_ge_atTop (T b')] with τ hτ
      calc b < b' := (le_max_left _ _).trans_lt hb'
        _ = σ (T b') := (hσT b' hb0).symm
        _ ≤ σ τ := hσm hT0 (mem_Ici.2 (hT0.trans hτ)) hτ
    · filter_upwards [eventually_ge_atTop 0] with τ hτ using (hσ τ hτ).1.2.trans hb
    · filter_upwards [eventually_ge_atTop 0] with τ hτ using (hσ τ hτ).1.2
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  refine ⟨c ∘ σ, fun τ hτ => ?_, hck.comp hσlim, ?_,
    fun s hs => ⟨T s, himg ▸ mem_image_of_mem T hs, ?_⟩⟩
  · obtain ⟨hs, -, hσ'⟩ := hσ τ hτ
    refine ⟨(a (σ τ))⁻¹ • v (σ τ), ?_, fun ξ => ?_⟩
    · exact ((hv _ hs).scomp τ hσ' fun x hx => (hσ x hx).1).congr (fun x hx => hjc _ (hσ x hx).1)
        (hjc _ hs)
    · have h1 := ((hvel _ hs).2.2 _ (hjc _ hs)).2 ξ
      have h2 := hb _ hs
      rw [comp_apply, hjc _ hs, metric, KahlerPotential.kahlerForm_smul_left hΦ2, hav _ hs, inv_div,
        div_mul_eq_mul_div, div_eq_iff h2.ne', neg_mul, mul_comm _ (b _)]
      exact h1
  · have h1 := hσT 0 h0
    simp only [T, intervalIntegral.integral_same] at h1
    rw [comp_apply, h1, hjc 0 h0]
  · rw [comp_apply, hσT s hs, hjc s hs]

omit [FiniteDimensional ℂ E] in
/-- The velocity of a line of descent. -/
theorem hasDerivWithinAt_of_metric_eq {c : ℝ → M} {τ : ℝ} (hτ : τ ∈ Ici (0 : ℝ)) {v : E}
    (hv : HasDerivWithinAt (j ∘ c) v (Ici 0) τ) (hvf : ∀ ξ : TangentSpace I (c τ),
      metric Φ (j (c τ)) v (mvfderiv I j (c τ) ξ) = -(mvfderiv I f (c τ) ξ).re) :
    HasDerivWithinAt (f ∘ c) (-(metric Φ (j (c τ)) v v : ℂ)) (Ici 0) τ ∧
      ∃ ξ : TangentSpace I (c τ), mvfderiv I j (c τ) ξ = v ∧
        mvfderiv I f (c τ) ξ = -(metric Φ (j (c τ)) v v : ℂ) := by
  obtain ⟨N, G, h, hm, -, -⟩ := exists_isPresentation hj hf (univ_mem (f := 𝓝 (c τ)))
  have h2 : HasDerivWithinAt (G ∘ (j ∘ c)) (fderiv ℂ G (j (c τ)) v) (Ici 0) τ :=
    ((h.hasStrictFDerivAt hm).hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt τ hv
  have h3 : HasDerivWithinAt (fun r => ((f (c r), 0) : ℂ × (hj.isImmersion.isImmersionAt
      (c τ)).complement)) (fderiv ℂ G (j (c τ)) v) (Ici 0) τ := by
    refine h2.congr_of_eventuallyEq ?_ (h.apply_eq _ hm).symm
    filter_upwards [hv.continuousWithinAt.preimage_mem_nhdsWithin (h.isOpen.mem_nhds hm)] with r hr
    exact (h.apply_eq _ hr).symm
  have h4 : HasDerivWithinAt (f ∘ c) (fderiv ℂ G (j (c τ)) v).1 (Ici 0) τ :=
    hasFDerivAt_fst.comp_hasDerivWithinAt τ h3
  have h5 : (fderiv ℂ G (j (c τ)) v).2 = 0 := (uniqueDiffOn_Ici 0 τ hτ).eq_deriv _
    (hasFDerivAt_snd.comp_hasDerivWithinAt τ h3) (hasDerivWithinAt_const τ _ 0)
  obtain ⟨ξ, hξ⟩ := h.exists_tangent _ hm v h5
  have h6 : mvfderiv I f (c τ) ξ = -(metric Φ (j (c τ)) v v : ℂ) := by
    have h7 := hvf ξ
    have h8 := hvf (Complex.I • ξ)
    rw [map_smul, map_smul, hξ, KahlerPotential.metric_smul_self (contDiff_infty.1 hΦ.contDiff 2)]
      at h8
    rw [hξ] at h7
    refine Complex.ext ?_ ?_
    · simp [h7]
    · simpa using h8.symm
  have h7 := h.fderiv_mvfderiv hm ((hj.contMDiff _).mdifferentiableAt (by simp))
    ((hf _).mdifferentiableAt (by simp)) ξ
  rw [hξ, h6] at h7
  exact ⟨by rwa [h7] at h4, ξ, hξ, h6⟩

/-- Along a line of descent from a positive value to a critical point of value zero the function is
real, positive and has a negative derivative. -/
theorem exists_height {c : ℝ → M} {v : ℝ → E} {k : M} {t : ℝ} (ht : 0 < t) (h0 : f (c 0) = t)
    (hv : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt (j ∘ c) (v τ) (Ici 0) τ ∧
      ∀ ξ : TangentSpace I (c τ),
        metric Φ (j (c τ)) (v τ) (mvfderiv I j (c τ) ξ) = -(mvfderiv I f (c τ) ξ).re)
    (hk : f k = 0 ∧ mvfderiv I f k = 0) (hlim : Tendsto c atTop (𝓝 k)) :
    ∃ g : ℝ → ℝ, ∀ τ ∈ Ici (0 : ℝ), f (c τ) = g τ ∧ 0 < g τ ∧
      HasDerivWithinAt g (-metric Φ (j (c τ)) (v τ) (v τ)) (Ici 0) τ := by
  have hvel := fun τ hτ => hasDerivWithinAt_of_metric_eq hj hf hΦ hτ (hv τ hτ).1 (hv τ hτ).2
  have hnn : ∀ y v : E, 0 ≤ metric Φ y v v := fun y v => by
    rcases eq_or_ne v 0 with rfl | h1
    · simpa using (KahlerPotential.metric_smul_self (contDiff_infty.1 hΦ.contDiff 2) y 0 0).ge
    · exact (hΦ.pos y v h1).le
  have hg : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ => (f (c τ)).re)
      (-metric Φ (j (c τ)) (v τ) (v τ)) (Ici 0) τ := fun τ hτ => by
    simpa [comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt τ (hvel τ hτ).1
  have him : ∀ τ ∈ Ici (0 : ℝ), f (c τ) = (f (c τ)).re := fun τ hτ => by
    have h1 : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ => (f (c τ)).im) 0 (Ici 0) r :=
      fun r hr => by
        simpa [comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt r (hvel r hr).1
    have h2 := constant_of_has_deriv_right_zero (a := 0) (b := τ)
      (fun r hr => (h1 r hr.1).continuousWithinAt.mono fun x hx => hx.1)
      (fun r hr => (h1 r hr.1).mono (Ici_subset_Ici.2 hr.1)) τ ⟨hτ, le_rfl⟩
    rw [h0, Complex.ofReal_im] at h2
    exact Complex.ext rfl (h2.trans (Complex.ofReal_im _).symm)
  have hmono : AntitoneOn (fun τ => (f (c τ)).re) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (fun τ hτ => (hg τ hτ).continuousWithinAt)
      (fun τ hτ => (hg τ (interior_subset hτ)).mono interior_subset)
      fun τ _ => neg_nonpos.2 (hnn _ _)
  have hnonneg : ∀ τ ∈ Ici (0 : ℝ), 0 ≤ (f (c τ)).re := fun τ hτ => by
    have h1 : Tendsto (fun τ => (f (c τ)).re) atTop (𝓝 0) := by
      simpa [hk.1, comp_def] using
        (Complex.continuous_re.tendsto _).comp ((hf.continuous.tendsto k).comp hlim)
    exact le_of_tendsto h1 (by
      filter_upwards [eventually_ge_atTop τ] with r hr using hmono hτ (hτ.trans hr) hr)
  refine ⟨fun τ => (f (c τ)).re, fun τ hτ => ⟨him τ hτ, (hnonneg τ hτ).lt_of_ne' fun h1 => ?_,
    hg τ hτ⟩⟩
  -- the first zero
  let S : Set ℝ := Ici 0 ∩ (fun τ => (f (c τ)).re) ⁻¹' {0}
  have hS : IsClosed S := ContinuousOn.preimage_isClosed_of_isClosed
    (fun τ hτ => (hg τ hτ).continuousWithinAt) isClosed_Ici isClosed_singleton
  have hSk : ∀ r ∈ S, c r = k := fun r hr => by
    have hsub : Ici r ⊆ Ici 0 := Ici_subset_Ici.2 hr.1
    have h2 : ∀ x ∈ Ici r, (f (c x)).re = 0 := fun x hx =>
      le_antisymm ((hmono hr.1 (hsub hx) hx).trans_eq hr.2) (hnonneg x (hsub hx))
    have h3 : ∀ x ∈ Ici r, v x = 0 := fun x hx => by
      have h4 := (uniqueDiffOn_Ici r x hx).eq_deriv _ ((hg x (hsub hx)).mono hsub)
        ((hasDerivWithinAt_const x _ 0).congr h2 (h2 x hx))
      by_contra h5
      exact (hΦ.pos _ _ h5).ne' (neg_eq_zero.1 h4)
    have h4 : ∀ x ∈ Ici r, j (c x) = j (c r) := fun x hx =>
      constant_of_has_deriv_right_zero (a := r) (b := x) (f := j ∘ c)
        (fun y hy => (hv y (hsub hy.1)).1.continuousWithinAt.mono fun z hz => hsub hz.1)
        (fun y hy => h3 y hy.1 ▸ (hv y (hsub hy.1)).1.mono (Ici_subset_Ici.2 (hsub hy.1)))
        x ⟨hx, le_rfl⟩
    refine hj.isEmbedding.injective (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
      ((hj.isEmbedding.continuous.tendsto k).comp hlim))
    filter_upwards [eventually_ge_atTop r] with x hx using (h4 x hx).symm
  obtain ⟨hτ₁, hgτ₁⟩ := hS.csInf_mem ⟨τ, hτ, h1⟩ ⟨0, fun r hr => hr.1⟩
  have hcτ₁ := hSk _ ⟨hτ₁, hgτ₁⟩
  have hpos : 0 < sInf S := hτ₁.lt_of_ne fun h2 => ht.ne' (by
    have h3 := (congrArg (fun x => (f (c x)).re) h2).trans hgτ₁
    rwa [h0, Complex.ofReal_re] at h3)
  -- the line reaches the critical point at most exponentially
  obtain ⟨L, hL, hfL⟩ := exists_norm_sq_mul_le hj hf hΦ hk.2
  have hc : Tendsto c (𝓝[≤] sInf S) (𝓝 k) := by
    rw [hj.isEmbedding.tendsto_nhds_iff, ← hcτ₁]
    exact (hv _ hτ₁).1.continuousWithinAt.mono_left
      (nhdsWithin_le_of_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hpos)))
  obtain ⟨r, hr, hrS⟩ := mem_nhdsLE_iff_exists_Icc_subset.1 (inter_mem (hc.eventually hfL)
    (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hpos)))
  have h2 := monotoneOn_norm_sq_mul_exp (convex_Icc r (sInf S)) (j k)
    (fun x hx => (hv x (hrS hx).2).1.mono fun y hy => (hrS hy).2)
    (fun x _ => ((hasDerivWithinAt_id x _).const_mul L)) (fun x hx => by
      obtain ⟨-, ξ, hξ, hfξ⟩ := hvel x (hrS hx).2
      have h4 : ‖mvfderiv I j (c x) ξ‖ * ‖mvfderiv I f (c x) ξ‖ ≤ _ := (hrS hx).1 ξ
      rw [hξ, hfξ, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hnn _ _)] at h4
      rw [mul_one]
      rcases (hnn (j (c x)) (v x)).eq_or_lt with h6 | h6
      · have h7 : v x = 0 := by
          by_contra h5
          exact (hΦ.pos _ _ h5).ne h6
        rw [h7, norm_zero]
        positivity
      · exact le_of_mul_le_mul_right h4 h6) ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr.le
  have h3 : j (c r) = j k := by
    simp only [comp_apply, hcτ₁, sub_self, norm_zero] at h2
    have h4 : ‖j (c r) - j k‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_left (h2.trans_eq (by simp)) (Real.exp_pos _)
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm h4 (sq_nonneg _))))
  refine (csInf_le ⟨0, fun x hx => hx.1⟩ (show r ∈ S from ⟨(hrS ⟨le_rfl, hr.le⟩).2, ?_⟩)).not_gt hr
  simp [hj.isEmbedding.injective h3, hk.1]

omit [FiniteDimensional ℂ E] hΦ in
/-- The tangent vectors of a fibre. -/
theorem exists_mvfderiv_eq_of_mem_tangent {m : M} {w : E}
    (hw : w ∈ tangent (j '' (f ⁻¹' {f m})) (j m)) :
    ∃ ξ : TangentSpace I m, mvfderiv I j m ξ = w ∧ mvfderiv I f m ξ = 0 := by
  obtain ⟨N, G, h, hm, -, -⟩ := exists_isPresentation hj hf (univ_mem (f := 𝓝 m))
  have h1 : fderiv ℂ G (j m) w = 0 := apply_eq_zero_of_mem_tangent
    ((h.hasStrictFDerivAt hm).hasFDerivAt.restrictScalars ℝ) (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (h.isOpen.mem_nhds hm), self_mem_nhdsWithin]
        with x hx hx'
      rw [(h.mem_image_iff hx).1 hx', h.apply_eq m hm]) hw
  obtain ⟨ξ, rfl⟩ := h.exists_tangent m hm w (congrArg Prod.snd h1)
  rw [h.fderiv_mvfderiv hm ((hj.contMDiff m).mdifferentiableAt (by simp))
    ((hf m).mdifferentiableAt (by simp))] at h1
  exact ⟨ξ, rfl, congrArg Prod.fst h1⟩

/-- **The gradient flow into a critical point is parallel transport**, with another time. -/
theorem exists_isTransportLine (hcrit : ∀ m, mvfderiv I f m = 0 → f m = 0) {k : M}
    (hk : f k = 0 ∧ mvfderiv I f k = 0) {t : ℝ} (ht : 0 < t) {c : ℝ → M}
    (hc : IsDescentLine I j (metric Φ) f c) (hct : f (c 0) = t) (hlim : Tendsto c atTop (𝓝 k)) :
    ∃ u, KahlerPotential.IsTransportLine Φ (fun s => j '' (f ⁻¹' {(1 - s) • (t : ℂ)})) 0 u
      (Ico 0 1) ∧ Tendsto u (𝓝[<] 1) (𝓝 (j k)) ∧
        ∀ τ ∈ Ici (0 : ℝ), ∀ s ∈ Ico (0 : ℝ) 1, f (c τ) = (1 - s) • (t : ℂ) → u s = j (c τ) := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hΦ2 := contDiff_infty.1 hΦ.contDiff 2
  choose! v hv using hc
  obtain ⟨g, hg⟩ := exists_height hj hf hΦ ht hct hv hk hlim
  have hvel := fun τ hτ => hasDerivWithinAt_of_metric_eq hj hf hΦ hτ (hv τ hτ).1 (hv τ hτ).2
  let b : ℝ → ℝ := fun τ => metric Φ (j (c τ)) (v τ) (v τ)
  have hb : ∀ τ ∈ Ici (0 : ℝ), 0 < b τ := fun τ hτ => hΦ.pos _ _ fun h1 => (hg τ hτ).2.1.ne' (by
    have h2 : ∀ ξ : TangentSpace I (c τ), (mvfderiv I f (c τ) ξ).re = 0 := fun ξ => by
      have h3 := (hv τ hτ).2 ξ
      rw [h1, KahlerPotential.metric_zero_left, zero_eq_neg] at h3
      exact h3
    have h3 : mvfderiv I f (c τ) = 0 := ContinuousLinearMap.ext fun ξ =>
      Complex.ext (h2 ξ) (by simpa using h2 (Complex.I • ξ))
    have h4 := hcrit _ h3
    rw [(hg τ hτ).1] at h4
    exact_mod_cast h4)
  -- the time of parallel transport
  let S : ℝ → ℝ := fun τ => 1 - g τ / t
  have hS : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt S (b τ / t) (Ici 0) τ := fun τ hτ => by
    simpa [neg_div] using ((hg τ hτ).2.2.div_const t).const_sub 1
  have hS0 : S 0 = 0 := by
    have h1 : f (c 0) = t := hct
    rw [(hg 0 self_mem_Ici).1] at h1
    simp [S, Complex.ofReal_injective h1, ht.ne']
  have hSlim : Tendsto S atTop (𝓝 1) := by
    have h1 : Tendsto (fun τ => (f (c τ)).re) atTop (𝓝 0) := by
      simpa [hk.1, comp_def] using
        (Complex.continuous_re.tendsto _).comp ((hf.continuous.tendsto k).comp hlim)
    have h2 : Tendsto g atTop (𝓝 0) := h1.congr' (by
      filter_upwards [eventually_ge_atTop 0] with τ hτ
      rw [(hg τ hτ).1, Complex.ofReal_re])
    simpa using (h2.div_const t).const_sub 1
  have himg : S '' Ici 0 = Ico 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨τ, hτ, rfl⟩
      refine ⟨?_, sub_lt_self _ (div_pos (hg τ hτ).2.1 ht)⟩
      rw [← hS0]
      exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun r hr => (hS r hr).continuousWithinAt)
        (fun r hr => (hS r (interior_subset hr)).mono interior_subset)
        (fun r hr => (div_pos (hb r (interior_subset hr)) ht).le) self_mem_Ici hτ hτ
    · have h1 := isPreconnected_Ici.intermediate_value_Ico (a := 0) self_mem_Ici
        (le_principal_iff.2 (Ici_mem_atTop 0)) (fun τ hτ => (hS τ hτ).continuousWithinAt) hSlim
      rwa [hS0] at h1
  obtain ⟨σ, hσm, hσS, hσ⟩ := exists_timeChange (convex_Ici 0) hS
    (fun τ hτ => div_pos (hb τ hτ) ht) himg
  have hσlim : Tendsto σ (𝓝[<] 1) atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have h1 : S (max b 0) ∈ Ico 0 1 := himg ▸ mem_image_of_mem S (le_max_right b 0)
    filter_upwards [Ico_mem_nhdsLT h1.2] with s hs
    calc b ≤ max b 0 := le_max_left _ _
      _ = σ (S (max b 0)) := (hσS _ (le_max_right b 0)).symm
      _ ≤ σ s := hσm h1 ⟨h1.1.trans hs.1, hs.2⟩ hs.1
  have hgS : ∀ τ ∈ Ici (0 : ℝ), f (c τ) = (1 - S τ) • (t : ℂ) := fun τ hτ => by
    rw [(hg τ hτ).1, sub_sub_cancel, Complex.real_smul, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ ht.ne']
  refine ⟨j ∘ c ∘ σ, fun s hs => ?_,
    (hj.isEmbedding.continuous.tendsto k).comp (hlim.comp hσlim), fun τ hτ s hs h1 => ?_⟩
  · obtain ⟨hτ, hSσ, hσ'⟩ := hσ s hs
    have h1 : f (c (σ s)) = (1 - s) • (t : ℂ) := by rw [hgS _ hτ, hSσ]
    refine ⟨⟨c (σ s), h1, rfl⟩, _, (hv _ hτ).1.scomp s hσ' fun r hr => (hσ r hr).1, fun w hw => ?_⟩
    obtain ⟨ξ, rfl, hξ⟩ := exists_mvfderiv_eq_of_mem_tangent hj hf (m := c (σ s)) (w := w)
      (by rwa [h1])
    have h2 := (hv _ hτ).2 (Complex.I • ξ)
    rw [map_smul, map_smul, hξ, smul_zero, Complex.zero_re] at h2
    rw [zero_mul, add_zero, KahlerPotential.kahlerForm_smul_left hΦ2,
      KahlerPotential.kahlerForm_eq_neg_metric hΦ2, comp_apply, comp_apply, h2, neg_neg, mul_zero]
  · have h2 : s = S τ :=
      sub_right_injective (smul_left_injective ℝ ht' (h1.symm.trans (hgS τ hτ)))
    rw [comp_apply, comp_apply, h2, hσS τ hτ]

/-- The points of a fibre that parallel transport carries into a critical set are those that the
gradient flow carries there. -/
theorem vanishingSet_eq_of_pos {K : Set M} (hK : ∀ k ∈ K, f k = 0 ∧ mvfderiv I f k = 0)
    (hcrit : ∀ m, mvfderiv I f m = 0 → f m = 0) {t : ℝ} (ht : 0 < t) :
    KahlerPotential.vanishingSet Φ (fun s => j '' (f ⁻¹' {(1 - s) • (t : ℂ)})) (j '' K) 0 =
      j '' (stableSet I j (metric Φ) f K ∩ f ⁻¹' {(t : ℂ)}) := by
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, rfl, hu, _, ⟨k, hk, rfl⟩, hlim⟩
    obtain ⟨c, hc, hck, hc0, -⟩ := exists_isDescentLine hj hf hΦ (hK k hk) ht hu hlim
    obtain ⟨m, hm, hmu⟩ := (hu 0 h0).1
    obtain rfl : c 0 = m := hj.isEmbedding.injective (hc0.trans hmu.symm)
    exact ⟨c 0, ⟨⟨c, rfl, hc, k, hk, hck⟩, by simpa using hm⟩, hc0⟩
  · rintro _ ⟨_, ⟨⟨c, rfl, hc, k, hk, hlim⟩, hct⟩, rfl⟩
    obtain ⟨u, hu, huk, huc⟩ := exists_isTransportLine hj hf hΦ hcrit (hK k hk) ht hc hct hlim
    exact ⟨u, huc 0 self_mem_Ici 0 h0 (by simpa using hct), hu, j k, mem_image_of_mem j hk, huk⟩

/-- **No line is lost**: all lines of parallel transport into a critical set extend back to the
fibre over `t` exactly when all lines of descent into it do. -/
theorem forall_exists_isTransportLine_iff {K : Set M} (hK : ∀ k ∈ K, f k = 0 ∧ mvfderiv I f k = 0)
    (hcrit : ∀ m, mvfderiv I f m = 0 → f m = 0) {t : ℝ} (ht : 0 < t) :
    (∀ s ∈ Ico (0 : ℝ) 1, ∀ y ∈ KahlerPotential.vanishingSet Φ
        (fun s => j '' (f ⁻¹' {(1 - s) • (t : ℂ)})) (j '' K) s, ∃ u : ℝ → E, u s = y ∧
          KahlerPotential.IsTransportLine Φ (fun s => j '' (f ⁻¹' {(1 - s) • (t : ℂ)})) 0 u
            (Ico 0 1)) ↔
      ∀ s ∈ Ico (0 : ℝ) 1, ∀ m ∈ stableSet I j (metric Φ) f K ∩ f ⁻¹' {(1 - s) • (t : ℂ)},
        ∃ c, IsDescentLine I j (metric Φ) f c ∧ f (c 0) = t ∧ (∃ k ∈ K, Tendsto c atTop (𝓝 k)) ∧
          m ∈ c '' Ici 0 := by
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have := FiniteDimensional.complete ℂ E
  have hF := ((isRelativeVanishingCycle_iff hj hf hcrit isCompact_empty (by simp) ht' one_pos _).2
    rfl).isSmoothFamilyAt
  have hV : ∀ s ∈ Ico (0 : ℝ) 1, KahlerPotential.vanishingSet Φ
      (fun s => j '' (f ⁻¹' {(1 - s) • (t : ℂ)})) (j '' K) s =
        j '' (stableSet I j (metric Φ) f K ∩ f ⁻¹' {(1 - s) • (t : ℂ)}) := fun s hs => by
    have h1 := vanishingSet_eq_of_pos hj hf hΦ hK hcrit (mul_pos (sub_pos.2 hs.2) ht)
    rw [KahlerPotential.vanishingSet_comp_affine (contDiff_infty.1 hΦ.contDiff 2) hs.2,
      Complex.real_smul, ← Complex.ofReal_mul, ← h1]
    congr! 5 with r
    push_cast [Complex.real_smul]
    ring
  refine forall₂_congr fun s hs => ?_
  rw [hV s hs, forall_mem_image]
  refine forall₂_congr fun m hm => ⟨fun ⟨u, hum, hu⟩ => ?_,
    fun ⟨c, hc, hct, ⟨k, hk, hck⟩, τ, hτ, hcm⟩ => ?_⟩
  · obtain ⟨u', hu's, hu', _, ⟨k, hk, rfl⟩, hlim⟩ := (hV s hs).superset (mem_image_of_mem j hm)
    have h1 := hu.ite hΦ hs (hF s hs _ (hu s hs).1) hu' (hum.trans hu's.symm)
    have h2 : Tendsto (fun r => if r < s then u r else u' r) (𝓝[<] 1) (𝓝 (j k)) := by
      refine hlim.congr' ?_
      filter_upwards [Ico_mem_nhdsLT hs.2] with r hr
      rw [if_neg hr.1.not_gt]
    obtain ⟨c, hc, hck, hc0, hcu⟩ := exists_isDescentLine hj hf hΦ (hK k hk) ht h1 h2
    refine ⟨c, hc, ?_, ⟨k, hk, hck⟩, ?_⟩
    · obtain ⟨m', hm', hmu⟩ := (h1 0 h0).1
      rw [hj.isEmbedding.injective (hc0.trans hmu.symm)]
      simpa using hm'
    · obtain ⟨τ, hτ, h3⟩ := hcu s hs
      rw [if_neg (lt_irrefl s), hu's] at h3
      exact ⟨τ, hτ, hj.isEmbedding.injective h3⟩
  · obtain ⟨u, hu, -, huc⟩ := exists_isTransportLine hj hf hΦ hcrit (hK k hk) ht hc hct hck
    exact ⟨u, hcm ▸ huc τ hτ s hs (hcm ▸ hm.2), hu⟩

/-- **The two descriptions of relative vanishing cycles.**  The points of a fibre that parallel
transport carries into a critical set `K` of value zero are those that the gradient flow carries
there, and all lines of the one flow into `K` extend back to the fibre if those of the other do.
The gradient is that of the real part of `f` times the number of modulus one that makes the value of
`f` positive. -/
theorem vanishingSet_eq {K : Set M} (hK : ∀ k ∈ K, f k = 0 ∧ mvfderiv I f k = 0)
    (hcrit : ∀ m, mvfderiv I f m = 0 → f m = 0) {t : ℂ} (ht : t ≠ 0) :
    KahlerPotential.vanishingSet Φ (fun s => j '' (f ⁻¹' {(1 - s) • t})) (j '' K) 0 =
        j '' (stableSet I j (metric Φ) (fun m => ‖t‖ / t * f m) K ∩ f ⁻¹' {t}) ∧
      ((∀ s ∈ Ico (0 : ℝ) 1, ∀ y ∈ KahlerPotential.vanishingSet Φ
          (fun s => j '' (f ⁻¹' {(1 - s) • t})) (j '' K) s, ∃ u : ℝ → E, u s = y ∧
            KahlerPotential.IsTransportLine Φ (fun s => j '' (f ⁻¹' {(1 - s) • t})) 0 u (Ico 0 1)) ↔
        ∀ s ∈ Ico (0 : ℝ) 1,
          ∀ m ∈ stableSet I j (metric Φ) (fun m => ‖t‖ / t * f m) K ∩ f ⁻¹' {(1 - s) • t},
            ∃ c, IsDescentLine I j (metric Φ) (fun m => ‖t‖ / t * f m) c ∧ f (c 0) = t ∧
              (∃ k ∈ K, Tendsto c atTop (𝓝 k)) ∧ m ∈ c '' Ici 0) := by
  have ht' : 0 < ‖t‖ := norm_pos_iff.2 ht
  have hr : (‖t‖ / t : ℂ) ≠ 0 := div_ne_zero (by simpa) ht
  have hd : ∀ m, mvfderiv I (fun m => ‖t‖ / t * f m) m = (‖t‖ / t : ℂ) • mvfderiv I f m := by
    intro m
    rw [mvfderiv_fun_mul mdifferentiableAt_const ((hf m).mdifferentiableAt (by simp)),
      mvfderiv_const, smul_zero, add_zero]
  have hf' : ContMDiff I 𝓘(ℂ) ω fun m => ‖t‖ / t * f m := contMDiff_const.mul hf
  have hK' : ∀ k ∈ K, ‖t‖ / t * f k = 0 ∧ mvfderiv I (fun m => ‖t‖ / t * f m) k = 0 := by
    intro k hk
    rw [hd, (hK k hk).1, (hK k hk).2]
    simp
  have hcrit' : ∀ m, mvfderiv I (fun m => ‖t‖ / t * f m) m = 0 → ‖t‖ / t * f m = 0 := by
    intro m hm
    rw [hd, smul_eq_zero_iff_right hr] at hm
    rw [hcrit m hm, mul_zero]
  have h1 : ∀ m, ‖t‖ / t * f m = (‖t‖ : ℂ) ↔ f m = t := fun m => by
    rw [← mul_right_inj' hr (c := t), div_mul_cancel₀ _ ht]
  have h2 : ∀ s : ℝ, (fun m => ‖t‖ / t * f m) ⁻¹' {s • (‖t‖ : ℂ)} = f ⁻¹' {s • t} := fun s =>
    Set.ext fun m => by
      change ‖t‖ / t * f m = s • (‖t‖ : ℂ) ↔ f m = s • t
      rw [← mul_right_inj' hr (b := f m) (c := s • t), mul_smul_comm, div_mul_cancel₀ _ ht]
  have h3 : (fun m => ‖t‖ / t * f m) ⁻¹' {(‖t‖ : ℂ)} = f ⁻¹' {t} := Set.ext h1
  have h4 := vanishingSet_eq_of_pos hj hf' hΦ hK' hcrit' ht'
  have h5 := forall_exists_isTransportLine_iff hj hf' hΦ hK' hcrit' ht'
  simp only [h1, h2, h3] at h4 h5
  exact ⟨h4, h5⟩

/-- **Relative vanishing cycles for a Kähler potential from the gradient flow.**  Let zero be the
only critical value of `f`, and `K` a compact set of critical points.  The relative vanishing cycle
of `K` in the fibre over `t` consists of the points of the fibre that flow into `K` along minus the
gradient of the real part of `f`, or of its multiple that is positive on the fibre.  The fibre has
to be so near to zero that each point between them that flows into `K` lies on such a line from the
fibre. -/
theorem _root_.KahlerPotential.isRelativeVanishingCycle_iff_stableSet
    (hcrit : ∀ m, mvfderiv I f m = 0 → f m = 0) {K : Set M} (hKc : IsCompact K)
    (hK : ∀ k ∈ K, f k = 0 ∧ mvfderiv I f k = 0) {t : ℂ} (ht : t ≠ 0) (L : Set E) :
    KahlerPotential.IsRelativeVanishingCycle Φ (fun s => j '' (f ⁻¹' {(1 - s) • t})) (j '' K) 0 L ↔
      L = j '' (stableSet I j (metric Φ) (fun m => ‖t‖ / t * f m) K ∩ f ⁻¹' {t}) ∧
      ∀ s ∈ Ico (0 : ℝ) 1,
        ∀ m ∈ stableSet I j (metric Φ) (fun m => ‖t‖ / t * f m) K ∩ f ⁻¹' {(1 - s) • t},
          ∃ c, IsDescentLine I j (metric Φ) (fun m => ‖t‖ / t * f m) c ∧ f (c 0) = t ∧
            (∃ k ∈ K, Tendsto c atTop (𝓝 k)) ∧ m ∈ c '' Ici 0 := by
  obtain ⟨hV, hl⟩ := vanishingSet_eq hj hf hΦ hK hcrit ht
  have h := (isRelativeVanishingCycle_iff hj hf hcrit hKc hK ht one_pos _).2 rfl
  exact ⟨fun h' => ⟨h'.eq_vanishingSet.trans hV, hl.1 h'.exists_isTransportLine⟩, fun h' => ⟨hΦ,
    h.lt_one, h.isSmoothFamilyAt, h.isCompact, h.isCriticalAt, hl.2 h'.2, h'.1.trans hV.symm⟩⟩

omit hΦ in
/-- **Relative vanishing cycles from the gradient flow.**  Let zero be the only critical value of
`f`, and `K` a compact set of critical points.  The relative vanishing cycle of `K` in the fibre
over `t` consists of the points of the fibre that flow into `K` along minus the gradient of the real
part of `f`, or of its multiple that is positive on the fibre. -/
theorem isRelativeVanishingCycle_iff_stableSet (hcrit : ∀ m, mvfderiv I f m = 0 → f m = 0)
    {K : Set M} (hKc : IsCompact K) (hK : ∀ k ∈ K, f k = 0 ∧ mvfderiv I f k = 0) {t : ℂ}
    (ht : t ≠ 0) (L : Set E) :
    IsRelativeVanishingCycle (fun s => j '' (f ⁻¹' {(1 - s) • t})) (j '' K) 0 L ↔
      L = j '' (stableSet I j (fun _ v w => (⟪v, w⟫_ℂ).re) (fun m => ‖t‖ / t * f m) K ∩
        f ⁻¹' {t}) := by
  have := FiniteDimensional.complete ℂ E
  have h := (isRelativeVanishingCycle_iff hj hf hcrit hKc hK ht one_pos _).2 rfl
  rw [isRelativeVanishingCycle_iff hj hf hcrit hKc hK ht one_pos, ← KahlerPotential.metric_flat,
    ← (vanishingSet_eq hj hf KahlerPotential.isKahlerPotential_flat hK hcrit ht).1,
    KahlerPotential.vanishingSet_flat fun s hs y hy => ⟨_, hs, h.isSmoothFamilyAt s hs y hy⟩]

end Embedding

section Product

variable {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [TopologicalSpace X]
  [ChartedSpace A X] {n : ℕ}

/-- The quadratic function `z₁² + ⋯ + zₙ²` on `X × ℂⁿ`. -/
def quadric (X : Type*) (n : ℕ) (p : X × EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∑ i, p.2 i ^ 2

/-- The quadratic function is holomorphic. -/
theorem contMDiff_quadric :
    ContMDiff (𝓘(ℂ, A).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin n))) 𝓘(ℂ) ω (quadric X n) := by
  have h1 : ContDiff ℂ ω fun b : EuclideanSpace ℂ (Fin n) => ∑ i, b i ^ 2 := by fun_prop
  exact h1.contMDiff.comp contMDiff_snd

/-- The derivative of the quadratic function. -/
theorem mvfderiv_quadric_apply (m : X × EuclideanSpace ℂ (Fin n))
    (v : A × EuclideanSpace ℂ (Fin n)) :
    mvfderiv (𝓘(ℂ, A).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin n))) (quadric X n) m v =
      ∑ i, 2 * m.2 i * v.2 i := by
  have h1 : HasFDerivAt (fun b : EuclideanSpace ℂ (Fin n) => ∑ i, b i ^ 2)
      (∑ i, (2 * m.2 i) • EuclideanSpace.proj (𝕜 := ℂ) i) m.2 := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    simpa using (EuclideanSpace.proj (𝕜 := ℂ) i).hasFDerivAt.pow 2
  have h2 := mfderiv_comp_apply (I := 𝓘(ℂ, A).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin n))) (I'' := 𝓘(ℂ)) m
    h1.differentiableAt.mdifferentiableAt mdifferentiableAt_snd v
  rw [mfderiv_snd, mfderiv_eq_fderiv, h1.fderiv] at h2
  refine h2.trans ?_
  change (∑ i, (2 * m.2 i) • EuclideanSpace.proj (𝕜 := ℂ) i : _ →L[ℂ] ℂ) v.2 = _
  simp

/-- Zero is the only critical value of the quadratic function. -/
theorem quadric_eq_zero (m : X × EuclideanSpace ℂ (Fin n))
    (hm : mvfderiv (𝓘(ℂ, A).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin n))) (quadric X n) m = 0) :
    quadric X n m = 0 := by
  have h1 := mvfderiv_quadric_apply m ((0, m.2) : A × EuclideanSpace ℂ (Fin n))
  rw [hm] at h1
  have h2 : 2 * quadric X n m = 0 := by
    refine Eq.trans ?_ h1.symm
    rw [quadric, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simpa using h2

/-- The points of `X × 0` are critical. -/
theorem quadric_critical {K : Set X} : ∀ m ∈ K ×ˢ {(0 : EuclideanSpace ℂ (Fin n))},
    quadric X n m = 0 ∧
      mvfderiv (𝓘(ℂ, A).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin n))) (quadric X n) m = 0 := by
  rintro ⟨x, b⟩ ⟨-, rfl⟩
  refine ⟨by simp [quadric], ContinuousLinearMap.ext fun v => ?_⟩
  exact (mvfderiv_quadric_apply _ v).trans (by simp)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {j : X × EuclideanSpace ℂ (Fin n) → E}
  (hj : IsSmoothEmbedding (𝓘(ℂ, A).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin n))) 𝓘(ℂ, E) ω j)
  {K : Set X} (hK : IsCompact K) {t : ℂ} (ht : t ≠ 0) (L : Set E)
include hj hK ht

/-- **The source's relative vanishing cycles.**  Let `X` be a complex manifold and `j` a holomorphic
embedding of `X × ℂⁿ` in a Hermitian vector space, which gives it a Kähler metric.  The critical set
of `z₁² + ⋯ + zₙ²` is `X × 0`, and each compact part `K` of it has one relative vanishing cycle in
the fibre over `t ≠ 0`: the points of the fibre that the gradient flow carries into `K`. -/
theorem isRelativeVanishingCycle_quadric_iff :
    IsRelativeVanishingCycle (fun s => j '' (quadric X n ⁻¹' {(1 - s) • t})) (j '' (K ×ˢ {0})) 0 L ↔
      L = j '' (stableSet (𝓘(ℂ, A).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin n))) j
        (fun _ v w => (⟪v, w⟫_ℂ).re) (fun m => ‖t‖ / t * quadric X n m) (K ×ˢ {0}) ∩
          quadric X n ⁻¹' {t}) :=
  isRelativeVanishingCycle_iff_stableSet hj contMDiff_quadric quadric_eq_zero
    (hK.prod isCompact_singleton) quadric_critical ht L

/-- **The source's relative vanishing cycles, for any Kähler metric with a potential.**  Let `X` be
a complex manifold and `j` a holomorphic embedding of `X × ℂⁿ` in a vector space with a Kähler
potential, which gives it a Kähler metric.  The critical set of `z₁² + ⋯ + zₙ²` is `X × 0`.  The
relative vanishing cycle of a compact part `K` of it, in the fibre over `t ≠ 0`, consists of the
points of the fibre that the gradient flow carries into `K`.  The value `t` has to be so small that
each point over the segment from `0` to `t` that flows into `K` lies on a line from the fibre. -/
theorem _root_.KahlerPotential.isRelativeVanishingCycle_quadric_iff {Φ : E → ℝ}
    (hΦ : IsKahlerPotential Φ) :
    KahlerPotential.IsRelativeVanishingCycle Φ (fun s => j '' (quadric X n ⁻¹' {(1 - s) • t}))
        (j '' (K ×ˢ {0})) 0 L ↔
      L = j '' (stableSet (𝓘(ℂ, A).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin n))) j (metric Φ)
        (fun m => ‖t‖ / t * quadric X n m) (K ×ˢ {0}) ∩ quadric X n ⁻¹' {t}) ∧
      ∀ s ∈ Ico (0 : ℝ) 1, ∀ m ∈ stableSet (𝓘(ℂ, A).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin n))) j
        (metric Φ) (fun m => ‖t‖ / t * quadric X n m) (K ×ˢ {0}) ∩ quadric X n ⁻¹' {(1 - s) • t},
          ∃ c, IsDescentLine (𝓘(ℂ, A).prod 𝓘(ℂ, EuclideanSpace ℂ (Fin n))) j (metric Φ)
            (fun m => ‖t‖ / t * quadric X n m) c ∧ quadric X n (c 0) = t ∧
              (∃ k ∈ K ×ˢ {0}, Tendsto c atTop (𝓝 k)) ∧ m ∈ c '' Ici 0 :=
  KahlerPotential.isRelativeVanishingCycle_iff_stableSet hj contMDiff_quadric hΦ quadric_eq_zero
    (hK.prod isCompact_singleton) quadric_critical ht L

end Product

end FurtherNotions.VanishingCycle
