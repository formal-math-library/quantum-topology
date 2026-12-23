/-
A curved product metric on the four-dimensional half-space.
-/
import Canon.Lemmas.Manifold.HalfSpaceWeightedMetric
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# A product metric that is flat in no chart

On the half-space with coordinates `(p₀, p₁, p₂, p₃)`, the normal one first, the metric
`dp₀² + dp₁² + (1 + p₁⁴) dp₂² + dp₃²` is a product of the half-line and a curved three-manifold.
In no chart are its coefficients constant: the lines along `p₁` would go to straight lines, so
`1 + p₁⁴` would be quadratic in `p₁`.

## Main results

* `FurtherTheory.CurvedHalfSpace.not_constant_gram`: the coefficients are constant in no chart.
-/

noncomputable section

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Filter

namespace FurtherTheory.CurvedHalfSpace

/-- The model space of the four-manifold. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The form `v₂ w₂`. -/
def slotForm : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (2 : Fin 4) : E4 →L[ℝ] ℝ).smulRight
    (EuclideanSpace.proj (2 : Fin 4) : E4 →L[ℝ] ℝ)

/-- The values of the form `v₂ w₂`. -/
theorem slotForm_apply (v w : E4) : slotForm v w = v 2 * w 2 := rfl

/-- The function `p₁⁴` on the half-space is smooth. -/
theorem contMDiff_quartic :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ fun x : EuclideanHalfSpace 4 => x.1 1 ^ 4 := by
  have h : ContDiff ℝ ∞ fun u : E4 => u 1 ^ 4 :=
    (contDiff_piLp_apply (p := 2) (i := (1 : Fin 4))).pow 4
  exact h.contMDiff.comp ((𝓡∂ 4).contMDiff)

/-- The metric `dp₀² + dp₁² + (1 + p₁⁴) dp₂² + dp₃²`. -/
def curvedMetric :
    Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ E4
      (fun x : EuclideanHalfSpace 4 => TangentSpace (𝓡∂ 4) x) :=
  Manifold.halfSpaceWeightedMetric (n := 4) (B := slotForm)
    (f := fun x : EuclideanHalfSpace 4 => x.1 1 ^ 4) one_pos
    (fun v w => by rw [slotForm_apply, slotForm_apply, mul_comm])
    (fun v => by rw [slotForm_apply]; exact mul_self_nonneg _)
    (fun x => by positivity) contMDiff_quartic

/-- The values of the curved metric. -/
theorem curvedMetric_inner (x : EuclideanHalfSpace 4) (v w : E4) :
    curvedMetric.inner x v w = ⟪v, w⟫ + x.1 1 ^ 4 * (v 2 * w 2) :=
  (Manifold.halfSpaceWeightedMetric_inner _ _ _ _ _ x v w).trans (by rw [one_mul]; rfl)

/-- No smooth map carries the curved metric to constant coefficients. -/
theorem false_of_isometry_to_constant {U : Set E4} (hU : IsOpen U) (hne : U.Nonempty)
    {S : E4 → E4} (hS : ContDiffOn ℝ ∞ S U) {B : E4 →L[ℝ] E4 →L[ℝ] ℝ}
    (hiso : ∀ u ∈ U, ∀ v w, B (fderiv ℝ S u v) (fderiv ℝ S u w) =
      ⟪v, w⟫ + u 1 ^ 4 * (v 2 * w 2)) : False := by
  set a : E4 := EuclideanSpace.single 1 1 with ha
  set b : E4 := EuclideanSpace.single 2 1 with hb
  have hC : ∀ u ∈ U, ContDiffAt ℝ ∞ S u := fun u hu => hS.contDiffAt (hU.mem_nhds hu)
  have hDD : ∀ u ∈ U, DifferentiableAt ℝ (fderiv ℝ S) u := fun u hu =>
    ((hC u hu).fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero
  have hsymm : ∀ u ∈ U, IsSymmSndFDerivAt ℝ S u := fun u hu =>
    (hC u hu).isSymmSndFDerivAt
      (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have hbij : ∀ u ∈ U, Function.Surjective (fderiv ℝ S u) := by
    intro u hu
    refine LinearMap.surjective_of_injective (f := (fderiv ℝ S u).toLinearMap) ?_
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h := hiso u hu v v
    rw [show fderiv ℝ S u v = 0 from hv] at h
    simp only [map_zero, real_inner_self_eq_norm_sq] at h
    have h2 : 0 ≤ u 1 ^ 4 * (v 2 * v 2) := mul_nonneg (by positivity) (mul_self_nonneg _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖v‖]))
  have hkill : ∀ u ∈ U, fderiv ℝ (fderiv ℝ S) u a a = 0 := by
    intro u hu
    have hd : ∀ v c, (∀ x : E4, ⟪a, v⟫ + x 1 ^ 4 * (a 2 * v 2) = c) → ∀ e,
        B (fderiv ℝ (fderiv ℝ S) u e a) (fderiv ℝ S u v) +
          B (fderiv ℝ S u a) (fderiv ℝ (fderiv ℝ S) u e v) = 0 := by
      intro v c hc e
      have h1 : ∀ p, HasFDerivAt (fun x => fderiv ℝ S x p) _ u := fun p =>
        (hDD u hu).hasFDerivAt.clm_apply (hasFDerivAt_const p u)
      have hF := (B.hasFDerivAt.comp u (h1 a)).clm_apply (h1 v)
      have hev : (fun x => B (fderiv ℝ S x a) (fderiv ℝ S x v)) =ᶠ[𝓝 u] fun _ => c :=
        eventually_of_mem (hU.mem_nhds hu) fun x hx => (hiso x hx a v).trans (hc x)
      have h0 := hF.unique ((hasFDerivAt_const c u).congr_of_eventuallyEq hev)
      have := congrArg (fun L : E4 →L[ℝ] ℝ => L e) h0
      simpa [add_comm] using this
    have hperp : ∀ v, B (fderiv ℝ (fderiv ℝ S) u a a) (fderiv ℝ S u v) = 0 := by
      intro v
      have h1 := hd v (v 1) (fun x => by simp [ha, EuclideanSpace.inner_single_left]) a
      have h2 := hd a 1 (fun x => by simp [ha]) v
      obtain ⟨p, hp⟩ : ∃ p, fderiv ℝ (fderiv ℝ S) u v a = fderiv ℝ S u p :=
        ⟨_, ((hbij u hu) _).choose_spec.symm⟩
      have hc : B (fderiv ℝ S u p) (fderiv ℝ S u a) = B (fderiv ℝ S u a) (fderiv ℝ S u p) := by
        rw [hiso u hu, hiso u hu, real_inner_comm, mul_comm (p 2)]
      rw [(hsymm u hu) a v, hp] at h1
      rw [hp, hc] at h2
      linarith
    obtain ⟨p, hp⟩ := hbij u hu (fderiv ℝ (fderiv ℝ S) u a a)
    have h := hperp p
    rw [← hp, hiso u hu, real_inner_self_eq_norm_sq] at h
    have h2 : 0 ≤ u 1 ^ 4 * (p 2 * p 2) := mul_nonneg (by positivity) (mul_self_nonneg _)
    rw [← hp, show p = 0 from norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg ‖p‖])), map_zero]
  obtain ⟨u₀, hu₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU u₀ hu₀
  have hna : ‖a‖ = 1 := by simp [ha]
  -- the lines along `p₁` go to straight lines
  have hline : ∀ u ∈ Metric.ball u₀ (r / 2), ∀ t ∈ Ioo (-(r / 2)) (r / 2),
      u + t • a ∈ U ∧ S (u + t • a) = S u + t • fderiv ℝ S u a := by
    intro u hu
    have hin : ∀ t ∈ Ioo (-(r / 2)) (r / 2), u + t • a ∈ U := fun t ht => hball <| by
      rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
      calc ‖u + t • a - u₀‖ = ‖(u - u₀) + t • a‖ := by rw [add_sub_right_comm]
        _ ≤ ‖u - u₀‖ + ‖t • a‖ := norm_add_le _ _
        _ < r := by
          rw [norm_smul, hna, mul_one, Real.norm_eq_abs]
          linarith [abs_lt.2 ⟨ht.1, ht.2⟩]
    have hl : ∀ t, HasDerivAt (fun t : ℝ => u + t • a) a t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const a).const_add u
    have h0 : (0 : ℝ) ∈ Ioo (-(r / 2)) (r / 2) := ⟨by linarith, by linarith⟩
    have hv : ∀ t ∈ Ioo (-(r / 2)) (r / 2),
        fderiv ℝ S (u + t • a) a = fderiv ℝ S u a := by
      intro t ht
      have hd : ∀ s ∈ Ioo (-(r / 2)) (r / 2),
          HasDerivAt (fun s => fderiv ℝ S (u + s • a) a) 0 s := fun s hs => by
        have h := (((hDD _ (hin s hs)).hasFDerivAt.clm_apply
          (hasFDerivAt_const a _)).comp_hasDerivAt s (hl s))
        refine h.congr_deriv ?_
        simp [hkill _ (hin s hs)]
      have := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
        (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (hd s hs).deriv) ht h0
      simpa using this
    intro t ht
    refine ⟨hin t ht, ?_⟩
    have hd : ∀ s ∈ Ioo (-(r / 2)) (r / 2),
        HasDerivAt (fun s => S (u + s • a) - s • fderiv ℝ S u a) 0 s := fun s hs => by
      have h := ((hC _ (hin s hs)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hl s)
      rw [hv s hs] at h
      refine (h.sub ((hasDerivAt_id s).smul_const (fderiv ℝ S u a))).congr_deriv ?_
      simp
    have := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv) ht h0
    simpa [sub_eq_iff_eq_add] using this
  -- so the squared length of the image of `∂₂` is quadratic along them
  have hb' : ∀ t ∈ Ioo (-(r / 2)) (r / 2), fderiv ℝ S (u₀ + t • a) b =
      fderiv ℝ S u₀ b + t • fderiv ℝ (fderiv ℝ S) u₀ b a := by
    intro t ht
    have hev : (fun u => S (u + t • a)) =ᶠ[𝓝 u₀] fun u => S u + t • fderiv ℝ S u a :=
      eventually_of_mem (Metric.ball_mem_nhds u₀ (half_pos hr)) fun u hu => (hline u hu t ht).2
    have h1 : HasFDerivAt (fun u => S (u + t • a)) (fderiv ℝ S (u₀ + t • a)) u₀ := by
      have := ((hC _ ((hline u₀ (Metric.mem_ball_self (half_pos hr)) t ht).1)).differentiableAt
        (by simp)).hasFDerivAt.comp u₀ ((hasFDerivAt_id u₀).add_const (t • a))
      simpa [Function.comp_def] using this
    have h2 := ((hC u₀ hu₀).differentiableAt (by simp)).hasFDerivAt.add
      (((hDD u₀ hu₀).hasFDerivAt.clm_apply (hasFDerivAt_const a u₀)).const_smul t)
    have := congrArg (fun L : E4 →L[ℝ] E4 => L b)
      (h1.unique (h2.congr_of_eventuallyEq hev))
    simpa using this
  set P := fderiv ℝ S u₀ b
  set Q := fderiv ℝ (fderiv ℝ S) u₀ b a
  set s : ℝ := r / 8 with hs
  have hq : ∀ t ∈ Ioo (-(r / 2)) (r / 2),
      B P P + t * (B P Q + B Q P) + t ^ 2 * B Q Q = 1 + (u₀ 1 + t) ^ 4 := by
    intro t ht
    have h := hiso _ (hline u₀ (Metric.mem_ball_self (half_pos hr)) t ht).1 b b
    rw [hb' t ht] at h
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at h
    simp [ha, hb] at h
    linear_combination h
  have e0 := hq 0 ⟨by linarith, by linarith⟩
  have e1 := hq s ⟨by linarith, by linarith⟩
  have e2 := hq (-s) ⟨by linarith, by linarith⟩
  have e3 := hq (2 * s) ⟨by linarith, by linarith⟩
  have e4 := hq (-(2 * s)) ⟨by linarith, by linarith⟩
  have hs4 : 24 * s ^ 4 = 0 := by linear_combination 4 * e1 + 4 * e2 - 6 * e0 - e3 - e4
  have : 0 < s ^ 4 := by positivity
  linarith

/-- A point with vanishing normal coordinate lies on the boundary. -/
theorem mem_boundary_of_zero {x : EuclideanHalfSpace 4} (h : x.1 0 = 0) :
    x ∈ (𝓡∂ 4).boundary (EuclideanHalfSpace 4) := by
  change (𝓡∂ 4).IsBoundaryPoint x
  rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt, OpenPartialHomeomorph.extend]
  simp only [chartAt_self_eq, mfld_simps]
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  exact h.symm

/-- **The curved metric has constant coefficients in no chart.** -/
theorem not_constant_gram (r : (Fin 4 → ℝ) ≃L[ℝ] E4)
    {ψ : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (EuclideanHalfSpace 4))
    (hne : ψ.source.Nonempty) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ¬ ∀ z ∈ r ⁻¹' (ψ.extend (𝓡∂ 4)).target, ∀ μ ν : Fin 4,
      curvedMetric.inner ((ψ.extend (𝓡∂ 4)).symm (r z))
        (mfderivWithin 𝓘(ℝ, Fin 4 → ℝ) (𝓡∂ 4) ((ψ.extend (𝓡∂ 4)).symm ∘ r)
          (r ⁻¹' (ψ.extend (𝓡∂ 4)).target) z (Pi.single μ (1 : ℝ) : Fin 4 → ℝ))
        (mfderivWithin 𝓘(ℝ, Fin 4 → ℝ) (𝓡∂ 4) ((ψ.extend (𝓡∂ 4)).symm ∘ r)
          (r ⁻¹' (ψ.extend (𝓡∂ 4)).target) z (Pi.single ν (1 : ℝ) : Fin 4 → ℝ)) = M μ ν := by
  intro hM
  set D : Set (Fin 4 → ℝ) := r ⁻¹' (ψ.extend (𝓡∂ 4)).target
  set U : Set E4 := {u | 0 < u 0} ∩ (𝓡∂ 4).symm ⁻¹' ψ.source with hUdef
  set S : E4 → E4 := ψ.extend (𝓡∂ 4) ∘ (𝓡∂ 4).symm with hSdef
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 4)).continuous).inter
      (ψ.open_source.preimage (𝓡∂ 4).continuous_symm)
  have hrange : ∀ u ∈ U, u ∈ range (𝓡∂ 4) := fun u hu => by
    rw [range_modelWithCornersEuclideanHalfSpace]; exact le_of_lt (show 0 < u 0 from hu.1)
  have hUne : U.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    have hx' : (𝓡∂ 4) x ∈ (𝓡∂ 4).symm ⁻¹' ψ.source := by
      rw [mem_preimage, (𝓡∂ 4).left_inv]; exact hx
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1
      (ψ.open_source.preimage (𝓡∂ 4).continuous_symm) _ hx'
    refine ⟨(𝓡∂ 4) x + (ε / 2) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ), ?_, hsub ?_⟩
    · simpa using add_pos_of_nonneg_of_pos (show 0 ≤ x.1 0 from x.2) (half_pos hε)
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      simpa [abs_of_pos hε] using half_lt_self hε
  have hSs : ContDiffOn ℝ ∞ S U := by
    refine contMDiffOn_iff_contDiffOn.1 ((ψ.contMDiffOn_extend hψ).comp ?_ fun u hu => hu.2)
    exact (𝓡∂ 4).contMDiffOn_symm.mono fun u hu => hrange u hu
  set R : (Fin 4 → ℝ) → E4 := (𝓡∂ 4) ∘ (ψ.extend (𝓡∂ 4)).symm ∘ r with hRdef
  refine false_of_isometry_to_constant hU hUne hSs
    (B := ∑ μ, ∑ ν, M μ ν •
      ((((ContinuousLinearMap.proj μ : (Fin 4 → ℝ) →L[ℝ] ℝ).comp
        (r.symm : E4 →L[ℝ] Fin 4 → ℝ)).smulRight
        ((ContinuousLinearMap.proj ν : (Fin 4 → ℝ) →L[ℝ] ℝ).comp
          (r.symm : E4 →L[ℝ] Fin 4 → ℝ))))) fun u hu v w => ?_
  set z := r.symm (S u) with hz
  have hsrc : (𝓡∂ 4).symm u ∈ (ψ.extend (𝓡∂ 4)).source := by rw [ψ.extend_source]; exact hu.2
  have hzD : z ∈ D := by
    simp only [D, hz, mem_preimage, r.apply_symm_apply]
    exact (ψ.extend (𝓡∂ 4)).map_source hsrc
  have hback : ∀ u' ∈ U, R (r.symm (S u')) = u' := fun u' hu' => by
    simp only [hRdef, hSdef, Function.comp_apply, r.apply_symm_apply]
    rw [ψ.extend_left_inv hu'.2]
    exact (𝓡∂ 4).right_inv (hrange u' hu')
  have hPd : MDifferentiableWithinAt 𝓘(ℝ, Fin 4 → ℝ) (𝓡∂ 4)
      ((ψ.extend (𝓡∂ 4)).symm ∘ r) D z := by
    refine (((contMDiffOn_extend_symm hψ).comp r.contDiff.contMDiff.contMDiffOn
      fun y hy => ?_) z hzD).mdifferentiableWithinAt (by simp)
    simp only [D, mem_preimage, ψ.extend_target'] at hy
    exact hy
  have hRd : DifferentiableWithinAt ℝ R D z :=
    (((𝓡∂ 4).contMDiff (n := 1)).mdifferentiableAt one_ne_zero
      |>.comp_mdifferentiableWithinAt z hPd).differentiableWithinAt
  have hT : HasFDerivAt (r.symm ∘ S) ((r.symm : E4 →L[ℝ] Fin 4 → ℝ).comp (fderiv ℝ S u)) u :=
    r.symm.hasFDerivAt.comp u
      ((hSs.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hmaps : ∀ᶠ u' in 𝓝 u, (r.symm ∘ S) u' ∈ D := eventually_of_mem (hU.mem_nhds hu)
    fun u' hu' => by
      simp only [D, Function.comp_apply, mem_preimage, r.apply_symm_apply]
      exact (ψ.extend (𝓡∂ 4)).map_source (by rw [ψ.extend_source]; exact hu'.2)
  have hid : ∀ p, fderivWithin ℝ R D z (r.symm (fderiv ℝ S u p)) = p := fun p => by
    have h1 : HasFDerivWithinAt R (fderivWithin ℝ R D z) D ((r.symm ∘ S) u) :=
      hRd.hasFDerivWithinAt
    have h2 := h1.comp_hasFDerivAt u hT hmaps
    have h3 := h2.unique ((hasFDerivAt_id u).congr_of_eventuallyEq
      (eventually_of_mem (hU.mem_nhds hu) hback))
    exact congrArg (fun L : E4 →L[ℝ] E4 => L p) h3
  have hframe : ∀ c : Fin 4 → ℝ,
      (mfderivWithin 𝓘(ℝ, Fin 4 → ℝ) (𝓡∂ 4) ((ψ.extend (𝓡∂ 4)).symm ∘ r) D z c : E4) =
        fderivWithin ℝ R D z c := fun c => by
    rw [hPd.mfderivWithin]
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    rfl
  have hp : ∀ p, p = ∑ μ, r.symm (fderiv ℝ S u p) μ •
      fderivWithin ℝ R D z (Pi.single μ 1) := fun p => by
    conv_lhs => rw [← hid p, pi_eq_sum_univ' (r.symm (fderiv ℝ S u p))]
    simp only [map_sum, map_smul]
  have hx : (ψ.extend (𝓡∂ 4)).symm (r z) = (𝓡∂ 4).symm u := by
    rw [hz, r.apply_symm_apply]
    exact ψ.extend_left_inv hu.2
  have hxu : ((𝓡∂ 4).symm u).1 = u := (𝓡∂ 4).right_inv (hrange u hu)
  let G : E4 →L[ℝ] E4 →L[ℝ] ℝ := curvedMetric.inner ((𝓡∂ 4).symm u)
  have hG : ∀ μ ν, G (fderivWithin ℝ R D z (Pi.single μ 1))
      (fderivWithin ℝ R D z (Pi.single ν 1)) = M μ ν := fun μ ν => by
    have h := hM z hzD μ ν
    rw [hx] at h
    rw [← hframe, ← hframe]
    exact h
  have hval : ⟪v, w⟫ + u 1 ^ 4 * (v 2 * w 2) = G v w := by
    rw [show G v w = curvedMetric.inner ((𝓡∂ 4).symm u) v w from rfl, curvedMetric_inner, hxu]
  rw [hval]
  conv_rhs => rw [hp v, hp w]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, hG,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.proj_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => by ring

end FurtherTheory.CurvedHalfSpace

end
