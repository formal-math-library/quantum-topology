/-
Short arcs on a Riemann surface of genus one.
-/
import Canon.Lemmas.FurtherTheory.GenusOne.RegularPart
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Short arcs in genus one

The segment from `0` to a small number `ε` in a coordinate of the plane has an image on the surface.
Along such arcs the Bergman kernel is continuous, up to its double pole.

## Main definitions

* `FurtherTheory.GenusOne.arc`: the arc.

## Main results

* `FurtherTheory.GenusOne.formAlong_arc`: a form along an arc.
* `FurtherTheory.GenusOne.eventually_exists_regularPart`: the Bergman kernel along an arc.
* `FurtherTheory.GenusOne.eventually_exists_eq`: the Bergman kernel along two arcs.
-/

noncomputable section

open Filter Set Metric TopologicalRecursion StableMappingClass.Moduli PeriodPair
open scoped Topology Manifold ContDiff

namespace FurtherTheory.GenusOne

/-- A smooth bounded function that is the identity near `[0, 1]`. -/
def cutoff (t : ℝ) : ℝ :=
  t * (⟨2, 3, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) t

/-- It is smooth. -/
theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  contDiff_id.mul (ContDiffBump.contDiff _)

/-- It is bounded. -/
theorem abs_cutoff_le (t : ℝ) : |cutoff t| ≤ 3 := by
  rw [cutoff]
  set f : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  rcases le_or_gt 3 |t| with h | h
  · rw [f.zero_of_le_dist (by simpa [f] using h), mul_zero, abs_zero]
    norm_num
  · rw [abs_mul, abs_of_nonneg f.nonneg]
    nlinarith [f.le_one (x := t), f.nonneg (x := t), abs_nonneg t]

/-- It is the identity near `[0, 1]`. -/
theorem cutoff_eventuallyEq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : cutoff =ᶠ[𝓝 t] id := by
  have h : t ∈ ball (0 : ℝ) 2 := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg ht.1]
    linarith [ht.2]
  filter_upwards [isOpen_ball.mem_nhds h] with s hs
  rw [cutoff, ContDiffBump.one_of_mem_closedBall _ (ball_subset_closedBall hs), mul_one, id]

/-- On `[0, 1]` it is the identity. -/
theorem cutoff_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : cutoff t = t :=
  (cutoff_eventuallyEq ht).self_of_nhds

/-- What holds near `0` holds on all short segments. -/
theorem eventually_forall_cutoff {P : ℂ → Prop} (hP : ∀ᶠ u in 𝓝 0, P u) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ t, P (ε * cutoff t) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 hP
  filter_upwards [ball_mem_nhds (0 : ℂ) (div_pos hr four_pos)] with ε hε t
  refine h _ ?_
  rw [mem_ball_zero_iff] at hε ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [abs_cutoff_le t, norm_nonneg ε]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {τ : ℂ} {p : ℂ → X} {φ ψ : ℂ → ℂ}

/-- The image of the segment from `0` to `ε`, prolonged smoothly. -/
def arc (p : ℂ → X) (φ : ℂ → ℂ) (ε : ℂ) (t : ℝ) : X :=
  p (φ (ε * cutoff t))

variable [RiemannSurface X]

/-- Short arcs are smooth. -/
theorem eventually_contMDiff_arc (h : IsTorusMap τ p) (hφ : AnalyticAt ℂ φ 0) :
    ∀ᶠ ε in 𝓝 0, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (arc p φ ε) := by
  filter_upwards [eventually_forall_cutoff hφ.eventually_analyticAt] with ε hε
  refine contMDiff_comp h (c := fun t : ℝ => φ (ε * cutoff t))
    (contDiff_iff_contDiffAt.2 fun t => ?_)
  exact ((hε t).contDiffAt.restrict_scalars ℝ).comp t
    (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_cutoff).contDiffAt)

/-- A form along an arc. -/
theorem formAlong_arc (h : IsTorusMap τ p) (η : X → ℂ) {ε : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hφ : AnalyticAt ℂ φ (ε * t)) : formAlong η (arc p φ ε) t =
      η (p (φ (ε * t))) * speed p (φ (ε * t)) * deriv φ (ε * t) * ε := by
  have h1 : HasDerivAt (fun t : ℝ => ε * (cutoff t : ℂ)) ε t := by
    simpa using ((hasDerivAt_id t).congr_of_eventuallyEq
      (cutoff_eventuallyEq ht)).ofReal_comp.const_mul ε
  have h2 : HasDerivAt (fun t : ℝ => φ (ε * cutoff t)) (deriv φ (ε * t) * ε) t :=
    HasDerivAt.comp (h₂ := φ) t
      (by rw [cutoff_of_mem ht]; exact hφ.differentiableAt.hasDerivAt) h1
  rw [show arc p φ ε = p ∘ fun t : ℝ => φ (ε * cutoff t) from rfl, formAlong_comp h η h2,
    cutoff_of_mem ht]
  ring

/-- Along short arcs a holomorphic form is continuous. -/
theorem eventually_continuousOn_formAlong_arc (h : IsTorusMap τ p) (hφ : AnalyticAt ℂ φ 0)
    {η : X → ℂ} (hη : IsHolomorphicForm η) :
    ∀ᶠ ε in 𝓝 0, ContinuousOn (formAlong η (arc p φ ε)) (Icc 0 1) := by
  filter_upwards [eventually_forall_cutoff hφ.eventually_analyticAt] with ε hε
  have hε' : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ φ (ε * t) := fun t ht => cutoff_of_mem ht ▸ hε t
  refine ContinuousOn.congr (f := fun t : ℝ => η (p (φ (ε * t))) * speed p (φ (ε * t)) *
    deriv φ (ε * t) * ε) (fun t ht => ?_) fun t ht => formAlong_arc h η ht (hε' t ht)
  have h1 : AnalyticAt ℂ (fun u => η (p (φ u)) * speed p (φ u) * deriv φ u) (ε * t) :=
    ((analyticAt_mul_speed h (hη (p (φ (ε * t))))).comp (f := φ) (hε' t ht)).fun_mul
      (hε' t ht).deriv
  exact ((h1.continuousAt.comp (f := fun t : ℝ => ε * (t : ℂ)) (by fun_prop)).mul
    continuousAt_const).continuousWithinAt

/-- A continuous function along a segment is the restriction of one on the line. -/
theorem exists_continuous_segment {F : ℂ → ℂ → ℂ} {s : Set ℂ} {ε : ℂ}
    (hF : ContinuousOn (Function.uncurry F) (s ×ˢ s)) (hε : ∀ t ∈ Icc (0 : ℝ) 1, ε * t ∈ s) :
    ∃ R : ℝ → ℝ → ℂ, Continuous (Function.uncurry R) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, R a b = ε ^ 2 * F (ε * b) (ε * a) := by
  let q : ℝ → ℝ := fun t => projIcc 0 1 zero_le_one t
  have hq : Continuous q := continuous_subtype_val.comp continuous_projIcc
  have h1 : Continuous fun x : ℝ × ℝ => F (ε * q x.2) (ε * q x.1) :=
    hF.comp_continuous (f := fun x : ℝ × ℝ => (ε * (q x.2 : ℂ), ε * (q x.1 : ℂ))) (by fun_prop)
      fun x => ⟨hε _ (projIcc 0 1 zero_le_one x.2).2, hε _ (projIcc 0 1 zero_le_one x.1).2⟩
  refine ⟨fun a b => ε ^ 2 * F (ε * q b) (ε * q a), continuous_const.fun_mul h1,
    fun a ha b hb => ?_⟩
  simp only [q, projIcc_of_mem zero_le_one ha, projIcc_of_mem zero_le_one hb]

variable {K : X → X → ℂ} {L : PeriodPair} {C : ℂ}

/-- The Bergman kernel along two arcs. -/
theorem formAlong_bergman (h : IsTorusMap τ p)
    (hK : ∀ z w, p z ≠ p w → K (p w) (p z) * speed p z * speed p w = ℘[L] (z - w) + C)
    {ε : ℂ} {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hφ : AnalyticAt ℂ φ (ε * a)) (hψ : AnalyticAt ℂ ψ (ε * b))
    (hne : p (ψ (ε * b)) ≠ p (φ (ε * a))) :
    formAlong (fun q => formAlong (K q) (arc p ψ ε) b) (arc p φ ε) a =
      ε ^ 2 * ((℘[L] (ψ (ε * b) - φ (ε * a)) + C) * deriv ψ (ε * b) * deriv φ (ε * a)) := by
  rw [formAlong_arc h _ ha hφ, formAlong_arc h _ hb hψ, ← hK _ _ hne]
  ring

/-- Along a short arc the Bergman kernel is continuous, up to its double pole. -/
theorem eventually_exists_regularPart (h : IsTorusMap τ p)
    (hL : ∀ z w, p z = p w ↔ w - z ∈ L.lattice)
    (hK : ∀ z w, p z ≠ p w → K (p w) (p z) * speed p z * speed p w = ℘[L] (z - w) + C)
    (hφ : AnalyticAt ℂ φ 0) (h0 : deriv φ 0 ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] 0, ∃ R : ℝ → ℝ → ℂ, Continuous (Function.uncurry R) ∧
      ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1, a ≠ b →
        formAlong (fun q => formAlong (K q) (arc p φ ε) b) (arc p φ ε) a =
          (1 / (a - b) ^ 2 : ℝ) + R a b := by
  obtain ⟨r, hr, E, hE, hE'⟩ := exists_continuousOn_sub L C hφ h0
  filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_forall_cutoff
    (hφ.eventually_analyticAt.and (ball_mem_nhds 0 hr))), self_mem_nhdsWithin]
    with ε hε (hε0 : ε ≠ 0)
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ φ (ε * t) ∧ ε * t ∈ ball (0 : ℂ) r := fun t ht =>
    cutoff_of_mem ht ▸ hε t
  obtain ⟨R, hR, hRE⟩ := exists_continuous_segment hE fun t ht => (hI t ht).2
  refine ⟨R, hR, fun a ha b hb hab => ?_⟩
  replace ha := Ioc_subset_Icc_self ha
  replace hb := Ioc_subset_Icc_self hb
  obtain ⟨h1, h2⟩ := hE' _ (hI b hb).2 _ (hI a ha).2 fun h3 =>
    hab (by exact_mod_cast (mul_left_cancel₀ hε0 h3).symm)
  rw [formAlong_bergman h hK ha hb (hI a ha).1 (hI b hb).1 fun h3 => h1 ((hL _ _).1 h3.symm), h2,
    hRE a ha b hb, ← mul_sub]
  have h3 : (a - b : ℂ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab)
  push_cast
  rw [← neg_sub (a : ℂ)]
  field_simp

/-- Along two short arcs with different starting points the Bergman kernel is continuous. -/
theorem eventually_exists_eq (h : IsTorusMap τ p) (hL : ∀ z w, p z = p w ↔ w - z ∈ L.lattice)
    (hK : ∀ z w, p z ≠ p w → K (p w) (p z) * speed p z * speed p w = ℘[L] (z - w) + C)
    (hφ : AnalyticAt ℂ φ 0) (hψ : AnalyticAt ℂ ψ 0) (hne : p (ψ 0) ≠ p (φ 0)) :
    ∀ᶠ ε in 𝓝 0, ∃ M : ℝ → ℝ → ℂ, Continuous (Function.uncurry M) ∧
      ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1,
        formAlong (fun q => formAlong (K q) (arc p ψ ε) b) (arc p φ ε) a = M a b := by
  have h1 : ∀ᶠ x in 𝓝 (0 : ℂ) ×ˢ 𝓝 (0 : ℂ), ψ x.1 - φ x.2 ∉ L.lattice := by
    rw [← nhds_prod_eq]
    have hc : ContinuousAt (fun x : ℂ × ℂ => ψ x.1 - φ x.2) (0, 0) :=
      (hψ.continuousAt.comp (f := Prod.fst) continuousAt_fst).sub
        (hφ.continuousAt.comp (f := Prod.snd) continuousAt_snd)
    exact hc.preimage_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds fun hm =>
      hne ((hL _ _).2 hm).symm)
  obtain ⟨s, hs, hss⟩ := mem_prod_self_iff.1
    (h1.and (hψ.eventually_analyticAt.prod_mk hφ.eventually_analyticAt))
  filter_upwards [eventually_forall_cutoff (P := (· ∈ s)) hs] with ε hε
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, ε * t ∈ s := fun t ht => cutoff_of_mem ht ▸ hε t
  obtain ⟨M, hM, hME⟩ := exists_continuous_segment
    (F := fun u w => (℘[L] (ψ u - φ w) + C) * deriv ψ u * deriv φ w) (fun x hx =>
      (continuousAt_sub L C (hss hx).2.1 (hss hx).2.2 (hss hx).1).continuousWithinAt) hI
  refine ⟨M, hM, fun a ha b hb => ?_⟩
  replace ha := Ioc_subset_Icc_self ha
  replace hb := Ioc_subset_Icc_self hb
  obtain ⟨h2, h3, h4⟩ := hss (mk_mem_prod (hI b hb) (hI a ha))
  rw [formAlong_bergman h hK ha hb h4 h3 fun h5 => h2 ((hL _ _).1 h5.symm), hME a ha b hb]

end FurtherTheory.GenusOne

end
