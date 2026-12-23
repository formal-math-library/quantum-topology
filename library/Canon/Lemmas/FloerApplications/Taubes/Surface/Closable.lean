/-
Uniform limits of test functions on a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.Vanishing

/-!
# Limits of test functions

The fields on a punctured surface are the uniform limits of test functions whose images under the
operator `f ↦ df(X) + i df(iX)` converge uniformly.  The limit of the images is determined by the
limit of the functions, and a field that solves an equation with a smooth right-hand side is smooth.

## Main results

* `FarFloer.Taubes.injective_incl`: a field is determined by its function.
* `FarFloer.Taubes.isVanishing_of_mem_fields`: fields with smooth right-hand sides are smooth.
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {f g : v.Domain → ℂ} {p z : v.Domain} {Ψ : ℂ → v.Domain} {b : ℂ → ℂ}
  {Ω : Set ℂ}

/-- The operator in a coordinate, as a Cauchy-Riemann operator on the plane. -/
private theorem IsCoordinate.cylinderOperator_eq [T1Space v.Domain] (h : IsCoordinate v X Ψ b Ω)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) {s t : ℝ} (hζ : ↑s + ↑t * I ∈ Ω) :
    cylinderOperator (fun _ _ => 0) (fun s t => f (Ψ (s + t * I))) s t =
      b (s + t * I) * surfaceOperator v X 0 f (Ψ (s + t * I)) := by
  have h1 := ((h.contDiffOn_comp hf).contDiffAt (h.isOpen.mem_nhds hζ)).differentiableAt (by simp)
  have h2 : HasDerivAt (fun s : ℝ => (s + t * I : ℂ)) 1 s :=
    (hasDerivAt_id s).ofReal_comp.add_const _
  have h3 : HasDerivAt (fun t : ℝ => (s + t * I : ℂ)) I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (s : ℂ)
  have h4 := (h1.hasFDerivAt.comp_hasDerivAt s h2).deriv
  have h5 := (h1.hasFDerivAt.comp_hasDerivAt t h3).deriv
  have h6 := h.operator_eq (T := 0) hζ (mdifferentiableAt_of_contMDiffOn hf (h.mem_interior hζ))
  simp only [Function.comp_def] at h4 h5 h6
  rw [cylinderOperator, h4, h5, h6]
  simp

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  (hX : IsSurfaceField v σ l X)

/-- A field is the limit of a sequence of test functions. -/
theorem exists_seq_of_mem_fields {w : Bounded v.Domain × Bounded v.Domain}
    (hw : w ∈ (testSpace hX).fields) : ∃ f : ℕ → v.Domain → ℂ, (∀ n, f n ∈ surfaceTests v) ∧
      TendstoUniformly f (fun z => w.1 z) atTop ∧
        TendstoUniformly (fun n => surfaceOperator v X 0 (f n)) (fun z => w.2 z) atTop := by
  obtain ⟨x, hx, hxw⟩ := mem_closure_iff_seq_limit.1 hw
  choose f hf using hx
  obtain rfl : (fun n => (testSpace hX).graph (f n)) = x := funext hf
  exact ⟨fun n => f n, fun n => (f n).2,
    BoundedMap.tendsto_iff.1 ((continuous_fst.tendsto w).comp hxw),
    BoundedMap.tendsto_iff.1 ((continuous_snd.tendsto w).comp hxw)⟩

/-- **A field is determined by its function.** -/
theorem injective_incl : Function.Injective (testSpace hX).incl := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  obtain ⟨f, h1, h2, h3⟩ := exists_seq_of_mem_fields hX w.2
  have h4 (z : v.Domain) : w.1.1 z = 0 := congrArg (fun g : (testSpace hX).values => g.1 z) hw
  have key (z : v.Domain) : w.1.2 z = 0 := by
    by_cases hz : z ∈ v.punctures
    · refine tendsto_nhds_unique (h3.tendsto_at z) ?_
      simp only [surfaceOperator_of_mem_punctures hz, tendsto_const_nhds]
    obtain ⟨Ψ, b, Ω, hΨ, ζ, hζ, rfl⟩ := exists_isCoordinate hX hz
    have h5 : ∀ᶠ w in 𝓝 ζ, w ∈ Ω ∧ ‖b w‖ < ‖b ζ‖ + 1 :=
      (hΨ.isOpen.eventually_mem hζ).and ((hΨ.contDiffOn.contDiffAt
        (hΨ.isOpen.mem_nhds hζ)).continuousAt.norm.eventually_lt_const (lt_add_one _))
    obtain ⟨r, hr, h6⟩ := Metric.eventually_nhds_iff_ball.1 h5
    have he : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1 + q.2 * I : ℂ) :=
      (ofRealCLM.contDiff.comp contDiff_fst).add
        ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
    have h7 := cylinderOperator_eq_of_tendstoUniformlyOn
      (Metric.isOpen_ball.preimage he.continuous : IsOpen {q : ℝ × ℝ |
        (q.1 + q.2 * I : ℂ) ∈ Metric.ball ζ r}) (S := fun _ _ => 0) contDiffOn_const
      (f := fun n s t => f n (Ψ (s + t * I))) (fun n => (hΨ.contDiffOn_comp (h1 n).1).comp
        he.contDiffOn fun q hq => (h6 _ hq).1) (g := fun _ _ => 0)
      (h := fun s t => b (s + t * I) * w.1.2 (Ψ (s + t * I))) ?_ ?_ contDiffOn_const (ζ.re, ζ.im)
      (by simpa using hr)
    · dsimp only at h7
      rw [re_add_im, cylinderOperator] at h7
      exact (mul_eq_zero.1 (h7.symm.trans (by simp))).resolve_left (hΨ.ne_zero hζ)
    · refine ((h2.comp fun q : ℝ × ℝ => Ψ (q.1 + q.2 * I)).tendstoUniformlyOn (s := _)).congr_right
        fun q _ => h4 _
    · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      have h8 : 0 < ‖b ζ‖ + 1 := by positivity
      filter_upwards [Metric.tendstoUniformly_iff.1 h3 (ε / (‖b ζ‖ + 1)) (by positivity)]
        with n hn q hq
      obtain ⟨hq1, hq2⟩ := h6 _ hq
      have h9 := hn (Ψ (q.1 + q.2 * I))
      rw [hΨ.cylinderOperator_eq (h1 n).1 hq1, dist_eq_norm, ← mul_sub, norm_mul]
      rw [dist_eq_norm, lt_div_iff₀ h8, mul_comm] at h9
      exact (mul_le_mul_of_nonneg_right hq2.le (norm_nonneg _)).trans_lt h9
  exact Subtype.ext (Prod.ext (BoundedMap.ext h4) (BoundedMap.ext key))

omit [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- The part of order zero of the operator. -/
theorem surfaceOperator_eq_add (T : v.Domain → ℂ →L[ℝ] ℂ) (hz : z ∈ v.interior) :
    surfaceOperator v X T f z = surfaceOperator v X 0 f z + T z (f z) := by
  have hz' : z ∉ v.punctures := hz
  simp [surfaceOperator, if_neg hz']

/-- **Fields with smooth right-hand sides are smooth.** -/
theorem isVanishing_of_mem_fields {w : Bounded v.Domain × Bounded v.Domain}
    (hw : w ∈ (testSpace hX).fields) {T : v.Domain → ℂ →L[ℝ] ℂ}
    (hT : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ T v.interior)
    (hb : ∃ C, ∀ z ∈ v.interior, ‖T z‖ ≤ C) {h : v.Domain → ℂ}
    (hh : ∀ z ∈ v.interior, w.2 z + T z (w.1 z) = h z)
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h v.interior) :
    IsVanishing (fun z => w.1 z) ∧
      ∀ z ∈ v.interior, surfaceOperator v X T (fun z => w.1 z) z = h z := by
  obtain ⟨f, h1, h2, h3⟩ := exists_seq_of_mem_fields hX hw
  obtain ⟨C, hC⟩ := hb
  have h4 := contMDiffOn_of_tendstoUniformlyOn (fun _ => exists_isCoordinate hX) hT
    (fun n => (h1 n).1) h2.tendstoUniformlyOn (h := h) ?_ hs
  · refine ⟨⟨h2.continuous (.of_forall fun n => continuous_of_mem_surfaceTests (h1 n)),
      fun p hp => tendsto_nhds_unique (h2.tendsto_at p) ?_, h4.1⟩, h4.2⟩
    simp only [((h1 _).2 p hp).eq_of_nhds, Pi.zero_apply, tendsto_const_nhds]
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    have h5 : 0 < |C| + 2 := by positivity
    filter_upwards [Metric.tendstoUniformly_iff.1 h3 (ε / (|C| + 2)) (by positivity),
      Metric.tendstoUniformly_iff.1 h2 (ε / (|C| + 2)) (by positivity)] with n h6 h7 z hz
    have h8 := (h6 z).le
    have h9 := (h7 z).le
    rw [dist_eq_norm] at h8 h9 ⊢
    have h10 := ((T z).le_of_opNorm_le ((hC z hz).trans (le_abs_self C)) (w.1 z - f n z)).trans
      (mul_le_mul_of_nonneg_left h9 (abs_nonneg C))
    have h11 : (|C| + 2) * (ε / (|C| + 2)) = ε := by field_simp
    have h12 : 0 < ε / (|C| + 2) := by positivity
    rw [surfaceOperator_eq_add T hz, ← hh z hz, add_sub_add_comm, ← map_sub]
    refine (norm_add_le _ _).trans_lt ?_
    nlinarith

end FarFloer.Taubes
