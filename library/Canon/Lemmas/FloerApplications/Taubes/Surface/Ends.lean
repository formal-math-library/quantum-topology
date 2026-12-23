/-
Functions on the ends of a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.EndDecay
import Canon.Lemmas.FloerApplications.Taubes.Surface.Coordinates
import Canon.Lemmas.FloerApplications.Taubes.Surface.Height
import Canon.Lemmas.FloerApplications.Taubes.Surface.Tests

/-!
# Ends of a punctured surface

Near a puncture a punctured surface is a half-cylinder with the coordinate `x + i t`, where the
puncture lies at `x = ∞`.  For a positive end this is the coordinate of the end, for a negative one
it is its opposite.  Functions on the surface are fields on the half-cylinder, and the operator
`f ↦ df(X) + i df(iX) + T f` becomes `∂ₓ + i ∂ₜ + S` up to full turns.

## Main definitions

* `FarFloer.Taubes.halfCylinder v p s`: the half-cylinder at the puncture `p`.
* `FarFloer.Taubes.endPotential v l T p s`: the potential there.

## Main results

* `FarFloer.Taubes.eventually_nhdsNE_iff`: properties near a puncture.
* `FarFloer.Taubes.exists_cylinderOperator`: the operator on the half-cylinder.
* `FarFloer.Taubes.isBigO_exp_of_surfaceOperator`: **decay** of solutions.
-/

universe u

open Asymptotics Complex EmbeddedContact Filter Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {f : v.Domain → ℂ} {p z : v.Domain} {s : ℤˣ}

private theorem units_mul_self (s : ℤˣ) : ((s : ℤ) : ℝ) * (s : ℤ) = 1 := by
  rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]

variable (v p s) in
/-- The point with the coordinate `x + i t` on the half-cylinder at the puncture `p`. -/
def halfCylinder (x t : ℝ) : v.Domain := endMap v p s ((s : ℤ) * (x + t * I))

theorem halfCylinder_add_one (x t : ℝ) :
    halfCylinder v p s x (t + 1) = halfCylinder v p s x t := by
  have h : ((s : ℤ) : ℂ) * (x + (t + 1 : ℝ) * I) = (s : ℤ) * (x + t * I) + (s : ℤ) * I := by
    push_cast
    ring
  rw [halfCylinder, halfCylinder, h]
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using endMap_add_I v p 1 _
  · rw [← endMap_add_I v p (-1), add_assoc]
    simp

theorem tendsto_re_endCoordinate (p : v.Domain) (s : ℤˣ) :
    Tendsto (fun z => (s : ℤ) * (endCoordinate v p s z).re) (𝓝[≠] p) atTop := by
  have h1 : Tendsto (fun z => ‖chartAt ℂ p z - chartAt ℂ p p‖) (𝓝[≠] p) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 := (((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).sub_const
        (chartAt ℂ p p)).norm
      rw [sub_self, norm_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with z h h'
      exact norm_pos_iff.2 (sub_ne_zero.2 fun e =>
        h ((chartAt ℂ p).injOn h' (mem_chart_source ℂ p) e))
  refine ((Real.tendsto_log_nhdsGT_zero.comp h1).const_mul_atBot_of_neg
    (show -(2 * Real.pi)⁻¹ < 0 by simp [Real.pi_pos])).congr fun z => ?_
  rw [re_endCoordinate, Function.comp_apply]
  field_simp
  linear_combination Real.log ‖chartAt ℂ p z - chartAt ℂ p p‖ * units_mul_self s

/-- **Properties near a puncture** hold far out on the half-cylinder. -/
theorem eventually_nhdsNE_iff [T1Space v.Domain] {P : v.Domain → Prop} (s : ℤˣ) :
    (∀ᶠ z in 𝓝[≠] p, P z) ↔ ∃ R : ℝ, ∀ x > R, ∀ t, P (halfCylinder v p s x t) := by
  constructor
  · intro h
    obtain ⟨R, hR⟩ := exists_endMap s h
    exact ⟨R, fun x hx t => (hR _ (by simpa [← mul_assoc, units_mul_self] using hx)).2.2⟩
  · rintro ⟨R, hR⟩
    filter_upwards [(tendsto_re_endCoordinate p s).eventually_gt_atTop R, self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))]
      with z hz hzp hzs
    have h1 := hR _ hz ((s : ℤ) * (endCoordinate v p s z).im)
    have h2 : ((s : ℤ) : ℂ) * (((s : ℤ) * (endCoordinate v p s z).re : ℝ) +
        ((s : ℤ) * (endCoordinate v p s z).im : ℝ) * I) = endCoordinate v p s z := by
      apply Complex.ext <;> simp [← mul_assoc, units_mul_self]
    rwa [halfCylinder, h2, endMap_endCoordinate s hzs hzp] at h1

theorem norm_endTurn (k : ℤ) (z : v.Domain) : ‖endTurn v p s k z‖ = 1 := by
  rw [endTurn, ← norm_exp_ofReal_mul_I (2 * Real.pi * k * (endCoordinate v p s z).im)]
  push_cast
  rfl

variable (v p s) in
/-- The coordinate of the end on the half-cylinder. -/
theorem exists_endCoordinate_halfCylinder : ∃ R : ℝ, ∀ x > R, ∀ t, ∃ n : ℤ,
    endCoordinate v p s (halfCylinder v p s x t) = (s : ℤ) * (x + t * I) - n * I := by
  obtain ⟨R, hR⟩ := exists_endMap (p := p) (P := fun _ => True) s (.of_forall fun _ => trivial)
  exact ⟨R, fun x hx t => exists_endCoordinate_endMap
    (hR _ (by simpa [← mul_assoc, units_mul_self] using hx)).1⟩

/-- Exponential bounds near a puncture are exponential bounds on the half-cylinder. -/
theorem isBigO_exp_iff [T1Space v.Domain] {W : Type*} [NormedAddCommGroup W] {f : v.Domain → W}
    (a : ℝ) : (f =O[𝓝[≠] p] fun z => Real.exp (-a * (endCoordinate v p s z).re)) ↔
      ∃ C R : ℝ, ∀ x > R, ∀ t,
        ‖f (halfCylinder v p s x t)‖ ≤ C * Real.exp (-((s : ℤ) * a) * x) := by
  obtain ⟨R₀, hR₀⟩ := exists_endCoordinate_halfCylinder v p s
  have h (x : ℝ) (hx : x > R₀) (t : ℝ) :
      -a * (endCoordinate v p s (halfCylinder v p s x t)).re = -((s : ℤ) * a) * x := by
    obtain ⟨n, hn⟩ := hR₀ x hx t
    rw [hn]
    simp
    ring
  simp only [isBigO_iff, eventually_nhdsNE_iff s, Real.norm_eq_abs, Real.abs_exp]
  refine exists_congr fun C => ⟨fun ⟨R, hR⟩ => ⟨max R R₀, fun x hx t => ?_⟩,
    fun ⟨R, hR⟩ => ⟨max R R₀, fun x hx t => ?_⟩⟩
  · rw [← h x ((le_max_right _ _).trans_lt hx) t]
    exact hR x ((le_max_left _ _).trans_lt hx) t
  · rw [h x ((le_max_right _ _).trans_lt hx) t]
    exact hR x ((le_max_left _ _).trans_lt hx) t

/-- A real linear map after a change of sign. -/
private theorem deriv_add_I_mul_deriv {F : ℂ → ℂ} {x t : ℝ}
    (hF : DifferentiableAt ℝ F ((s : ℤ) * (x + t * I))) :
    deriv (fun x : ℝ => F ((s : ℤ) * (x + t * I))) x +
        I * deriv (fun t : ℝ => F ((s : ℤ) * (x + t * I))) t =
      (s : ℤ) * (fderiv ℝ F ((s : ℤ) * (x + t * I)) 1 +
        I * fderiv ℝ F ((s : ℤ) * (x + t * I)) I) := by
  have h1 : HasDerivAt (fun x : ℝ => ((s : ℤ) : ℂ) * (x + t * I)) (s : ℤ) x := by
    simpa using ((hasDerivAt_id x).ofReal_comp.add_const (t * I)).const_mul ((s : ℤ) : ℂ)
  have h2 : HasDerivAt (fun t : ℝ => ((s : ℤ) : ℂ) * (x + t * I)) ((s : ℤ) * I) t := by
    simpa using (((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (x : ℂ)).const_mul
      ((s : ℤ) : ℂ)
  have h3 (w : ℂ) : fderiv ℝ F ((s : ℤ) * (x + t * I)) ((s : ℤ) * w) =
      (s : ℤ) * fderiv ℝ F ((s : ℤ) * (x + t * I)) w := by
    have h := map_smul (fderiv ℝ F ((s : ℤ) * (x + t * I))) ((s : ℤ) : ℝ) w
    simpa using h
  have h4 := h3 1
  rw [mul_one] at h4
  have h5 : deriv (fun x : ℝ => F ((s : ℤ) * (x + t * I))) x = _ :=
    (hF.hasFDerivAt.comp_hasDerivAt x h1).deriv
  have h6 : deriv (fun t : ℝ => F ((s : ℤ) * (x + t * I))) t = _ :=
    (hF.hasFDerivAt.comp_hasDerivAt t h2).deriv
  rw [h5, h6, h4, h3 I]
  ring

variable (v l T p s) in
/-- The potential on the half-cylinder. -/
def endPotential (x t : ℝ) : ℂ →L[ℝ] ℂ :=
  ((s : ℤ) : ℝ) • endTurn v p s (l p) (halfCylinder v p s x t) • T (halfCylinder v p s x t)

/-- The operator on the half-cylinder at a puncture. -/
theorem exists_cylinderOperator [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) (hp : p ∈ v.punctures) : ∃ R : ℝ, ∀ f : v.Domain → ℂ,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior →
        ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => f (halfCylinder v p (σ p) q.1 q.2)) (Ioi R ×ˢ univ) ∧
          ∀ T : v.Domain → ℂ →L[ℝ] ℂ, ∀ x > R, ∀ t, cylinderOperator (endPotential v l T p (σ p))
            (fun x t => f (halfCylinder v p (σ p) x t)) x t =
              (σ p : ℤ) * (endTurn v p (σ p) (l p) (halfCylinder v p (σ p) x t) *
                surfaceOperator v X T f (halfCylinder v p (σ p) x t)) := by
  obtain ⟨R, hR, -⟩ := exists_isCoordinate_end hX hp (.of_forall fun _ => trivial)
  obtain ⟨R', hR'⟩ := exists_endMap (p := p) (P := fun _ => True) (σ p)
    (.of_forall fun _ => trivial)
  have hx' {x t : ℝ} : σ p * (((σ p : ℤ) : ℂ) * (x + t * I)).re = x := by
    simp [← mul_assoc, units_mul_self]
  have hm {x t : ℝ} (hx : max R R' < x) :
      ((σ p : ℤ) : ℂ) * (x + t * I) ∈ {ζ : ℂ | R < σ p * ζ.re} :=
    show R < _ from hx'.symm ▸ (le_max_left R R').trans_lt hx
  refine ⟨max R R', fun f hf => ⟨?_, fun T x hx t => ?_⟩⟩
  · refine (hR.contDiffOn_comp hf).comp (f := fun q : ℝ × ℝ => ((σ p : ℤ) : ℂ) * (q.1 + q.2 * I))
      (ContDiff.contDiffOn ?_) fun q hq => hm hq.1
    exact contDiff_const.mul ((ofRealCLM.contDiff.comp contDiff_fst).add
      ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))
  · have h1 := (hR.contDiffOn_comp hf).contDiffAt (hR.isOpen.mem_nhds (hm (t := t) hx))
    have h2 := deriv_add_I_mul_deriv (h1.differentiableAt (by simp))
    rw [hR.operator_eq (T := T) (hm hx)
      (mdifferentiableAt_of_contMDiffOn hf (hR.mem_interior (hm hx)))] at h2
    have h3 := endTurn_endMap (s := σ p) (ζ := ((σ p : ℤ) : ℂ) * (x + t * I)) (l p)
      (hR' _ (hx'.symm ▸ (le_max_right R R').trans_lt hx)).1
    rw [← h3] at h2
    refine (congrArg (· + endPotential v l T p (σ p) x t (f (halfCylinder v p (σ p) x t)))
      h2).trans ?_
    simp only [endPotential, halfCylinder]
    generalize endMap v p (σ p) (((σ p : ℤ) : ℂ) * (x + t * I)) = z
    simp
    ring

section Loop

variable {A : ℝ → ℂ →L[ℝ] ℂ}

private theorem neg_one_smul_apply (t : ℝ) :
    (((-1 : ℤˣ) : ℤ) : ℝ) • A (((-1 : ℤˣ) : ℤ) * t) = -A (-t) := by
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  exact neg_one_smul ℝ (A (-t))

/-- The limit of the potential on the half-cylinder is a loop of symmetric maps. -/
theorem isSymmetricLoop_units (hA : Ends.IsSymmetricLoop A) (s : ℤˣ) :
    Ends.IsSymmetricLoop fun t => ((s : ℤ) : ℝ) • A ((s : ℤ) * t) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using hA
  simp only [neg_one_smul_apply]
  refine ⟨(hA.contDiff.comp contDiff_neg).neg, fun t => ?_, fun t v w => ?_⟩
  · have h := hA.periodic (-(t + 1))
    rw [neg_add_rev, neg_add_cancel_comm] at h
    rw [h, neg_add_rev]
  · rw [neg_apply, neg_apply, inner_neg_left, inner_neg_right, hA.inner_apply]

/-- The limit stays nondegenerate. -/
theorem isNondegeneratePotential_units {c : ℝ} (s : ℤˣ)
    (hA : IsNondegeneratePotential fun t => A t - ((s : ℤ) * c) • ContinuousLinearMap.id ℝ ℂ) :
    IsNondegeneratePotential fun t => ((s : ℤ) : ℝ) • A ((s : ℤ) * t) -
      c • ContinuousLinearMap.id ℝ ℂ := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using hA
  simp only [neg_one_smul_apply]
  intro ξ hξ hξp h
  have h1 := hA (fun t => ξ (-t)) (hξ.comp differentiable_neg) (fun t => ?_) fun t => ?_
  · funext t
    simpa using congrFun h1 (-t)
  · have h2 := hξp (-(t + 1))
    rw [neg_add_rev, neg_add_cancel_comm, ← neg_add_rev] at h2
    exact h2.symm
  · have h2 : deriv (fun t => ξ (-t)) t = -deriv ξ (-t) := deriv_comp_neg ξ t
    have h3 := h (-t)
    simp only [neg_neg, sub_apply, neg_apply, smul_apply, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_smul] at h3 ⊢
    rw [h2]
    linear_combination -h3

/-- **Decay.**  A solution decays at an end as fast as its right-hand side if all rates between are
nondegenerate. -/
theorem isBigO_exp_of_surfaceOperator [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) (hp : p ∈ v.punctures) (hA : Ends.IsSymmetricLoop A)
    (hTA : Tendsto (fun z => endTurn v p (σ p) (l p) z • T z - A (endCoordinate v p (σ p) z).im)
      (𝓝[≠] p) (𝓝 0)) {a b : ℝ} (hab : σ p * a ≤ σ p * b)
    (hn : ∀ c ∈ uIcc a b, IsNondegeneratePotential fun t => A t - c • .id ℝ ℂ)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior)
    (hfa : f =O[𝓝[≠] p] fun z => Real.exp (-a * (endCoordinate v p (σ p) z).re))
    (hfb : surfaceOperator v X T f =O[𝓝[≠] p]
      fun z => Real.exp (-b * (endCoordinate v p (σ p) z).re)) :
    f =O[𝓝[≠] p] fun z => Real.exp (-b * (endCoordinate v p (σ p) z).re) := by
  rw [isBigO_exp_iff] at hfa hfb ⊢
  obtain ⟨R, hR⟩ := exists_cylinderOperator hX hp
  obtain ⟨C₁, R₁, h1⟩ := hfa
  obtain ⟨C₂, R₂, h2⟩ := hfb
  have hsA := isSymmetricLoop_units hA (σ p)
  have hs0 : |((σ p : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (σ p) with h | h <;> simp [h]
  have hSA : ∀ ε > 0, ∃ s₀ : ℝ, ∀ x ≥ s₀, ∀ t, ‖endPotential v l T p (σ p) x t -
      ((σ p : ℤ) : ℝ) • A ((σ p : ℤ) * t)‖ ≤ ε := fun ε hε => by
    obtain ⟨R₃, h3⟩ := (eventually_nhdsNE_iff (σ p)).1
      ((tendsto_zero_iff_norm_tendsto_zero.1 hTA).eventually_le_const hε)
    obtain ⟨R₄, h4⟩ := exists_endCoordinate_halfCylinder v p (σ p)
    refine ⟨max R₃ R₄ + 1, fun x hx t => ?_⟩
    have hx' : max R₃ R₄ < x := (lt_add_one _).trans_le hx
    obtain ⟨n, hn⟩ := h4 x ((le_max_right _ _).trans_lt hx') t
    have h5 : (endCoordinate v p (σ p) (halfCylinder v p (σ p) x t)).im = (σ p : ℤ) * t - n := by
      rw [hn]
      simp
    have h6 := h3 x ((le_max_left _ _).trans_lt hx') t
    have h7 : A ((σ p : ℤ) * t - n) = A ((σ p : ℤ) * t) := by
      simpa using hA.periodic.sub_int_mul_eq n
    rw [h5, h7] at h6
    refine ((congrArg norm (smul_sub ((σ p : ℤ) : ℝ) _ _).symm).trans (norm_smul _ _)).trans_le ?_
    rwa [Real.norm_eq_abs, hs0, one_mul]
  set R' := max R (max R₁ R₂)
  have hR' : R ≤ R' := le_max_left _ _
  have hR₁ : R₁ ≤ R' := (le_max_left _ _).trans (le_max_right _ _)
  have hR₂ : R₂ ≤ R' := (le_max_right _ _).trans (le_max_right _ _)
  have hn' : ∀ c ∈ Icc ((σ p : ℤ) * a) ((σ p : ℤ) * b), IsNondegeneratePotential fun t =>
      ((σ p : ℤ) : ℝ) • A ((σ p : ℤ) * t) - c • ContinuousLinearMap.id ℝ ℂ := fun c hc => by
    refine isNondegeneratePotential_units _ (hn _ ?_)
    rcases Int.units_eq_one_or (σ p) with h | h <;> simp only [h, Units.val_one, Units.val_neg,
      Int.cast_one, Int.cast_neg, one_mul, neg_mul] at hc ⊢
    · exact Icc_subset_uIcc hc
    · exact Icc_subset_uIcc' ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have h3 : ∀ x > R', ∀ t, ‖cylinderOperator (endPotential v l T p (σ p))
      (fun x t => f (halfCylinder v p (σ p) x t)) x t‖ ≤
        C₂ * Real.exp (-((σ p : ℤ) * b) * x) := fun x hx t => by
    rw [(hR f hf).2 T x (hR'.trans_lt hx) t, norm_mul, norm_mul, norm_endTurn, one_mul,
      norm_intCast, hs0, one_mul]
    exact h2 x (hR₂.trans_lt hx) t
  obtain ⟨C, hC⟩ := exists_decay hsA.contDiff hsA.periodic hsA.inner_apply hab hn' hSA
    ((hR f hf).1.mono (prod_mono (Ioi_subset_Ioi hR') subset_rfl))
    (fun x _ t => congrArg f (halfCylinder_add_one x t))
    ⟨C₁, fun x hx t => h1 x (hR₁.trans_lt hx) t⟩ ⟨C₂, h3⟩
  exact ⟨C, R', hC⟩

end Loop

end FarFloer.Taubes
