/-
Smooth knots near a continuous closed curve in the 3-sphere.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.Mollify
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Smooth knots near a closed curve in the 3-sphere

A closed continuous curve in the 3-sphere has smooth knots uniformly near it.  A mollification of
the curve in `ℝ⁴` is perturbed by `t ↦ cos t • a + sin t • b`; for `(a, b)` outside a set of
dimension at most `7` no two parameters give points on one ray and no velocity is a multiple of
its point, so the radial projection to the sphere is a knot.

## Main results

* `Knot.exists_knot_dist_lt`: a knot uniformly near a closed curve.
-/

open scoped ContDiff Manifold Topology
open Set Metric

namespace Knot

/-- The solutions `(a, b)` of `p • a + q • b = v`, parametrised by a vector `w`. -/
noncomputable def linearSolution (p q : ℝ) (v w : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  ((p ^ 2 + q ^ 2)⁻¹ • p • v - q • w, (p ^ 2 + q ^ 2)⁻¹ • q • v + p • w)

/-- Every solution of `p • a + q • b = v` is one of the parametrised ones. -/
theorem exists_linearSolution_eq {p q : ℝ} (h : p ^ 2 + q ^ 2 ≠ 0)
    {a b v : EuclideanSpace ℝ (Fin 4)}
    (hab : p • a + q • b = v) : ∃ w, linearSolution p q v w = (a, b) := by
  refine ⟨(p ^ 2 + q ^ 2)⁻¹ • (p • b - q • a), ?_⟩
  subst hab
  refine Prod.ext ?_ ?_ <;> simp only [linearSolution] <;> match_scalars <;> field_simp <;> ring

/-- For a smooth curve `c` in `ℝ⁴` the pairs `(a, b)` for which the curve `c + cos • a + sin • b`
has two parameters on one line through the origin, other than equal or antipodal ones, or a
velocity proportional to its point, have dense complement. -/
theorem dense_setOf_forall_ne_smul {c : ℝ → EuclideanSpace ℝ (Fin 4)} (hc : ContDiff ℝ ∞ c) :
    Dense {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
      (∀ s t l : ℝ, (Real.cos s - l * Real.cos t) ^ 2 + (Real.sin s - l * Real.sin t) ^ 2 ≠ 0 →
        c s + (Real.cos s • a.1 + Real.sin s • a.2) ≠
          l • (c t + (Real.cos t • a.1 + Real.sin t • a.2))) ∧
      ∀ t μ : ℝ, deriv c t + (-Real.sin t • a.1 + Real.cos t • a.2) ≠
        μ • (c t + (Real.cos t • a.1 + Real.sin t • a.2))} := by
  let P : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 4) → ℝ := fun x =>
    Real.cos x.1 - x.2.2.1 * Real.cos x.2.1
  let Q : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 4) → ℝ := fun x =>
    Real.sin x.1 - x.2.2.1 * Real.sin x.2.1
  let U : Set (ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 4)) := {x | P x ^ 2 + Q x ^ 2 ≠ 0}
  let Φ : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    fun x => linearSolution (P x) (Q x) (x.2.2.1 • c x.2.1 - c x.1) x.2.2.2
  let Ψ : ℝ × ℝ × EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun x =>
    linearSolution (-Real.sin x.1 - x.2.1 * Real.cos x.1) (Real.cos x.1 - x.2.1 * Real.sin x.1)
      (x.2.1 • c x.1 - deriv c x.1) x.2.2
  have hc₁ : ContDiff ℝ 1 c := hc.of_le (by simp)
  have hd : ContDiff ℝ 1 (deriv c) :=
    ((contDiff_infty_iff_deriv.1 hc).2).of_le (by simp)
  have hP : ContDiff ℝ 1 P := by unfold P; fun_prop
  have hQ : ContDiff ℝ 1 Q := by unfold Q; fun_prop
  have hΦ : ∀ x ∈ U, ContDiffAt ℝ 1 Φ x := fun x hx => by
    have hv : ContDiff ℝ 1 fun y : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 4) =>
        y.2.2.1 • c y.2.1 - c y.1 := by fun_prop
    have hN := ((hP.pow 2).add (hQ.pow 2)).contDiffAt.inv (x := x) hx
    exact ((hN.smul (hP.smul hv).contDiffAt).sub (by fun_prop)).prodMk
      ((hN.smul (hQ.smul hv).contDiffAt).add (by fun_prop))
  have hΨ : ContDiff ℝ 1 Ψ := by
    have hne : ∀ x : ℝ × ℝ × EuclideanSpace ℝ (Fin 4), (-Real.sin x.1 - x.2.1 * Real.cos x.1) ^ 2 +
        (Real.cos x.1 - x.2.1 * Real.sin x.1) ^ 2 ≠ 0 := fun x => by
      have e : (-Real.sin x.1 - x.2.1 * Real.cos x.1) ^ 2 +
          (Real.cos x.1 - x.2.1 * Real.sin x.1) ^ 2 = 1 + x.2.1 ^ 2 := by
        linear_combination (1 + x.2.1 ^ 2) * Real.sin_sq_add_cos_sq x.1
      rw [e]
      positivity
    have hN : ContDiff ℝ 1 fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin 4) =>
        ((-Real.sin x.1 - x.2.1 * Real.cos x.1) ^ 2 +
        (Real.cos x.1 - x.2.1 * Real.sin x.1) ^ 2)⁻¹ := ContDiff.inv (by fun_prop) hne
    exact ((hN.smul (by fun_prop)).sub (by fun_prop)).prodMk
      ((hN.smul (by fun_prop)).add (by fun_prop))
  have hdim : dimH (Φ '' U ∪ range Ψ) <
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : ℕ) := by
    rw [dimH_union, max_lt_iff]
    refine ⟨lt_of_le_of_lt (dimH_image_le_of_locally_lipschitzOn fun x hx => ?_)
      (lt_of_le_of_lt (dimH_mono (subset_univ U)) ?_),
      lt_of_le_of_lt hΨ.dimH_range_le ?_⟩
    · obtain ⟨K, u, hu, hK⟩ := (hΦ x hx).exists_lipschitzOnWith
      exact ⟨K, u, nhdsWithin_le_nhds hu, hK⟩
    · rw [Real.dimH_univ_eq_finrank]
      norm_num [Module.finrank_prod]
    · norm_num [Module.finrank_prod]
  refine (dense_compl_of_dimH_lt_finrank hdim).mono fun a ha => ⟨fun s t l hN h => ?_,
    fun t μ h => ?_⟩
  · obtain ⟨w, hw⟩ := exists_linearSolution_eq hN (a := a.1) (b := a.2)
      (v := l • c t - c s) (by linear_combination (norm := module) h)
    exact ha (Or.inl ⟨(s, t, l, w), hN, hw⟩)
  · have hN : (-Real.sin t - μ * Real.cos t) ^ 2 + (Real.cos t - μ * Real.sin t) ^ 2 ≠ 0 := by
      have e : (-Real.sin t - μ * Real.cos t) ^ 2 + (Real.cos t - μ * Real.sin t) ^ 2 =
          1 + μ ^ 2 := by linear_combination (1 + μ ^ 2) * Real.sin_sq_add_cos_sq t
      rw [e]
      positivity
    obtain ⟨w, hw⟩ := exists_linearSolution_eq hN (a := a.1) (b := a.2)
      (v := μ • c t - deriv c t) (by linear_combination (norm := module) h)
    exact ha (Or.inr ⟨(t, μ, w), hw⟩)

/-- A continuous closed curve in the 3-sphere has knots uniformly near it. -/
theorem exists_knot_dist_lt {f : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : Continuous f) (hp : Function.Periodic f (2 * Real.pi)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, ∀ t, dist (K 0 t) (f t) < ε := by
  obtain ⟨δ, hδ₀, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ 4 * δ < ε :=
    ⟨min (1 / 5) (ε / 5), by positivity,
      lt_of_le_of_lt (min_le_left _ _) (by norm_num),
      by linarith [min_le_right (1 / 5 : ℝ) (ε / 5)]⟩
  let q : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => f t
  have hq : Continuous q := continuous_subtype_val.comp hf
  have hqp : Function.Periodic q (2 * Real.pi) := fun t => congrArg Subtype.val (hp t)
  obtain ⟨η, hη, hclose⟩ := exists_forall_norm_mollify_sub_le (p := fun _ : Fin 1 => q)
    (fun _ => hq) (fun _ => hqp) hδ₀
  let φ : ContDiffBump (0 : ℝ) := ⟨η / 2, η, by positivity, by linarith⟩
  let c := mollify φ q
  have hc : ContDiff ℝ ∞ c := contDiff_mollify φ hq
  obtain ⟨⟨a, b⟩, ⟨hne, hvel⟩, hab⟩ :=
    (dense_setOf_forall_ne_smul hc).exists_mem_open isOpen_ball
      ⟨((0, 0) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)),
        mem_ball_self (ε := δ / 2) (by positivity)⟩
  let g : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => c t + (Real.cos t • a + Real.sin t • b)
  have hgsm : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hgper : Function.Periodic g (2 * Real.pi) := fun t => by
    simp [g, periodic_mollify φ hqp t, c]
  have hgq : ∀ t, ‖g t - q t‖ < 2 * δ := fun t => by
    rw [mem_ball, dist_eq_norm, Prod.mk_zero_zero, sub_zero] at hab
    have h₁ : ‖a‖ < δ / 2 := lt_of_le_of_lt
      (norm_fst_le ((a, b) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))) hab
    have h₂ : ‖b‖ < δ / 2 := lt_of_le_of_lt
      (norm_snd_le ((a, b) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))) hab
    calc ‖g t - q t‖ = ‖(c t - q t) + (Real.cos t • a + Real.sin t • b)‖ := by
          congr 1; simp only [g]; abel
      _ ≤ ‖c t - q t‖ + (‖Real.cos t • a‖ + ‖Real.sin t • b‖) :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ δ + (‖a‖ + ‖b‖) := by
          gcongr
          · exact hclose φ le_rfl 0 t
          · rw [norm_smul]
            exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one t)
          · rw [norm_smul]
            exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one t)
      _ < 2 * δ := by linarith
  have hnorm : ∀ t, |‖g t‖ - 1| < 2 * δ := fun t => by
    have : ‖q t‖ = 1 := norm_eq_of_mem_sphere (f t)
    rw [← this]
    exact lt_of_le_of_lt (abs_norm_sub_norm_le _ _) (hgq t)
  have hpos : ∀ t, 0 < ‖g t‖ := fun t => by linarith [(abs_lt.1 (hnorm t)).1]
  let k : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => ‖g t‖⁻¹ • g t
  have hk : ∀ t, ‖k t‖ = 1 := fun t => norm_smul_inv_norm (norm_pos_iff.1 (hpos t))
  have hn : ContDiff ℝ ∞ fun t => ‖g t‖ :=
    hgsm.norm ℝ fun t => norm_pos_iff.1 (hpos t)
  have hksm : ContDiff ℝ ∞ k := (hn.inv fun t => (hpos t).ne').smul hgsm
  have hgk : g = fun t => ‖g t‖ • k t := funext fun t => (smul_inv_smul₀ (hpos t).ne' _).symm
  refine ⟨Link.ofSphereCurve (fun _ => k) (fun _ => hksm)
    (fun _ t => mem_sphere_zero_iff_norm.2 (hk t))
    (fun _ t => by simp only [k, hgper t]) (fun _ t hkd => ?_) (fun i j s t h => ?_), fun t => ?_⟩
  · have h₁ : HasDerivAt g (deriv (fun u => ‖g u‖) t • k t) t := by
      have h := ((hn.differentiable (by simp) t).hasDerivAt).smul
        ((hksm.differentiable (by simp) t).hasDerivAt)
      rw [hkd, smul_zero, zero_add] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => congrFun hgk u)
    have h₂ : HasDerivAt g (deriv c t + (-Real.sin t • a + Real.cos t • b)) t :=
      ((hc.differentiable (by simp) t).hasDerivAt).add
        (((Real.hasDerivAt_cos t).smul_const a).add ((Real.hasDerivAt_sin t).smul_const b))
    refine hvel t (deriv (fun u => ‖g u‖) t * ‖g t‖⁻¹) ?_
    rw [h₂.unique h₁]
    simp [k, g, smul_smul, mul_assoc]
  · refine ⟨Subsingleton.elim i j, ?_⟩
    by_contra hk'
    have hl : g s = (‖g s‖ * ‖g t‖⁻¹) • g t := by
      rw [mul_smul]
      change g s = ‖g s‖ • k t
      rw [← (h : k s = k t)]
      exact congrFun hgk s
    refine hne s t (‖g s‖ * ‖g t‖⁻¹) (fun h0 => hk' ?_) hl
    have h0' := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
    have hcs := pow_eq_zero_iff two_ne_zero |>.1 h0'.1
    have hsn := pow_eq_zero_iff two_ne_zero |>.1 h0'.2
    have hl1 : ‖g s‖ * ‖g t‖⁻¹ = 1 := by
      have hsq : (‖g s‖ * ‖g t‖⁻¹) ^ 2 = 1 := by
        linear_combination Real.sin_sq_add_cos_sq s -
          (‖g s‖ * ‖g t‖⁻¹) ^ 2 * Real.sin_sq_add_cos_sq t -
          (Real.cos s + ‖g s‖ * ‖g t‖⁻¹ * Real.cos t) * hcs -
          (Real.sin s + ‖g s‖ * ‖g t‖⁻¹ * Real.sin t) * hsn
      exact (sq_eq_one_iff.1 hsq).resolve_right
        (by linarith [mul_pos (hpos s) (inv_pos.2 (hpos t))])
    rw [hl1, one_mul, sub_eq_zero] at hcs hsn
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcs hsn)
    exact ⟨m, by rw [hm]; ring⟩
  · rw [Subtype.dist_eq, dist_eq_norm]
    have h₁ : ‖k t - g t‖ = |‖g t‖ - 1| := by
      rw [congrFun hgk t]
      nth_rw 1 [← one_smul ℝ (k t)]
      rw [← sub_smul, norm_smul, hk, mul_one, Real.norm_eq_abs, abs_sub_comm]
      simp [norm_smul, hk]
    calc ‖k t - q t‖ ≤ ‖k t - g t‖ + ‖g t - q t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 4 * δ := by rw [h₁]; linarith [hnorm t, hgq t]
      _ < ε := hδε

end Knot
