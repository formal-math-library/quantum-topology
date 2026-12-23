/-
The degree of a map to the circle along a meridian and along translates.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.CLS.Sides
import Canon.Lemmas.FloerAnalysis.SURG.CircleLabel
import Canon.Lemmas.Topology.CircleDegree

/-!
# The degree along a curve that crosses once

A map of a surface to the circle has a real lift off a closed set `A` and one off a closed set `C`,
and the difference of the two is an integer function `P` off both sets.  Then along a closed curve
that meets `C` in one point, off `A`, the map has as degree the increase of `P` there.

Along a curve that is homotopic into a circle the degree of every map is a fixed multiple of its
degree along the circle.

## Main results

* `FurtherNotions.KnotFloer.degree_eq_of_crossing`: the degree along a curve that crosses once.
* `FurtherNotions.KnotFloer.exists_degree_eq_mul_of_homotopic`: the degree along a translate.
* `FurtherNotions.KnotFloer.eventually_sub_eq_of_crossing`: the increase along a crossing curve.
-/

open scoped Topology Real Manifold ComplexConjugate
open Set Filter FloerAnalysis HeegaardFloer
open FloerAnalysis.Surgery (exists_isCircleLift sub_eq_sub_of_exp_eq)

noncomputable section

namespace FurtherNotions.KnotFloer

variable {S : Type*} [TopologicalSpace S] {u : C(S, Circle)} {b : Circle → S}

/-- **The degree along a curve that crosses once.** -/
theorem degree_eq_of_crossing {A C : Set S} (hA : IsClosed A) {f₁ f₂ : S → ℝ}
    {P : S → ℤ} (hf₁ : ContinuousOn f₁ Aᶜ) (hf₂ : ContinuousOn f₂ Cᶜ)
    (e₁ : ∀ p ∉ A, u p = Circle.exp (2 * π * f₁ p))
    (e₂ : ∀ p ∉ C, u p = Circle.exp (2 * π * f₂ p)) (hP : ∀ p ∉ A ∪ C, f₁ p - f₂ p = P p)
    (hb : Continuous b) {t₀ : ℝ} (hone : ∀ s, b s ∈ C → s = Circle.exp t₀)
    (hoff : b (Circle.exp t₀) ∉ A) {k : ℤ}
    (hk : ∀ᶠ r : ℝ in 𝓝[>] 0, P (b (Circle.exp (t₀ + r))) - P (b (Circle.exp (t₀ + -r))) = k) :
    Circle.degree (u.comp ⟨b, hb⟩) = k := by
  obtain ⟨Φ, hΦ⟩ := exists_isCircleLift u hb
  have hn := Circle.lift_add_two_pi (f := u.comp ⟨b, hb⟩) hΦ.1 hΦ.2
  set n := Circle.degree (u.comp ⟨b, hb⟩)
  have hbe : Continuous fun t : ℝ => b (Circle.exp t) := hb.comp Circle.exp.continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hA.isOpen_compl.preimage hbe) t₀ hoff
  obtain ⟨r, hr, hrδ, hr0, hrπ⟩ := (hk.and ((eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds hδ)).and ((eventually_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds Real.pi_pos))))).exists
  have hr0 : 0 < r := hr0
  have hC : ∀ t ∈ Ioo t₀ (t₀ + 2 * π), b (Circle.exp t) ∉ C := fun t ht h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hone _ h)
    have h1 : (0 : ℝ) < m := by
      by_contra h0
      nlinarith [ht.1, Real.pi_pos]
    have h2 : (m : ℝ) < 1 := by
      by_contra h0
      nlinarith [ht.2, Real.pi_pos]
    have h1' : (0 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < 1 := by exact_mod_cast h2
    omega
  have mem₁ : ∀ {s : ℝ}, |s| < δ → t₀ + s ∈ Metric.ball t₀ δ := fun hs => by
    simpa [Real.dist_eq] using hs
  have k₁ := sub_eq_sub_of_exp_eq (P := Φ) (Q := fun t => 2 * π * f₁ (b (Circle.exp t)))
    (convex_ball t₀ δ).isPreconnected hΦ.1.continuousOn
    (continuousOn_const.mul (hf₁.comp hbe.continuousOn fun t ht => hball ht))
    (fun t ht => (hΦ.2 t).trans (e₁ _ (hball ht)))
    (mem₁ (s := -r) (by rwa [abs_neg, abs_of_pos hr0])) (mem₁ (s := r) (by rwa [abs_of_pos hr0]))
  have k₂ := sub_eq_sub_of_exp_eq (P := Φ) (Q := fun t => 2 * π * f₂ (b (Circle.exp t)))
    isPreconnected_Ioo hΦ.1.continuousOn
    (continuousOn_const.mul (hf₂.comp hbe.continuousOn fun t ht => hC t ht))
    (fun t ht => (hΦ.2 t).trans (e₂ _ (hC t ht))) (a := t₀ + r) (b := t₀ + -r + 2 * π)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hP₁ := hP (b (Circle.exp (t₀ + r))) fun h => h.elim
    (fun h => hball (mem₁ (s := r) (by rwa [abs_of_pos hr0])) h)
    (hC _ ⟨by linarith, by linarith⟩)
  have hP₂ := hP (b (Circle.exp (t₀ + -r))) fun h => h.elim
    (fun h => hball (mem₁ (s := -r) (by rwa [abs_neg, abs_of_pos hr0])) h) (by
      rw [← Circle.exp_add_two_pi]
      exact hC _ ⟨by linarith, by linarith⟩)
  rw [hn] at k₂
  simp only [Circle.exp_add_two_pi] at k₂
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have : ((n : ℝ) - (P (b (Circle.exp (t₀ + r))) - P (b (Circle.exp (t₀ + -r))))) * (2 * π) =
      0 := by
    rw [← hP₁, ← hP₂]
    linear_combination k₁ + k₂
  have h0 := (mul_eq_zero.1 this).resolve_right h2π
  rw [← hr]
  have : (n : ℝ) = ((P (b (Circle.exp (t₀ + r))) - P (b (Circle.exp (t₀ + -r))) : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

/-- **The degree along a translate**: a curve that is homotopic into an embedded circle. -/
theorem exists_degree_eq_mul_of_homotopic (hb : Continuous b) {c : Circle → S}
    (hc : Topology.IsEmbedding c) {F : unitInterval × Circle → S} (hF : Continuous F)
    (h0 : ∀ s, F (0, s) = b s) (h1 : ∀ s, F (1, s) ∈ range c) :
    ∃ κ : ℤ, ∀ u : C(S, Circle), Circle.degree (u.comp ⟨b, hb⟩) =
      Circle.degree (u.comp ⟨c, hc.continuous⟩) * κ := by
  let e := hc.toHomeomorph
  let κ : C(Circle, Circle) := ⟨fun s => e.symm ⟨F (1, s), h1 s⟩,
    e.symm.continuous.comp (by fun_prop)⟩
  have hκ : ∀ s, c (κ s) = F (1, s) := fun s =>
    congrArg Subtype.val (e.apply_symm_apply ⟨F (1, s), h1 s⟩)
  refine ⟨Circle.degree κ, fun u => ?_⟩
  rw [← Circle.degree_comp]
  exact Circle.degree_eq_of_homotopic ⟨⟨⟨fun p => u (F p), by fun_prop⟩,
    fun s => congrArg u (h0 s), fun s => congrArg u (hκ s).symm⟩⟩

variable [ChartedSpace ℂ S] [RiemannSurface S] {c : Circle → S} {P : S → ℤ}

/-- **The values along a crossing curve**: a function with the jump `k` across the circle `c`
changes along a curve that crosses `c` by `-k` times the sign of the crossing. -/
theorem eventually_sub_eq_of_crossing (hinj : Function.Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0)
    (hb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => b (Circle.exp θ)) {t₀ s₀ : ℝ}
    (h : b (Circle.exp t₀) = c (Circle.exp s₀))
    (hP : ∀ᶠ y in 𝓝 (c (Circle.exp s₀)), y ∉ range c → ∀ᶠ z in 𝓝 y, P z = P y) {k : ℤ}
    (hk : HasJump P c s₀ k) (hs : crossingSign b c (Circle.exp t₀) (Circle.exp s₀) ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, P (b (Circle.exp (t₀ + r))) - P (b (Circle.exp (t₀ + -r))) =
      -(crossingSign b c (Circle.exp t₀) (Circle.exp s₀) * k) := by
  obtain ⟨n, -, hn⟩ := exists_eventually_hasJump hinj hc hv
    (mem_chart_source ℂ (c (Circle.exp s₀))) hP
  obtain ⟨hj, hpath⟩ := hn.self_of_nhds
  obtain rfl := hj.unique hk
  have hcv := (CurveFamily.hasDerivAt_coordVelocity hc
    (mem_chart_source ℂ (c (Circle.exp s₀)))).unique (CurveFamily.hasDerivAt_velocity hc s₀)
  have hbv : HasDerivAt (fun r : ℝ => chartAt ℂ (c (Circle.exp s₀)) (b (Circle.exp (t₀ + r))))
      (velocity b (Circle.exp t₀)) 0 := by
    have := CurveFamily.hasDerivAt_velocity hb t₀
    rw [h] at this
    exact HasDerivAt.comp_const_add t₀ 0 (by rwa [add_zero])
  have hσ := hpath (fun r => b (Circle.exp (t₀ + r))) (by simpa using h)
    (hb.continuous.comp (by fun_prop : Continuous fun r : ℝ => t₀ + r)).continuousAt _ hbv
  rw [hcv] at hσ
  have him : (conj (velocity c (Circle.exp s₀)) * velocity b (Circle.exp t₀)).im =
      -(conj (velocity b (Circle.exp t₀)) * velocity c (Circle.exp s₀)).im := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [him] at hσ
  rcases lt_trichotomy (conj (velocity b (Circle.exp t₀)) * velocity c (Circle.exp s₀)).im 0 with
    h0 | h0 | h0
  · refine (hσ.1 (by linarith)).mono fun r hr => hr.trans ?_
    rw [crossingSign, sign_neg h0]
    simp
  · exact absurd (by simp [crossingSign, h0]) hs
  · refine (hσ.2 (by linarith)).mono fun r hr => hr.trans ?_
    rw [crossingSign, sign_pos h0]
    simp

end FurtherNotions.KnotFloer

end
