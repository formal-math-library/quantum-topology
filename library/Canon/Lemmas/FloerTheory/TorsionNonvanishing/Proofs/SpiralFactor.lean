/-
The triangle cut off in a band by a curve that falls across it, as a factor.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.CutFactor
import Canon.Lemmas.FloerAnalysis.SURG.WindingEdges
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spiral triangles

A curve that falls strictly across a band, between its core and a crossing with a radius, cuts off
a triangle, which may go round the band several times.  If between these heights one set meets
the band in countably many radii, a second in the periods of the curve and a third in the core,
the triangle is a factor, whatever the curve does at other heights.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_strictAnti_extension`: a function that falls strictly on
  an interval extends to one that does so everywhere.
* `FloerTheory.TorsionNonvanishing.exists_velocity_of_path`: a circle has the direction of a path
  in it.
* `FloerTheory.TorsionNonvanishing.exists_spiralFactor`: the factor.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3 MeasureTheory

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Isotopy

/-- **A strictly falling function on an interval extends to the line**, continuously
differentiable and falling strictly. -/
theorem exists_strictAnti_extension {C : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ C t) (hc : ContinuousOn (deriv C) (Icc a b))
    (hneg : ∀ t ∈ Icc a b, deriv C t < 0) :
    ∃ C' : ℝ → ℝ, ContDiff ℝ 1 C' ∧ StrictAnti C' ∧
      ∀ t ∈ Icc a b, C' t = C t ∧ deriv C' t = deriv C t := by
  set D : ℝ → ℝ := fun t => deriv C (max a (min b t)) with hD
  have hm : ∀ t, max a (min b t) ∈ Icc a b := fun t =>
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hDc : Continuous D := hc.comp_continuous (by fun_prop) hm
  have hDe : ∀ t ∈ Icc a b, D t = deriv C t := fun t ht => by
    simp only [hD, min_eq_right ht.2, max_eq_right ht.1]
  set C' : ℝ → ℝ := fun t => C a + ∫ u in a..t, D u with hC'
  have hC'd : ∀ t, HasDerivAt C' (D t) t := fun t =>
    ((hDc.integral_hasStrictDerivAt a t).hasDerivAt).const_add _
  have hde : deriv C' = D := funext fun t => (hC'd t).deriv
  refine ⟨C', contDiff_one_iff_deriv.2 ⟨fun t => (hC'd t).differentiableAt, hde ▸ hDc⟩,
    strictAnti_of_deriv_neg fun t => (hC'd t).deriv ▸ hneg _ (hm t), fun t ht => ⟨?_, ?_⟩⟩
  · have hsub : uIcc a t ⊆ Icc a b := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hint : ∫ u in a..t, D u = C t - C a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hDe u (hsub hu) ▸ (hd u (hsub hu)).hasDerivAt)
        (hDc.intervalIntegrable _ _)
    simp only [hC', hint]
    ring
  · rw [hde, hDe t ht]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {G : ℝ × ℝ → S}

/-- **A circle has the direction of a path in it**, read in band coordinates. -/
theorem exists_velocity_of_path (hG : IsBand G) {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) (hinj : Injective c)
    (hv : ∀ σ, velocity c σ ≠ 0) {q : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (hband : |(q t).2| < 1)
    (hq : HasDerivAt q v t) (hv0 : v ≠ 0) (hmem : ∀ᶠ u in 𝓝 t, G (q u) ∈ range c) :
    ∃ (σ : Circle) (r : ℝ), r ≠ 0 ∧ c σ = G (q t) ∧
      velocity c σ = r * bandDeriv G (q t) v := by
  classical
  obtain ⟨σ, hσ⟩ := hmem.self_of_nhds
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hmem
  set P : ℝ → S := fun u => if |u| < ε then G (q (t + u)) else c σ with hP
  have hev : P =ᶠ[𝓝 0] fun u => G (q (t + u)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with u hu
    exact if_pos (by simpa using hu)
  have hl : HasDerivAt (fun u => q (t + u)) v 0 := HasDerivAt.comp_const_add t 0 (by simpa using hq)
  have htan : IsTangentVector (range c) (c σ) (bandDeriv G (q t) v) := by
    refine ⟨P, by simp [hP, hε, hσ], fun u => ?_, ?_, ?_⟩
    · simp only [hP]
      split_ifs with hu
      · exact hball (by simpa [Real.dist_eq] using hu)
      · exact mem_range_self σ
    · exact (hG.contMDiff.continuous.continuousAt.comp_of_eq hl.continuousAt rfl).congr hev.symm
    · rw [hσ]
      refine ((hG.hasFDerivAt_bandDeriv (q t)).comp_hasDerivAt_of_eq 0 hl
        (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with u hu
      simp [hu]
  obtain ⟨r, hr⟩ := (isTangentVector_range_iff hc hinj hv).1 htan
  have hr0 : r ≠ 0 := fun h0 => hv0 <| hG.bandDeriv_injective hband <| by
    rw [hr, h0, map_zero, Complex.ofReal_zero, zero_mul]
  refine ⟨σ, r⁻¹, inv_ne_zero hr0, hσ, ?_⟩
  rw [hr, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr0, Complex.ofReal_one, one_mul]

/-- **The spiral triangle is a factor.**  The curve `C` falls strictly between the core and the
height `θ` at which it crosses the radius `L`; between these heights `A` is in countably many
radii, `B` in the periods of the curve and `C₀` in the core. -/
theorem exists_spiralFactor (hG : IsBand G) (hpos : IsPositiveAt G 0) {C : ℝ → ℝ} {L θ : ℝ}
    (hθ0 : θ ≠ 0) (hθ1 : |θ| < 1) (hd : ∀ t ∈ uIcc 0 θ, DifferentiableAt ℝ C t)
    (hc : ContinuousOn (deriv C) (uIcc 0 θ)) (hneg : ∀ t ∈ uIcc 0 θ, deriv C t < 0)
    (hL : C θ = L) {A B C₀ : Set S} {Λ : Set ℝ} (hΛ : Λ.Countable)
    (hA : ∀ p : ℝ × ℝ, p.2 ∈ uIcc 0 θ → G p ∈ A → p.1 ∈ Λ)
    (hB : ∀ p : ℝ × ℝ, p.2 ∈ uIcc 0 θ → G p ∈ B → ∃ m : ℤ, p.1 = C p.2 + m * (2 * π))
    (hC₀ : ∀ p : ℝ × ℝ, p.2 ∈ uIcc 0 θ → G p ∈ C₀ → p.2 = 0)
    {a b c : Circle → S}
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun x : ℝ => a (Circle.exp x)) (hai : Injective a)
    (hav : ∀ σ, velocity a σ ≠ 0) (har : ∀ t, |t| < 1 → G (L, t) ∈ range a)
    (hb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun x : ℝ => b (Circle.exp x)) (hbi : Injective b)
    (hbv : ∀ σ, velocity b σ ≠ 0)
    (hbr : ∀ t ∈ uIcc 0 θ, ∀ᶠ u in 𝓝 t, G (C u, u) ∈ range b)
    (hc' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun x : ℝ => c (Circle.exp x)) (hci : Injective c)
    (hcv : ∀ σ, velocity c σ ≠ 0) (hcr : ∀ s, G (s, 0) ∈ range c) :
    ∃ Ψ : ℂ → S, IsTriangleFactor A B C₀ Ψ ∧ HasFactorTurns a b c Ψ ∧
      Ψ '' closedBall 0 1 ⊆ G '' {p | p.2 ∈ uIcc 0 θ} ∧
      Ψ (-Complex.I) = G (L, θ) ∧ Ψ (-1) = G (C 0, 0) ∧ Ψ Complex.I = G (L, 0) := by
  obtain ⟨C', hC'1, hC'a, hC'e⟩ := exists_strictAnti_extension (min_le_max (a := 0) (b := θ))
    hd hc hneg
  replace hC'e : ∀ t ∈ uIcc 0 θ, C' t = C t ∧ deriv C' t = deriv C t := hC'e
  have hθ : ∀ t, C' t = L ↔ t = θ := fun t => by
    rw [← hL, ← (hC'e θ right_mem_uIcc).1]
    exact hC'a.injective.eq_iff
  have hd' : deriv C' θ < 0 := (hC'e θ right_mem_uIcc).2 ▸ hneg θ right_mem_uIcc
  obtain ⟨Ψ, hΨ⟩ := hG.exists_cutTriangle hpos (hC'1.differentiable one_ne_zero)
    hC'a.antitone hθ hd' hθ0 hθ1
  have hP : ∀ {p : ℝ × ℝ}, p ∈ cutPeriods C' L θ → p.2 ∈ uIcc 0 θ := fun ⟨_, hk, _⟩ => hk
  have hlt : ∀ t ∈ uIcc 0 θ, |t| < 1 := fun t ht =>
    (show |t| ≤ |θ| by simpa using abs_sub_left_of_mem_uIcc ht).trans_lt hθ1
  have hsides : IsCutSides G C' L θ A B C₀ := by
    refine ⟨fun s w hs hw hwP hwA x hx y hy => ?_, fun s w hs hw hwP hwB x hx y hy => ?_,
      fun p hp => hC₀ p (hP hp)⟩
    · exact Surgery.eq_of_mem_countable hs (continuous_fst.comp_continuousOn hw) hΛ
        (fun z hz => hA _ (hP (hwP z hz)) (hwA z hz)) hx hy
    · exact Surgery.eq_of_mem_countable hs (f := fun z => (w z).1 - C' (w z).2)
        ((continuous_fst.comp_continuousOn hw).sub
          (hC'1.continuous.comp_continuousOn (continuous_snd.comp_continuousOn hw)))
        (countable_range fun m : ℤ => (m : ℝ) * (2 * π))
        (fun z hz => by
          obtain ⟨m, hm⟩ := hB _ (hP (hwP z hz)) (hwB z hz)
          refine ⟨m, ?_⟩
          simp only
          rw [(hC'e _ (hP (hwP z hz))).1, hm, add_sub_cancel_left]) hx hy
  refine ⟨G ∘ Ψ, hG.isTriangleFactor_cut hC'1 hC'a.antitone hθ hθ0 hθ1 hΨ hsides,
    hG.hasFactorTurns_cut hC'1 hθ1 hΨ hpos hd' ha hb hc' (fun t ht => ?_) (fun t ht => ?_)
      (fun s _ => ?_), ?_, by rw [comp_apply, hΨ.apply_x],
    by rw [comp_apply, hΨ.apply_y, (hC'e 0 left_mem_uIcc).1], by rw [comp_apply, hΨ.apply_v]⟩
  · obtain ⟨σ, r, hr, he, hvel⟩ := exists_velocity_of_path hG ha hai hav (hlt t ht)
      ((hasDerivAt_const t L).prodMk (hasDerivAt_id t)) (by simp)
      (((continuous_abs.tendsto t).eventually (eventually_lt_nhds (hlt t ht))).mono
        fun u hu => har u hu)
    exact ⟨σ, r, hr, he, hvel⟩
  · rw [(hC'e t ht).1, (hC'e t ht).2]
    obtain ⟨σ, r, hr, he, hvel⟩ := exists_velocity_of_path hG hb hbi hbv
      (q := fun u => (C u, u)) (hlt t ht) ((hd t ht).hasDerivAt.prodMk (hasDerivAt_id t))
      (by simp) (hbr t ht)
    exact ⟨σ, r, hr, he, hvel⟩
  · obtain ⟨σ, r, hr, he, hvel⟩ := exists_velocity_of_path hG hc' hci hcv
      (q := fun u => (u, (0 : ℝ))) (t := s) (by simp)
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))) (by simp) (.of_forall hcr)
    exact ⟨σ, r, hr, he, hvel⟩
  · rw [image_comp, hΨ.bijOn.image_eq]
    exact image_mono fun p hp => hp.1

end FloerTheory.TorsionNonvanishing

end
