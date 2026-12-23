import Canon.InstantonFloer.Closed.Connection
import Canon.InstantonFloer.UnitQuaternion
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.Manifold.FrameStokes

/-!
# The degree integral is additive

For gauge transformations `g`, `h` put `α = g⁻¹ dg` and `β = dh h⁻¹`.  The logarithmic derivative
of `g h` is `h⁻¹ (α + β) h`, and the Maurer-Cartan equations make the mixed terms of the triple
product of `α + β` the divergence of `⟨α ∧ β⟩`, whose integral vanishes on a closed manifold.

* `InstantonFloer.Closed.integral_tripleProduct_mul`: additivity.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- Conjugation by a unit keeps the inner product. -/
theorem inner_star_mul_mul {p : ℍ[ℝ]} (hp : p * star p = 1) (hp' : star p * p = 1) (u v : ℍ[ℝ]) :
    ⟪star p * u * p, star p * v * p⟫ = ⟪u, v⟫ := by
  rw [Quaternion.inner_def, Quaternion.inner_def]
  simp only [star_mul, star_star, mul_assoc]
  rw [show star p * (u * (p * (star p * (star v * p)))) = star p * (u * star v) * p by
    rw [← mul_assoc p (star p), hp, one_mul, mul_assoc, mul_assoc],
    re_star_mul_mul hp']

/-- The triple product is unchanged by conjugation with a unit. -/
theorem tripleProduct_conj {p : ℍ[ℝ]} (hp : p * star p = 1) (hp' : star p * p = 1)
    (u v w : ℍ[ℝ]) :
    ⟪star p * u * p, (star p * v * p) * (star p * w * p)⟫ = ⟪u, v * w⟫ := by
  rw [show (star p * v * p) * (star p * w * p) = star p * (v * w) * p by
    simp only [mul_assoc]
    rw [← mul_assoc p (star p), hp, one_mul], inner_star_mul_mul hp hp']

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- For one-forms with smooth real components the integral of `η ∧ dμ - μ ∧ dη` vanishes, and
the integrand is continuous. -/
theorem integral_sum_mul_frameCurl_sub_eq_zero {η μ : Fin 3 → M → ℝ}
    (hη : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (η l)) (hμ : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (μ l)) :
    Integrable (fun x => ∑ k, η k x * Manifold.frameCurl e.isFrame μ k x -
        ∑ k, μ k x * Manifold.frameCurl e.isFrame η k x) (Manifold.frameVolume e.toFun) ∧
      ∫ x, (∑ k, η k x * Manifold.frameCurl e.isFrame μ k x -
        ∑ k, μ k x * Manifold.frameCurl e.isFrame η k x) ∂Manifold.frameVolume e.toFun = 0 := by
  have hW : ∀ i : Fin 3, ContMDiff (𝓡 3) 𝓘(ℝ) 1
      fun y => μ (i + 1) y * η (i + 2) y - μ (i + 2) y * η (i + 1) y := fun i =>
    ((((hμ _).mul (hη _)).sub ((hμ _).mul (hη _))).of_le (by simp))
  have hint : ∀ i : Fin 3, Integrable (fun x =>
      Manifold.frameDeriv e.toFun i (fun y => μ (i + 1) y * η (i + 2) y - μ (i + 2) y * η (i + 1) y) x
        + Manifold.frameDivergence e.isFrame i x • (μ (i + 1) x * η (i + 2) x -
          μ (i + 2) x * η (i + 1) x)) (Manifold.frameVolume e.toFun) := fun i =>
    Manifold.integrable_frameDeriv_add_frameDivergence_smul e.isFrame i (hW i)
      (HasCompactSupport.of_compactSpace _)
  have hpt := fun x => Manifold.sum_mul_frameCurl_sub e.isFrame (x := x)
    (fun l => ((hη l) x).mdifferentiableAt (by simp))
    (fun l => ((hμ l) x).mdifferentiableAt (by simp))
  simp only [hpt, ← smul_eq_mul (a := Manifold.frameDivergence e.isFrame _ _)]
  refine ⟨integrable_finsetSum _ fun i _ => hint i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hint i]
  exact Finset.sum_eq_zero fun i _ =>
    Manifold.integral_frameDeriv_add_frameDivergence_smul e.isFrame i (hW i)
      (HasCompactSupport.of_compactSpace _)

/-- **Additivity of the degree integral**: the integral of the triple product of the logarithmic
derivative of `g h` is the sum of those of `g` and of `h`. -/
theorem integral_tripleProduct_mul {g h : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (hh : h ∈ gaugeGroup M) :
    ∫ x, ⟪(g x * h x)⁻¹ * e.deriv 0 (fun y => g y * h y) x,
        ((g x * h x)⁻¹ * e.deriv 1 (fun y => g y * h y) x) *
          ((g x * h x)⁻¹ * e.deriv 2 (fun y => g y * h y) x)⟫ ∂Manifold.frameVolume e.toFun =
      (∫ x, ⟪(g x)⁻¹ * e.deriv 0 g x, ((g x)⁻¹ * e.deriv 1 g x) * ((g x)⁻¹ * e.deriv 2 g x)⟫
          ∂Manifold.frameVolume e.toFun) +
        ∫ x, ⟪(h x)⁻¹ * e.deriv 0 h x, ((h x)⁻¹ * e.deriv 1 h x) * ((h x)⁻¹ * e.deriv 2 h x)⟫
          ∂Manifold.frameVolume e.toFun := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set α : Fin 3 → M → ℍ[ℝ] := fun a x => star (g x) * e.deriv a g x with hα
  set β : Fin 3 → M → ℍ[ℝ] := fun a x => e.deriv a h x * star (h x) with hβ
  have hmul : ∀ {p q : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => p y * q y :=
    fun hp hq => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).isBoundedBilinearMap.contDiff.comp_contMDiff
      (hp.prodMk_space hq)
  have hαs : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (α a) := fun a =>
    hmul (star_mem_gaugeGroup hg).1 (e.contMDiff_deriv a hg.1)
  have hβs : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (β a) := fun a =>
    hmul (e.contMDiff_deriv a hh.1) (star_mem_gaugeGroup hh).1
  have hαre : ∀ a x, (α a x).re = 0 := fun a x => re_star_mul_deriv e hg a x
  have hβre : ∀ a x, (β a x).re = 0 := fun a x => by
    have h1 := re_star_mul_deriv e hh a x
    simp only [hβ, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star] at h1 ⊢
    linarith
  -- the Maurer-Cartan equations
  let curl : Fin 3 → (Fin 3 → M → ℍ[ℝ]) → M → ℍ[ℝ] := fun k v x =>
    e.deriv (k + 1) (v (k + 2)) x - e.deriv (k + 2) (v (k + 1)) x -
      ∑ l, Manifold.structureFunction e.isFrame (k + 1) (k + 2) l x • v l x
  have hαeq : gaugeTransform e g 0 = α := by
    funext a x
    simp [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg, hα]
  have hαcurl : ∀ k x, curl k α x = -⁅α (k + 1) x, α (k + 2) x⁆ := fun k x => by
    have h0 := congrFun (congrFun (starCurvature_gaugeTransform_zero e hg) k) x
    rw [hαeq] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hβcurl : ∀ k x, curl k β x = ⁅β (k + 1) x, β (k + 2) x⁆ := fun k x => by
    have hβeq : gaugeTransform e (fun y => star (h y)) 0 = fun a y => -β a y := by
      funext a y
      simp only [gaugeTransform, Pi.zero_apply, mul_zero, zero_mul, zero_add]
      rw [inv_eq_star_of_mem_gaugeGroup (star_mem_gaugeGroup hh), star_star,
        deriv_star_of_mem_gaugeGroup e hh, mul_neg, ← mul_assoc, ← mul_assoc,
        mul_star_of_mem_gaugeGroup hh, one_mul]
    have h0 := congrFun (congrFun (starCurvature_gaugeTransform_zero e (star_mem_gaugeGroup hh)) k) x
    rw [hβeq] at h0
    have hn : ∀ a l, e.deriv a (fun y => -β l y) x = -e.deriv a (β l) x := fun a l =>
      Manifold.frameDeriv_clm_apply e.toFun a (-ContinuousLinearMap.id ℝ ℍ[ℝ])
        ((hβs l x).mdifferentiableAt (by simp))
    simp only [starCurvature, hn, Pi.zero_apply, smul_neg, Finset.sum_neg_distrib, Ring.lie_def,
      neg_mul, mul_neg, neg_neg] at h0
    simp only [curl, Ring.lie_def]
    rw [← sub_eq_zero, ← neg_eq_zero, ← h0]
    abel
  -- the three real components
  let C : Fin 3 → ℍ[ℝ] →L[ℝ] ℝ := fun c => innerSL ℝ (SingularInstanton.imUnit c)
  have hC : ∀ c, ∀ v : ℍ[ℝ], C c v = ![v.imI, v.imJ, v.imK] c := fun c v => by
    rw [show C c v = ⟪SingularInstanton.imUnit c, v⟫ from rfl, Quaternion.inner_def,
      Quaternion.re_mul]
    fin_cases c <;> simp [SingularInstanton.imUnit]
  have hcurl : ∀ (c : Fin 3) (v : Fin 3 → M → ℍ[ℝ]), (∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (v a)) →
      ∀ k x, Manifold.frameCurl e.isFrame (fun l y => C c (v l y)) k x = C c (curl k v x) := by
    intro c v hv k x
    have hd : ∀ a l, Manifold.frameDeriv e.toFun a (fun y => C c (v l y)) x =
        C c (e.deriv a (v l) x) := fun a l =>
      Manifold.frameDeriv_clm_apply e.toFun a (C c) ((hv l x).mdifferentiableAt (by simp))
    simp [Manifold.frameCurl, curl, hd, map_sum]
  have hstokes := fun c => integral_sum_mul_frameCurl_sub_eq_zero e
    (η := fun l y => C c (α l y)) (μ := fun l y => C c (β l y))
    (fun l => (C c).contMDiff.comp (hαs l)) (fun l => (C c).contMDiff.comp (hβs l))
  -- the pointwise identity
  let T : (Fin 3 → ℍ[ℝ]) → ℝ := fun v => ⟪v 0, v 1 * v 2⟫
  have hid : ∀ x, T (fun a => α a x + β a x) = T (fun a => α a x) + T (fun a => β a x) +
      (1 / 2) * ∑ c, (∑ k, C c (α k x) * Manifold.frameCurl e.isFrame (fun l y => C c (β l y)) k x -
        ∑ k, C c (β k x) * Manifold.frameCurl e.isFrame (fun l y => C c (α l y)) k x) := by
    intro x
    simp only [hcurl _ α hαs, hcurl _ β hβs, hαcurl, hβcurl]
    simp only [hC, T, Fin.sum_univ_three, Quaternion.inner_def, Ring.lie_def]
    simp [hαre, hβre]
    ring
  have hconj : ∀ x, ⟪(g x * h x)⁻¹ * e.deriv 0 (fun y => g y * h y) x,
        ((g x * h x)⁻¹ * e.deriv 1 (fun y => g y * h y) x) *
          ((g x * h x)⁻¹ * e.deriv 2 (fun y => g y * h y) x)⟫ = T (fun a => α a x + β a x) := by
    intro x
    have he : ∀ a, (g x * h x)⁻¹ * e.deriv a (fun y => g y * h y) x =
        star (h x) * (α a x + β a x) * h x := fun a => by
      rw [e.deriv_fun_mul a (mdifferentiableAt_of_mem_gaugeGroup hg x)
        (mdifferentiableAt_of_mem_gaugeGroup hh x), mul_inv_rev,
        inv_eq_star_of_mem_gaugeGroup hg, inv_eq_star_of_mem_gaugeGroup hh]
      simp only [hα, hβ, mul_add, add_mul, mul_assoc, star_mul_of_mem_gaugeGroup hh, mul_one]
      rw [← mul_assoc (star (g x)) (g x), star_mul_of_mem_gaugeGroup hg, one_mul, add_comm]
    rw [he, he, he, tripleProduct_conj (mul_star_of_mem_gaugeGroup hh x)
      (star_mul_of_mem_gaugeGroup hh x)]
  have hTh : ∀ x, ⟪(h x)⁻¹ * e.deriv 0 h x, ((h x)⁻¹ * e.deriv 1 h x) *
      ((h x)⁻¹ * e.deriv 2 h x)⟫ = T (fun a => β a x) := by
    intro x
    have he : ∀ a, (h x)⁻¹ * e.deriv a h x = star (h x) * β a x * h x := fun a => by
      simp only [hβ, inv_eq_star_of_mem_gaugeGroup hh, mul_assoc, star_mul_of_mem_gaugeGroup hh,
        mul_one]
    rw [he, he, he, tripleProduct_conj (mul_star_of_mem_gaugeGroup hh x)
      (star_mul_of_mem_gaugeGroup hh x)]
  have hTg : ∀ x, ⟪(g x)⁻¹ * e.deriv 0 g x, ((g x)⁻¹ * e.deriv 1 g x) *
      ((g x)⁻¹ * e.deriv 2 g x)⟫ = T (fun a => α a x) := fun x => by
    simp [T, hα, inv_eq_star_of_mem_gaugeGroup hg]
  have hcT : ∀ v : Fin 3 → M → ℍ[ℝ], (∀ a, Continuous (v a)) →
      Integrable (fun x => T fun a => v a x) (Manifold.frameVolume e.toFun) := fun v hv =>
    ((hv 0).inner ((hv 1).mul (hv 2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ha := hcT α fun a => (hαs a).continuous
  have hb := hcT β fun a => (hβs a).continuous
  have hd := (integrable_finsetSum (Finset.univ (α := Fin 3)) fun c _ => (hstokes c).1).const_mul
    (1 / 2 : ℝ)
  have e1 := integral_add (ha.add hb) hd
  have e2 := integral_add ha hb
  simp only [Pi.add_apply] at e1
  simp only [hconj, hTh, hTg, hid]
  rw [e1, e2, integral_const_mul, integral_finsetSum _ fun c _ => (hstokes c).1]
  simp [fun c => (hstokes c).2]

end InstantonFloer.Closed
