/-
The square of a trivialisation up to sign and its degree.
-/
import Canon.Lemmas.InstantonFloer.Closed.ChernSimonsGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.TrivialCurvature

/-!
# Squares of trivialisations

Rotations of the quaternions which trivialise a connection on a closed three-manifold need not lift
to unit quaternions, but their squares do: the square of the rotation by `p` determines `p²`.  The
degree of the square is twice the integral of `⟨β₀, β₁ β₂⟩` for the connection `β`.

## Main results

* `FurtherProofs.PropertyP.IsTrivialisation.exists_mem_gaugeGroup`: the square.
* `FurtherProofs.PropertyP.IsTrivialisation.gaugeDegree_eq`: its degree.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open SingularInstanton (imUnit)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The square of a unit quaternion in terms of the conjugation by it. -/
theorem mul_self_eq_sum {p : ℍ[ℝ]} (hp : ‖p‖ = 1) :
    p * p = -(2⁻¹ : ℝ) • (1 + ∑ c, p * imUnit c * p⁻¹ * imUnit c) := by
  have h1 : p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hp, mul_one]
  have hc : ∀ c, (imUnit c).re = 0 ∧ (imUnit c).imI = ![1, 0, 0] c ∧
    (imUnit c).imJ = ![0, 1, 0] c ∧ (imUnit c).imK = ![0, 0, 1] c := fun c => by
      fin_cases c <;> exact ⟨rfl, rfl, rfl, rfl⟩
  rw [← star_eq_inv_of_norm hp, Fin.sum_univ_three]
  ext <;> simp [hc]
  · linear_combination -(1 / 2 : ℝ) * h1
  · ring
  · ring
  · ring

/-- The derivative of the square. -/
theorem mul_add_eq_sum {p b : ℍ[ℝ]} (hp : ‖p‖ = 1) (hb : b.re = 0) :
    p * (b * p + p * b) = -(2⁻¹ : ℝ) • ∑ c, p * ⁅b, imUnit c⁆ * p⁻¹ * imUnit c := by
  have hc : ∀ c, (imUnit c).re = 0 ∧ (imUnit c).imI = ![1, 0, 0] c ∧
    (imUnit c).imJ = ![0, 1, 0] c ∧ (imUnit c).imK = ![0, 0, 1] c := fun c => by
      fin_cases c <;> exact ⟨rfl, rfl, rfl, rfl⟩
  rw [← star_eq_inv_of_norm hp, Fin.sum_univ_three]
  ext <;> simp [hc, hb, Ring.lie_def] <;> ring

open InstantonFloer.Closed

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {G : Type*} [CommGroup G] [MulAction G N] {q : G → ℍ[ℝ]}
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {β : Fin 3 → N → ℍ[ℝ]}
  {T : N → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

namespace IsTrivialisation

variable (h : IsTrivialisation (𝓡 3) f.toFun q β univ T)
include h

theorem contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ T := contMDiffOn_univ.1 h.contMDiffOn

/-- **The square of a trivialisation** is the conjugation by a gauge transformation. -/
theorem exists_mem_gaugeGroup (hβ : ∀ l x, (β l x).re = 0) (hq : ∀ c, q c ≠ 0) :
    ∃ g ∈ InstantonFloer.Closed.gaugeGroup N,
      (∀ (c : G) (x : N), g (c • x) * q c = q c * g x) ∧
      (∀ x v, T x (T x v) = g x * v * star (g x)) ∧
      gaugeTransform f.toFun g (fun l x => -T x (β l x)) = β := by
  let L : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) →L[ℝ] ℍ[ℝ] := -(2⁻¹ : ℝ) • ∑ c,
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imUnit c) ∘L ContinuousLinearMap.apply ℝ ℍ[ℝ] (imUnit c)
  have hL : ∀ R, L R = -(2⁻¹ : ℝ) • ∑ c, R (imUnit c) * imUnit c := fun R => by
    simp [L]
  let g : N → ℍ[ℝ] := fun x => -(2⁻¹ : ℝ) • 1 + L (T x)
  have hg : ∀ x p, ‖p‖ = 1 → (∀ v, T x v = p * v * p⁻¹) → g x = p * p := fun x p hp hT => by
    rw [mul_self_eq_sum hp, smul_add]
    simp only [g, hL, hT]
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g := contMDiff_const.add (L.contMDiff.comp h.contMDiff)
  have hgn : ∀ x, ‖g x‖ = 1 := fun x => by
    obtain ⟨p, hp, hT⟩ := h.exists_eq x (mem_univ x)
    rw [hg x p hp hT, norm_mul, hp, one_mul]
  refine ⟨g, ⟨hgs, hgn⟩, fun c x => ?_, fun x v => ?_, funext fun l => funext fun x => ?_⟩
  · obtain ⟨p, hp, hT⟩ := h.exists_eq x (mem_univ x)
    rw [hg x p hp hT, hg (c • x) (q c * p * (q c)⁻¹) (by simp [hp, hq c]) fun v => ?_]
    · simp only [mul_assoc, inv_mul_cancel_left₀ (hq c), inv_mul_cancel₀ (hq c), mul_one]
    · have h1 := h.smul_eq c x (mem_univ x) ((q c)⁻¹ * v * q c)
      rw [hT] at h1
      simpa [mul_assoc, hq c] using h1
  · obtain ⟨p, hp, hT⟩ := h.exists_eq x (mem_univ x)
    rw [star_eq_inv_of_norm (hgn x), hg x p hp hT, hT, hT]
    simp [mul_assoc]
  · obtain ⟨p, hp, hT⟩ := h.exists_eq x (mem_univ x)
    have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
    have hd := (h.contMDiff x).mdifferentiableAt (by simp)
    have h1 : frameDeriv f.toFun l g x = p * (β l x * p + p * β l x) := by
      have h2 : frameDeriv f.toFun l g x = L (frameDeriv f.toFun l T x) := by
        have h3 := frameDeriv_fun_add f.toFun l (f := fun _ => -(2⁻¹ : ℝ) • (1 : ℍ[ℝ]))
          (g := fun y => L (T y)) mdifferentiableAt_const
            ((L.contMDiff.comp h.contMDiff x).mdifferentiableAt (by simp))
        rw [frameDeriv_fun_const, zero_add, frameDeriv_clm_apply f.toFun l L hd] at h3
        exact h3
      have h3 : ∀ v, frameDeriv f.toFun l T x v = T x ⁅β l x, v⁆ := fun v => by
        rw [← h.frameDeriv_eq l x (mem_univ x)]
        exact (frameDeriv_clm_apply f.toFun l (ContinuousLinearMap.apply ℝ ℍ[ℝ] v) hd).symm
      rw [mul_add_eq_sum hp (hβ l x), h2, hL]
      simp only [h3, hT]
    show (g x)⁻¹ * -T x (β l x) * g x + (g x)⁻¹ * frameDeriv f.toFun l g x = β l x
    rw [h1, hg x p hp hT, hT]
    simp [mul_assoc, mul_add, hp0]

end IsTrivialisation

variable [MeasurableSpace N] [BorelSpace N]

/-- The Chern-Simons functional of a flat connection. -/
theorem chernSimons_eq_of_starCurvature_eq_zero (hβ : ∀ a x, (β a x).re = 0)
    (hF : starCurvature f β = 0) : chernSimons f β = (2 * Real.pi ^ 2)⁻¹ *
      ∫ y, ⟪β 0 y, β 1 y * β 2 y⟫ ∂frameVolume f.toFun := by
  have h2 : ∀ x, ∑ a, ⟪β a x, (starCurvature f β - (1 / 3 : ℝ) • fun a x =>
      ⁅β (a + 1) x, β (a + 2) x⁆) a x⟫ = -2 * ⟪β 0 x, β 1 x * β 2 x⟫ := fun x => by
    have h3 : ∀ a, ⟪β a x, (starCurvature f β - (1 / 3 : ℝ) • fun a x =>
        ⁅β (a + 1) x, β (a + 2) x⁆) a x⟫ = -(1 / 3 : ℝ) * ⟪β a x, ⁅β (a + 1) x, β (a + 2) x⁆⟫ :=
      fun a => by
        rw [hF, zero_sub, Pi.neg_apply, Pi.neg_apply, inner_neg_right, Pi.smul_apply, Pi.smul_apply,
          inner_smul_right, neg_mul]
    rw [Finset.sum_congr rfl fun a _ => h3 a]
    simp only [Fin.sum_univ_three, Ring.lie_def, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl, zero_add]
    simp [Quaternion.inner_def, hβ]
    ring
  rw [chernSimons, l2Inner]
  simp only [h2, integral_const_mul]
  ring

/-- The degree of the square. -/
theorem IsTrivialisation.gaugeDegree_eq [T2Space N] [CompactSpace N]
    (h : IsTrivialisation (𝓡 3) f.toFun q β univ T)
    (hβ : InstantonFloer.Closed.IsConnection β) {g : N → ℍ[ℝ]}
    (hg : g ∈ InstantonFloer.Closed.gaugeGroup N)
    (hgβ : gaugeTransform f.toFun g (fun l x => -T x (β l x)) = β) :
    gaugeDegree f g = 2 * ((2 * Real.pi ^ 2)⁻¹ *
      ∫ y, ⟪β 0 y, β 1 y * β 2 y⟫ ∂frameVolume f.toFun) := by
  have hT := contMDiffOn_univ.1 h.contMDiffOn
  set A : Fin 3 → N → ℍ[ℝ] := fun l x => -T x (β l x) with hA
  have hA' : InstantonFloer.Closed.IsConnection A := fun l => ⟨(ContDiff.comp_contMDiff
    (g := fun z : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) × ℍ[ℝ] => z.1 z.2) (contDiff_fst.clm_apply contDiff_snd)
      (hT.prodMk_space (hβ l).1)).neg, fun x => by
        obtain ⟨p, hp, hpT⟩ := h.exists_eq x (mem_univ x)
        have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
        rw [Quaternion.re_neg, hpT, re_mul_comm, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul,
          (hβ l).2, neg_zero]⟩
  have h1 : starCurvature f β = 0 := funext fun a => funext fun x =>
    h.curvature_eq_zero f.isFrame (fun i => (hβ i).1) (fun i => (hβ i).2) (a + 1) (a + 2) x
  have h2 := chernSimons_gaugeTransform f hA' hg
  have h3 : InstantonFloer.Closed.gaugeTransform f g A = β := hgβ
  have h5 : starCurvature f A = 0 := funext fun a => funext fun x => by
    have h4 := starCurvature_gaugeTransform f hg hA' a x
    have hg0 : g x ≠ 0 := norm_ne_zero_iff.1 (by rw [hg.2 x]; exact one_ne_zero)
    rw [h3, h1] at h4
    simpa [hg0] using h4.symm
  rw [h3, chernSimons_eq_of_starCurvature_eq_zero (fun a => (hβ a).2) h1,
    chernSimons_eq_of_starCurvature_eq_zero (fun a => (hA' a).2) h5] at h2
  have h4 : ∀ y, ⟪A 0 y, A 1 y * A 2 y⟫ = -⟪β 0 y, β 1 y * β 2 y⟫ := fun y => by
    obtain ⟨p, hp, hpT⟩ := h.exists_eq y (mem_univ y)
    have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
    have h5 := inner_conj (u := p⁻¹) (by simp [hp]) (β 0 y) (β 1 y * β 2 y)
    rw [← h5, inv_inv]
    simp [hA, hpT, mul_assoc, hp0]
  simp only [h4, integral_neg] at h2
  linarith

end FurtherProofs.PropertyP
