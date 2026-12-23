/-
The first variation of the holonomy of untwisted connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CircleStabilizer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.Near
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Bivector

/-!
# Untwisted connections near an untwisted connection

If the holonomies of two near connections along the core of a solid torus are both `1` or `-1`, the
pairing of their difference with a parallel section, integrated against a vector field without
divergence inside the solid torus, is of second order.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_abs_integral_le_of_not_hasTwist`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

/-- Imaginary quaternions are commutators. -/
private theorem exists_lie_eq {c : ℍ[ℝ]} (hc : c.re = 0) :
    ∃ p q : ℍ[ℝ], ⁅p, q⁆ = c := by
  simp only [Ring.lie_def]
  by_cases h : c.imI ^ 2 + c.imJ ^ 2 = 0
  · have h1 : c.imI = 0 := by nlinarith [sq_nonneg c.imI, sq_nonneg c.imJ]
    have h2 : c.imJ = 0 := by nlinarith [sq_nonneg c.imI, sq_nonneg c.imJ]
    obtain ⟨p, a1, a2, a3, a4⟩ : ∃ p : ℍ[ℝ], p.re = 0 ∧ p.imI = c.imK / 2 ∧ p.imJ = 0 ∧ p.imK = 0 :=
      ⟨⟨0, c.imK / 2, 0, 0⟩, rfl, rfl, rfl, rfl⟩
    obtain ⟨q, b1, b2, b3, b4⟩ : ∃ q : ℍ[ℝ], q.re = 0 ∧ q.imI = 0 ∧ q.imJ = 1 ∧ q.imK = 0 :=
      ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨p, q, ?_⟩
    ext <;> simp [a1, a2, a3, a4, b1, b2, b3, b4, hc, h1, h2]
  · obtain ⟨q, b1, b2, b3, b4⟩ :
        ∃ q : ℍ[ℝ], q.re = 0 ∧ q.imI = -c.imJ ∧ q.imJ = c.imI ∧ q.imK = 0 :=
      ⟨⟨0, -c.imJ, c.imI, 0⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨(-(2 * (c.imI ^ 2 + c.imJ ^ 2))⁻¹ : ℝ) • (c * q), q, ?_⟩
    ext <;> simp [b1, b2, b3, b4, hc] <;> field_simp <;> ring

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {T : MetricFrame (𝓡 3) N 3} {F : QuaternionBundle T}
  {τ : Circle × ℂ → N} {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {r r' : ℝ}

/-- **Parallel sections for near connections** over a solid torus are near each other. -/
theorem exists_norm_sub_le_of_not_hasTwist (hτ : IsTube τ) (hr : 0 < r) (hr' : r < r')
    (hX : F.IsConnection X) (hX' : ¬ F.HasTwist (τ '' {p | ‖p.2‖ < r'}) X) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ A m, F.IsConnection A → (∀ y, ‖A y - X y‖ ≤ m) → ∀ g g' : N → ℍ[ℝ],
      (∀ y ∈ τ '' {p | ‖p.2‖ < r'}, F.IsSmoothAt g y ∧ F.covForm A g y = 0) →
      (∀ y ∈ τ '' {p | ‖p.2‖ < r'}, F.IsSmoothAt g' y ∧ F.covForm X g' y = 0) →
        g (τ (1, 0)) = g' (τ (1, 0)) →
          ∀ p, ‖p.2‖ ≤ r → ‖g (τ p) - g' (τ p)‖ ≤ D * (m * ‖g (τ (1, 0))‖) := by
  have := TubeCover.simplyConnectedSpace (hr.trans hr')
  have hf := hτ.isLocalHomeomorph_tubeCover (b := r')
  have hK : IsCompact {x : TubeCover r' | x.1.1 ∈ Icc (-Real.pi) Real.pi ∧ ‖x.1.2‖ ≤ r} := by
    rw [Subtype.isCompact_iff]
    convert (isCompact_Icc (a := -Real.pi) (b := Real.pi)).prod (isCompact_closedBall (0 : ℂ) r)
    ext q
    rw [mem_prod, mem_closedBall_zero_iff]
    exact ⟨fun ⟨x, hx, hxq⟩ => hxq ▸ hx, fun h => ⟨⟨q, h.2.trans_lt hr'⟩, h, rfl⟩⟩
  obtain ⟨D, hD, h⟩ := T.exists_abs_inner_sub_le hf hK
  refine ⟨D, hD, fun A m hA hm g g' hg hg' h0 p hp => ?_⟩
  let x₀ : TubeCover r' := ⟨(0, 0), by simpa using hr.trans hr'⟩
  have hx₀ : tubeCover τ x₀ = τ (1, 0) := by simp [tubeCover, x₀]
  let x : TubeCover r' := ⟨(Complex.arg p.1, p.2), hp.trans_lt hr'⟩
  have hx : tubeCover τ x = τ p := congrArg (fun c => τ (c, p.2)) (Circle.exp_arg p.1)
  obtain ⟨e, he, hex⟩ := exists_parallel_of_not_hasTwist (hτ.isOpen_image r')
    (hτ.isPreconnected_image (hr.trans hr')) hX hX' ⟨p, hp.trans_lt hr', rfl⟩ (g (τ p) - g' (τ p))
  have hxK : x.1.1 ∈ Icc (-Real.pi) Real.pi ∧ ‖x.1.2‖ ≤ r :=
    ⟨⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, hp⟩
  have hx₀K : x₀.1.1 ∈ Icc (-Real.pi) Real.pi ∧ ‖x₀.1.2‖ ≤ r := by simp [x₀, Real.pi_nonneg, hr.le]
  have hg := isParallelAlong_tubeCover hτ hA hg
  have he := isParallelAlong_tubeCover hτ hX he
  have h1 := h F A X hA hX _ _ m hg he (fun _ => hm _) x hxK x₀ hx₀K
  have h2 := h F X X hX hX _ _ 0 (isParallelAlong_tubeCover hτ hX hg') he (fun _ => by simp) x hxK
    x₀ hx₀K
  have h3 := hg.norm_eq hf x x₀
  simp only [Function.comp_apply, hx, hx₀, h0, zero_mul, mul_zero] at h1 h2 h3
  rw [abs_nonpos_iff, sub_eq_zero] at h2
  rw [← h2, ← inner_sub_left, hex, real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity),
    h3] at h1
  rw [h0]
  by_cases h4 : ‖g (τ p) - g' (τ p)‖ = 0
  · rw [h4]
    have := (norm_nonneg _).trans (hm (τ p))
    positivity
  · refine le_of_mul_le_mul_right (le_of_eq_of_le (pow_two _).symm (h1.trans_eq ?_))
      ((norm_nonneg _).lt_of_ne' h4)
    ring

variable [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]

/-- **Untwisted connections** leave an untwisted one in directions in which the integral against a
divergence free vector field vanishes. -/
theorem exists_abs_integral_le_of_not_hasTwist (hτ : IsTube τ) (hr : 0 < r)
    (hr' : r < r') (hX : F.IsConnection X) (hX' : ¬ F.HasTwist (τ '' {p | ‖p.2‖ < r'}) X)
    {γ : N → ℍ[ℝ]} (hγ : F.IsSmooth γ) (hγ0 : ∀ y, (γ y).re = 0)
    (hγ' : ∀ p, ‖p.2‖ < r' → F.covForm X γ (τ p) = 0) {j : N → PiLp 2 fun _ : Fin 3 => ℝ}
    (hj : (MetricBundle.trivial T ℝ).forms.IsSmooth j) (hj0 : ∀ y ∉ τ '' {p | ‖p.2‖ ≤ r}, j y = 0)
    (hj' : (MetricBundle.trivial T ℝ).divergence j = 0) : ∃ C, ∀ A m, F.IsConnection A →
      (∀ y, ‖A y - X y‖ ≤ m) → ¬ F.HasTwist (τ '' {p | ‖p.2‖ < r'}) A →
        |∫ y, ∑ i, j y i * ⟪A y i - X y i, γ y⟫ ∂T.volume| ≤ C * m ^ 2 := by
  obtain ⟨D, hD, h⟩ := exists_norm_sub_le_of_not_hasTwist hτ hr hr' hX hX'
  obtain ⟨q, p, hpq⟩ := exists_lie_eq (hγ0 (τ (1, 0)))
  set O := τ '' {p | ‖p.2‖ < r'}
  have hO : IsOpen O := hτ.isOpen_image r'
  have hOc : IsPreconnected O := hτ.isPreconnected_image (hr.trans hr')
  have h0 : τ (1, 0) ∈ O := ⟨(1, 0), by simpa using hr.trans hr', rfl⟩
  obtain ⟨f, hf, hf0⟩ := exists_parallel_of_not_hasTwist hO hOc hX hX' h0 p
  obtain ⟨g', hg', hg0'⟩ := exists_parallel_of_not_hasTwist hO hOc hX hX' h0 q
  set G := F.recentre hX.1
  have hG (f : N → ℍ[ℝ]) : G.gradient f = F.covForm X f := gradient_recentre hX.1 f
  have hGd {f : N → ℍ[ℝ]} {y : N} (h : F.covForm X f y = 0) (i : Fin 3) : G.deriv i f y = 0 := by
    rw [← hG] at h
    exact congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) h
  -- the given section is a commutator
  have hγf (y : N) (hy : y ∈ O) : γ y = ⁅g' y, f y⁆ := by
    refine MetricBundle.eqOn_of_isParallelAt (F := G.toMetricBundle) (t := fun y => ⁅g' y, f y⁆) hO
      hOc (fun y hy => ?_) (fun y hy => ?_) h0 (by rw [hg0', hf0, hpq]) hy
    · obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨hγ.isSmoothAt _, by rw [hG, hγ' z hz]⟩
    · have h1 : G.IsSmoothAt g' y := (hg' y hy).1
      have h2 : G.IsSmoothAt f y := (hf y hy).1
      refine ⟨G.isParallelPairing_lie.isSmoothAt h1 h2, PiLp.ext fun i =>
        (G.isParallelPairing_lie.deriv h1.isDiffAt h2.isDiffAt i).trans ?_⟩
      rw [hGd (hg' y hy).2, hGd (hf y hy).2, map_zero, map_zero, LinearMap.zero_apply, add_zero]
      rfl
  have hfp (y : N) (hy : y ∈ O) : ‖f y‖ = ‖p‖ := hf0 ▸ MetricBundle.norm_eq_of_deriv_eq_zero
    (F := G.toMetricBundle) hO hOc (fun y hy => (hf y hy).1.isDiffAt)
      (fun y hy i => hGd (hf y hy).2 i) hy h0
  refine ⟨∫ y, ‖j y‖ * (6 * D * ‖q‖ * ‖p‖) ∂T.volume, fun A m hA hm hA' => ?_⟩
  obtain ⟨g, hg, hg0⟩ := exists_parallel_of_not_hasTwist hO hOc hA hA' h0 q
  have hgg' := h A m hA hm g g' hg hg' (hg0.trans hg0'.symm)
  -- smooth sections which are parallel near the support of the vector field
  have hK := (hτ.isCompact_image r).isClosed
  have hKO : τ '' {p | ‖p.2‖ ≤ r} ⊆ O := image_mono fun p hp => lt_of_le_of_lt hp hr'
  obtain ⟨f₁, hf₁, hff₁⟩ := MetricBundle.exists_isSmooth_eventuallyEq (F := G.toMetricBundle) hK hO
    hKO fun y hy => (hf y hy).1
  obtain ⟨g₁, hg₁, hgg₁⟩ := MetricBundle.exists_isSmooth_eventuallyEq (F := G.toMetricBundle) hK hO
    hKO fun y hy => (hg y hy).1
  have hφ := G.isParallelPairing_inner.isSmooth hf₁ hg₁
  have hφj := (MetricBundle.trivial T ℝ).integral_inner_divergence hφ hj
    (.inl (HasCompactSupport.of_compactSpace _))
  simp only [hj', Pi.zero_apply, inner_zero_right, integral_zero] at hφj
  have hpt (y : N) : ‖(∑ i, j y i * ⟪A y i - X y i, γ y⟫) +
      ⟪(MetricBundle.trivial T ℝ).gradient (fun y => innerₗ ℍ[ℝ] (f₁ y) (g₁ y)) y, j y⟫‖ ≤
        ‖j y‖ * (6 * D * ‖q‖ * ‖p‖) * m ^ 2 := by
    by_cases hy : y ∈ τ '' {p | ‖p.2‖ ≤ r}
    · have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm y)
      have h1 (i : Fin 3) : (MetricBundle.trivial T ℝ).gradient
          (fun y => innerₗ ℍ[ℝ] (f₁ y) (g₁ y)) y i = -⟪⁅g y, f y⁆, A y i - X y i⟫ := by
        have h1 := hgg₁ y hy
        have h2 := hff₁ y hy
        have h3 : F.covForm X g y i = ⁅g y, A y i - X y i⁆ := by
          have h4 : F.covForm A g y i = 0 := congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i)
            (hg y (hKO hy)).2
          rw [← sub_zero (F.covForm X g y i), ← h4, covForm_apply, covForm_apply]
          simp only [Ring.lie_def]
          noncomm_ring
        refine (G.isParallelPairing_inner.deriv (hf₁.isDiffAt y) (hg₁.isDiffAt y) i).trans ?_
        rw [MetricBundle.deriv_congr_of_eventuallyEq h1,
          MetricBundle.deriv_congr_of_eventuallyEq h2, hGd (hf y (hKO hy)).2, map_zero,
          LinearMap.zero_apply, zero_add, h2.self_of_nhds, inner_lie_left, neg_neg, ← h3, ← hG]
        rfl
      have h2 : (∑ i, j y i * ⟪A y i - X y i, γ y⟫) + ⟪(MetricBundle.trivial T ℝ).gradient
          (fun y => innerₗ ℍ[ℝ] (f₁ y) (g₁ y)) y, j y⟫ =
            ∑ i, j y i * ⟪⁅g' y - g y, f y⁆, A y i - X y i⟫ := by
        rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h2 : ⁅g' y - g y, f y⁆ = ⁅g' y, f y⁆ - ⁅g y, f y⁆ := by
          simp only [Ring.lie_def]
          noncomm_ring
        rw [h1, hγf y (hKO hy), real_inner_comm, h2, inner_sub_left, RCLike.inner_apply,
          conj_trivial]
        ring
      rw [h2]
      refine (norm_sum_le_of_le (n := fun _ => ‖j y‖ * (2 * (D * (m * ‖q‖) * ‖p‖) * m)) _
        fun i _ => ?_).trans_eq ?_
      · rw [norm_mul]
        refine mul_le_mul (PiLp.norm_apply_le _ i) ((norm_inner_le_norm _ _).trans (mul_le_mul
          ((PropertyP.Local.norm_lie_le _ _).trans ?_) ((PiLp.norm_apply_le _ i).trans (hm y))
            (norm_nonneg _) (by positivity))) (norm_nonneg _) (norm_nonneg _)
        obtain ⟨z, hz, rfl⟩ := hy
        rw [hfp _ (hKO ⟨z, hz, rfl⟩), norm_sub_rev]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg0 ▸ hgg' z hz)
          (norm_nonneg _)) zero_le_two
      · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        push_cast
        ring
    · simp [hj0 y hy]
  by_cases hi : Integrable (fun y => ∑ i, j y i * ⟪A y i - X y i, γ y⟫) T.volume
  · have hi' := ((MetricBundle.isSmooth_gradient hφ).contMDiff_inner hj).continuous
      |>.integrable_of_hasCompactSupport (μ := T.volume) (.of_compactSpace _)
    have h1 := integral_add hi hi'
    rw [neg_eq_zero.1 hφj.symm, add_zero] at h1
    rw [← h1, ← integral_mul_const]
    exact norm_integral_le_of_norm_le (((hj.continuous_norm.mul continuous_const).mul
      continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)) (.of_forall hpt)
  · rw [integral_undef hi, abs_zero]
    positivity

end FurtherProofs.InstantonKnot.QuaternionBundle
