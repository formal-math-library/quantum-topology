/-
Without a surface every smooth Riemannian metric of the cylinder is an orbifold metric.
-/
import Canon.InstantonFloer.Cobordism

/-!
# Smooth metrics over the cylinder

* `SingularInstanton.isOrbifoldMetricAlong_empty_of_contDiff`: along the empty surface the smooth
  Riemannian metrics are orbifold metrics.
* `SingularInstanton.isOrbifoldMetricAlong_one`: the round metric.
-/

open scoped Quaternion ContDiff RealInnerProductSpace

namespace SingularInstanton

/-- **Along the empty surface** the smooth Riemannian metrics are orbifold metrics. -/
theorem isOrbifoldMetricAlong_empty_of_contDiff {g : Gram4}
    (hg : ∀ μ ν, ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => g p.1 p.2 μ ν)
    (hs : ∀ t x, ‖x‖ = 1 → (g t x).IsSymm)
    (hp : ∀ t x, ‖x‖ = 1 → ∀ c : Fin 4 → ℝ, c ≠ 0 → 0 < ∑ μ, ∑ ν, g t x μ ν * c μ * c ν) :
    IsOrbifoldMetricAlong ∅ g := by
  refine ⟨fun t x hx _ => hs t x hx, fun t₀ x₀ _ => ?_⟩
  -- the components of a vector in the frame
  let a (q : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ)) : Fin 4 → ℝ :=
    Fin.cons q.2.1 fun k => ⟪q.1.2.1 * imUnit k, q.2.2.1⟫
  have ha μ : ContDiff ℝ ∞ fun q => a q μ := by
    refine Fin.cases ?_ (fun k => ?_) μ
    · exact contDiff_fst.comp contDiff_snd
    · exact ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).mul contDiff_const).inner ℝ
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have hl t {x : ℍ[ℝ]} (hx : ‖x‖ = 1) w c z : a ((t, x, w), liftVector x c z) = c := by
    have h1 : x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 1 := by
      rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hx, one_mul]
    refine funext fun μ => Fin.cases rfl (fun k => ?_) μ
    simp only [a, liftVector, Fin.cons_succ, Quaternion.inner_def, Fin.sum_univ_three]
    fin_cases k <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> simp [imUnit]
    · linear_combination c 1 * h1
    · linear_combination c 2 * h1
    · linear_combination c 3 * h1
  have h0 p w : surfaceDeriv (fun _ _ => (1 : ℂ)) p w = 0 := by simp [surfaceDeriv, frameDeriv]
  refine ⟨Set.univ, fun _ _ => 1,
    fun q => ∑ μ, ∑ ν, g q.1.1 q.1.2.1 μ ν * a q μ * a q ν, trivial, ⟨isOpen_univ,
      contDiffOn_const, fun _ _ _ _ => by simp, fun _ h => h.1.elim⟩,
    .sum fun μ _ => .sum fun ν _ => (((hg μ ν).comp (contDiff_fst.fst.prodMk
      contDiff_fst.snd.fst)).mul (ha μ)).mul (ha ν), fun p ξ r => ?_, fun t x w hw _ c => ?_,
    fun t x w hw c z hz hc => ?_⟩
  · have h1 μ : a (p, r • ξ) μ = r * a (p, ξ) μ := by
      refine Fin.cases rfl (fun k => ?_) μ
      exact real_inner_smul_right _ _ _
    simp only [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp only [hl t hw.1]
  · simp only [hl t hw.1]
    refine hp t x hw.1 c (hc.resolve_right (not_not.2 ?_))
    have h1 : w ≠ 0 := by
      rintro rfl
      simpa using hw.2.2
    simpa [h0, h1] using hz

/-- The round metric is an orbifold metric along the empty surface. -/
theorem isOrbifoldMetricAlong_one : IsOrbifoldMetricAlong ∅ fun _ _ => 1 :=
  isOrbifoldMetricAlong_empty_of_contDiff (fun _ _ => contDiff_const)
    (fun _ _ _ => Matrix.isSymm_one) fun _ _ _ c hc => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩

end SingularInstanton
