/-
Critical points of functions that are sums in coordinates from a line and a surface.
-/
import Canon.Lemmas.Analysis.MorseLemma
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.LowCritical
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Stability
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Interior

/-!
# Critical points of sums

A function on a three-manifold that is `a t + e x` in coordinates `(t, x)` from a line and a surface
has its critical points where both `a` and `e` have one. At a maximum of `a` they are non-degenerate
if those of `e` are, and low exactly at the minima of `e`.

## Main results

* `FurtherProofs.FloerNaturality.isCriticalPoint_iff_of_eq_add`: the critical points of a sum;
* `FurtherProofs.FloerNaturality.exists_hasMorseIndex_two`: the Morse lemma on surfaces;
* `FurtherProofs.FloerNaturality.isNondegenerate_and_isLowCritical_iff`: the low ones.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Prod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ → ℝ} {b : E → ℝ}

/-- The derivative of a sum of functions of the two factors. -/
theorem fderiv_add_prod {z : ℝ × E} (ha : DifferentiableAt ℝ a z.1) (hb : DifferentiableAt ℝ b z.2)
    (v : ℝ × E) : fderiv ℝ (fun z : ℝ × E => a z.1 + b z.2) z v =
      deriv a z.1 * v.1 + fderiv ℝ b z.2 v.2 := by
  have h := (ha.hasFDerivAt.comp z hasFDerivAt_fst).add (hb.hasFDerivAt.comp z hasFDerivAt_snd)
  have h1 : fderiv ℝ a z.1 v.1 = deriv a z.1 * v.1 := by
    rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  exact (DFunLike.congr_fun h.fderiv v).trans (congrArg (· + fderiv ℝ b z.2 v.2) h1)

/-- The second derivative of a sum of functions of the two factors. -/
theorem fderiv_fderiv_add_prod {z : ℝ × E} (ha : ContDiffAt ℝ 2 a z.1) (hb : ContDiffAt ℝ 2 b z.2)
    (u v : ℝ × E) : fderiv ℝ (fderiv ℝ fun z : ℝ × E => a z.1 + b z.2) z u v =
      deriv (deriv a) z.1 * u.1 * v.1 + fderiv ℝ (fderiv ℝ b) z.2 u.2 v.2 := by
  have h0 : ContDiffAt ℝ 2 (fun z : ℝ × E => a z.1 + b z.2) z :=
    (ha.comp z contDiffAt_fst).add (hb.comp z contDiffAt_snd)
  have h1 : (fun y => fderiv ℝ (fun z : ℝ × E => a z.1 + b z.2) y v) =ᶠ[𝓝 z] fun y =>
      deriv a y.1 * v.1 + fderiv ℝ b y.2 v.2 := by
    filter_upwards [continuousAt_fst.eventually (ha.eventually (by simp)),
      continuousAt_snd.eventually (hb.eventually (by simp))] with y h2 h3
    exact fderiv_add_prod (h2.differentiableAt (by simp)) (h3.differentiableAt (by simp)) v
  have h2 : DifferentiableAt ℝ (deriv a) z.1 := ((ha.fderiv_right (m := 1)
    (by norm_num)).differentiableAt (by simp)).clm_apply (differentiableAt_const 1)
  have h3 := (hb.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h4 : ∀ {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ} {x : V},
      DifferentiableAt ℝ (fderiv ℝ f) x → ∀ u v,
        fderiv ℝ (fun y => fderiv ℝ f y v) x u = fderiv ℝ (fderiv ℝ f) x u v := fun h u v => by
    rw [fderiv_clm_apply h (differentiableAt_const _)]
    simp
  rw [← h4 ((h0.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)), h1.fderiv_eq,
    fderiv_add_prod (h2.mul_const _) (h3.clm_apply (differentiableAt_const _)), h4 h3,
    deriv_mul_const h2]
  ring

end Prod

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E2 N] {a : ℝ → ℝ} {e : N → ℝ} {p : ℝ × N}
  {G : ℝ × N → ℝ}

/-- The critical points of a sum of functions of the two factors. -/
theorem isCriticalPoint_iff_of_eq_add (h : G =ᶠ[𝓝 p] fun q => a q.1 + e q.2)
    (ha : DifferentiableAt ℝ a p.1) (he : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) e p.2) :
    IsCriticalPoint (𝓘(ℝ, ℝ).prod (𝓡 2)) G p ↔ deriv a p.1 = 0 ∧ IsCriticalPoint (𝓡 2) e p.2 := by
  have h := ((ha.hasFDerivAt.hasMFDerivAt.comp p (hasMFDerivAt_fst p)).add
    (he.hasMFDerivAt.comp p (hasMFDerivAt_snd p))).congr_of_eventuallyEq h
  have h1 : ∀ v : ℝ × E2, differential (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) G p v =
      v.1 * deriv a p.1 + differential (𝓡 2) 𝓘(ℝ, ℝ) e p.2 v.2 := fun v => by
    have h2 : fderiv ℝ a p.1 v.1 = v.1 * deriv a p.1 := by rw [fderiv_eq_smul_deriv, smul_eq_mul]
    exact (DFunLike.congr_fun h.mfderiv v).trans
      (congrArg (fun r : ℝ => r + differential (𝓡 2) 𝓘(ℝ, ℝ) e p.2 v.2) h2)
  refine ⟨fun hc => ?_, fun hc => ⟨h.mdifferentiableAt, ContinuousLinearMap.ext fun v => ?_⟩⟩
  · have h2 : ∀ v : ℝ × E2, v.1 * deriv a p.1 + differential (𝓡 2) 𝓘(ℝ, ℝ) e p.2 v.2 = 0 :=
      fun v => (h1 v).symm.trans (DFunLike.congr_fun hc.2 v)
    refine ⟨by simpa using h2 (1, 0), he, ContinuousLinearMap.ext fun w => ?_⟩
    exact (zero_add _).symm.trans ((congrArg (· + _) (zero_mul _).symm).trans (h2 (0, w)))
  · have h2 : differential (𝓡 2) 𝓘(ℝ, ℝ) e p.2 v.2 = 0 := DFunLike.congr_fun hc.2.2 v.2
    exact (h1 v).trans (by rw [h2, hc.1, mul_zero, add_zero]; rfl)

/-- The Hessian of a sum of functions of the two factors. -/
theorem chartHessian_of_eq_add (h : G =ᶠ[𝓝 p] fun q => a q.1 + e q.2) (ha : ContDiffAt ℝ 2 a p.1)
    (he : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) 2 e p.2) (u v : ℝ × E2) :
    chartHessian (𝓘(ℝ, ℝ).prod (𝓡 2)) G p u v =
      deriv (deriv a) p.1 * u.1 * v.1 + chartHessian (𝓡 2) e p.2 u.2 v.2 := by
  have h1 := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) p).tendsto
  rw [extChartAt_to_inv] at h1
  exact (congrArg (fun B : ℝ × E2 →L[ℝ] ℝ × E2 →L[ℝ] ℝ => B u v)
    (h.comp_tendsto h1).fderiv.fderiv_eq).trans
    (fderiv_fderiv_add_prod (z := (p.1, extChartAt (𝓡 2) p.2 p.2)) ha
      (contDiffAt_comp_extChartAt_symm BoundarylessManifold.isInteriorPoint he) u v)

variable [IsManifold (𝓡 2) ∞ N] {x : N}

/-- **The Morse lemma on surfaces.** -/
theorem exists_hasMorseIndex_two (he : IsMorseFunction (𝓡 2) e) (hx : IsCriticalPoint (𝓡 2) e x) :
    ∃ i, HasMorseIndex 2 e x i := by
  set c := chartAt E2 x
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ N := IsManifold.chart_mem_maximalAtlas x
  have hxc : x ∈ c.source := mem_chart_source _ x
  have hh := (he.2 x hx).2.2.2
  obtain ⟨φ, ε₁, ε₂, h1, h2, h3, h4, h5, h6, h7, h8⟩ := MorseLemma.exists_chart (g := e ∘ c.symm)
    (y₀ := c x) (by
      filter_upwards [c.open_target.eventually_mem (c.map_source hxc)] with y hy
      exact contMDiffAt_iff_contDiffAt.1 (he.1.contMDiffAt.comp _
        (contMDiffAt_symm_of_mem_maximalAtlas hc hy)))
    (by simpa using (isCriticalPoint_iff_fderiv_eq_zero BoundarylessManifold.isInteriorPoint
      hx.1).1 hx)
    (fun u hu => by
      by_contra! h
      refine hu (hh u fun v => ?_)
      simpa [chartHessian] using h v)
  let L : (ℝ × ℝ) ≃L[ℝ] E2 :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let ψ : OpenPartialHomeomorph N E2 := (c.trans φ).transHomeomorph L.toHomeomorph
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ N := by
    refine ψ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact L.contDiff.contMDiff.comp_contMDiffOn (h3.contMDiffOn.comp
        ((contMDiffOn_of_mem_maximalAtlas hc).mono inter_subset_left) fun y hy => hy.2)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hc).comp (h4.contMDiffOn.comp
        (L.symm.contDiff.contMDiff.contMDiffOn (s := ψ.target)) fun y hy => hy.1) fun y hy => hy.2
  have key : ∀ y ∈ ψ.source, e y = e x + (ε₁ * ψ y 0 ^ 2 + ε₂ * ψ y 1 ^ 2) := fun y hy => by
    have hy1 : y ∈ c.source := hy.1
    have hy2 : c y ∈ φ.source := hy.2
    have h := h8 (φ (c y)) (φ.map_source hy2)
    rw [φ.left_inv hy2, comp_apply, comp_apply, c.left_inv hy1, c.left_inv hxc] at h
    exact h.trans (add_assoc _ _ _)
  have hi : ∃ i ≤ 2, morseSign i (0 : Fin 2) = ε₁ ∧ morseSign i (1 : Fin 2) = ε₂ := by
    rcases h5 with rfl | rfl
    · rcases h6 with rfl | rfl
      · exact ⟨0, by norm_num, by simp [morseSign], by simp [morseSign]⟩
      · norm_num at h7
    · rcases h6 with rfl | rfl
      · exact ⟨1, by norm_num, by simp [morseSign], by simp [morseSign]⟩
      · exact ⟨2, le_rfl, by simp [morseSign], by simp [morseSign]⟩
  obtain ⟨i, hi, h9, h10⟩ := hi
  refine ⟨i, hi, ψ, hψ, ⟨hxc, h1⟩, ?_, fun y hy => ?_⟩
  · exact (congrArg L h2).trans L.map_zero
  · rw [key y hy, Fin.sum_univ_two, h9, h10]

omit [IsManifold (𝓡 2) ∞ N] in
/-- At a minimum the index is zero. -/
theorem index_eq_zero_of_isLocalMin {i : ℕ} (h : HasMorseIndex 2 e x i) (hm : IsLocalMin e x) :
    i = 0 := by
  obtain ⟨-, φ, hφ, hx, h0, hf⟩ := h
  by_contra hi
  let u : E2 := EuclideanSpace.single 0 1
  have h1 : Tendsto (fun t : ℝ => t • u) (𝓝[≠] 0) (𝓝 (φ x)) := by
    have : Continuous fun t : ℝ => t • u := by fun_prop
    simpa [h0] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ => φ.symm (t • u)) (𝓝[≠] 0) (𝓝 x) := by
    have := (φ.continuousAt_symm (φ.map_source hx)).tendsto
    rw [φ.left_inv hx] at this
    exact this.comp h1
  obtain ⟨t, ht1, ht2, ht3⟩ := ((h1.eventually (φ.open_target.eventually_mem
    (φ.map_source hx))).and ((h2.eventually hm).and self_mem_nhdsWithin)).exists
  rw [hf _ (φ.map_target ht1), φ.right_inv ht1] at ht2
  exact ht3 (by simpa [u, morseSign, Nat.pos_of_ne_zero hi] using ht2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] {g : M → ℝ} {ψ : ℝ × N → M}

/-- Such a critical point is non-degenerate if both summands are, and low exactly at a minimum if
`a` has a maximum. -/
theorem isNondegenerate_and_isLowCritical_iff
    (hψ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ ψ p)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (ha : ContDiff ℝ ∞ a) (he : IsMorseFunction (𝓡 2) e)
    (h : g ∘ ψ =ᶠ[𝓝 p] fun q => a q.1 + e q.2) (hp : IsCriticalPoint (𝓡 3) g (ψ p))
    (hneg : deriv (deriv a) p.1 < 0) {i : ℕ} (hi : HasMorseIndex 2 e p.2 i) :
    IsNondegenerateCriticalPoint (𝓡 3) g (ψ p) ∧ (IsLowCritical g (ψ p) ↔ i = 0) := by
  have hg2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 2 g (ψ p) := (hg.of_le (by norm_cast)).contMDiffAt
  let D : (ℝ × E2) ≃L[ℝ] E3 := hψ.mfderivToContinuousLinearEquiv (by simp)
  have hD : ∀ u v : ℝ × E2, chartHessian (𝓡 3) g (ψ p) (D u) (D v) =
      deriv (deriv a) p.1 * u.1 * v.1 + chartHessian (𝓡 2) e p.2 u.2 v.2 := fun u v => by
    rw [← chartHessian_of_eq_add h ((ha.of_le (by norm_cast)).contDiffAt)
      ((he.1.of_le (by norm_cast)).contMDiffAt),
      chartHessian_comp_isLocalDiffeomorphAt hψ BoundarylessManifold.isInteriorPoint hg2 hp]
    rfl
  obtain ⟨hi2, φ, hφ⟩ := hi
  obtain ⟨A, hA⟩ := hφ.exists_chartHessian_eq
  refine ⟨⟨BoundarylessManifold.isInteriorPoint, hg2, hp, fun w hw => ?_⟩, fun hlow => ?_,
    fun hi => ⟨hp, ?_⟩⟩
  · have hep := ((isCriticalPoint_iff_of_eq_add h (ha.differentiable (by simp) _)
      (he.1.mdifferentiableAt (by simp))).1 ((isCriticalPoint_comp_isLocalDiffeomorphAt_iff hψ
        (hg.mdifferentiableAt (by simp))).2 hp)).2
    have h1 : ∀ v : ℝ × E2, deriv (deriv a) p.1 * (D.symm w).1 * v.1 +
        chartHessian (𝓡 2) e p.2 (D.symm w).2 v.2 = 0 := fun v => by
      rw [← hD, D.apply_symm_apply, hw]
    have h2 : (D.symm w).1 = 0 := by simpa [hneg.ne] using h1 (1, 0)
    have h3 : (D.symm w).2 = 0 := (he.2 _ hep).2.2.2 _ fun v => by simpa using h1 (0, v)
    exact D.symm.map_eq_zero_iff.1 (Prod.ext h2 h3)
  · by_contra hi
    obtain ⟨L, hL⟩ := hlow.2
    let T : E2 →L[ℝ] ℝ × E2 := (EuclideanSpace.proj 0).prod
      ((EuclideanSpace.proj (1 : Fin 2)).smulRight (A.symm (EuclideanSpace.single 0 1)))
    refine not_pos_of_neg_on_plane (N := (D : ℝ × E2 →L[ℝ] E3).comp T) hL fun v hv => ?_
    have h1 : chartHessian (𝓡 2) e p.2 (T v).2 (T v).2 = -2 * v 1 ^ 2 := by
      rw [hA]
      simp [T, morseSign, Nat.pos_of_ne_zero hi]
      ring
    refine (hD (T v) (T v)).trans_lt ?_
    rw [h1]
    change deriv (deriv a) p.1 * v 0 * v 0 + -2 * v 1 ^ 2 < 0
    have h2 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h2
    rcases eq_or_ne (v 0) 0 with h3 | h3
    · rw [h3] at h2 ⊢
      linarith
    · nlinarith [mul_pos (neg_pos.2 hneg) (sq_pos_of_ne_zero h3), sq_nonneg (v 1)]
  · refine ⟨(D : ℝ × E2 →L[ℝ] E3).comp (ContinuousLinearMap.inr ℝ ℝ E2), fun v hv => ?_⟩
    refine lt_of_lt_of_eq ?_ (hD (0, v) (0, v)).symm
    have h1 : 0 < ‖A v‖ ^ 2 := pow_pos (norm_pos_iff.2 (A.map_ne_zero_iff.2 hv)) 2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
    rw [hA]
    simp only [mul_zero, zero_add, Fin.sum_univ_two, morseSign, hi, not_lt_zero, if_false]
    linarith

end FurtherProofs.FloerNaturality

end
