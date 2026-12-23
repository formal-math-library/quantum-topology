/-
Squares of upward arcs from the side to straightened arcs.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.Strip
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.StripField
import Canon.Lemmas.FloerLinks.GrigsbyNi.ProductSquares

/-!
# Squares from clean strips

Arcs that run along straightened lines from the level `0` to the level `1` have product squares:
the flow of a field across the clean strip of the line foliates the part between the two levels
by upward arcs, from a vertical segment on the side to the arc.

## Main result

* `FloerLinks.GrigsbyNi.IsCrossedByLines.exists_isProductSquare`
-/

open Set Metric Topology Filter Function
open scoped ContDiff ComplexConjugate Manifold

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

variable {ι : Type*}

/-- **The square of a straightened arc.**  Arcs `a` that run upwards along straightened lines from
the level `0` to the level `1`, with heights `χ` on them, have product squares for every order. -/
theorem IsCrossedByLines.exists_isProductSquare [Finite ι] {Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {ρ : ℝ}
    {P : ι → ℂ} {x y : ι → ℝ} (hP : IsCrossedByLines Ψ ρ P x y) {a : ι → ℝ → ℂ × ℝ}
    {χ : ι → ℝ → ℝ} (hχ : ∀ i, ContDiff ℝ ∞ (χ i))
    (hχ' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (χ i) t) (hχ0 : ∀ i, χ i 0 = x i)
    (hχ1 : ∀ i, χ i 1 = y i) (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, a i t = Ψ (P i, χ i t))
    (rank : ι → ℕ) (k : ι) : ∃ E, IsProductSquare a rank k E := by
  obtain ⟨e, X, δ, M, g, hg⟩ := hP.exists_cleanStrip k
  set h : ℂ → ℝ := fun w => (g w).2
  obtain ⟨Φ, V, t₀, t₁, hΦ⟩ := exists_stripFlow hg.level_zero hg.level_one hg.preconnected_zero
    hg.preconnected_one hg.bound
  have hX : 0 < X := hg.level_zero.pos.1.trans hg.level_zero.pos.2
  set r : ℝ → ℝ := fun s => X * (1 - Real.smoothTransition s)
  have hrs : ContDiff ℝ ∞ r :=
    contDiff_const.mul (contDiff_const.sub Real.smoothTransition.contDiff)
  have hrI : ∀ s, r s ∈ Icc 0 X := fun s => by
    have h1 := Real.smoothTransition.nonneg s
    have h2 := Real.smoothTransition.le_one s
    constructor <;> simp only [r] <;> nlinarith
  have hr1 : r 1 = 0 := by simp [r, Real.smoothTransition.one]
  have hr0 : r 0 = X := by simp [r, Real.smoothTransition.zero]
  have hrlt : ∀ s, 0 < s → r s < X := fun s hs => by
    have := Real.smoothTransition.pos_of_pos hs
    simp only [r]
    nlinarith
  have hxy : x k < y k := by
    rw [← hχ0 k, ← hχ1 k]
    exact strictMonoOn_of_deriv_pos (convex_Icc 0 1) (hχ k).continuous.continuousOn
      (fun t ht => hχ' k t (interior_subset ht)) (by simp) (by simp) zero_lt_one
  set μ : ℝ → ℝ := fun t => (χ k t - x k) / (y k - x k)
  have hμs : ContDiff ℝ ∞ μ := ((hχ k).sub contDiff_const).div_const _
  have hμd : ∀ t, HasDerivAt μ (deriv (χ k) t / (y k - x k)) t := fun t =>
    (((hχ k).differentiable (by simp) t).hasDerivAt.sub_const _).div_const _
  have hμ0 : μ 0 = 0 := by simp [μ, hχ0]
  have hμ1 : μ 1 = 1 := by simp [μ, hχ1, div_self (sub_ne_zero.2 hxy.ne')]
  have hμmono : StrictMonoOn μ (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    hμs.continuous.continuousOn fun t ht => by
      rw [(hμd t).deriv]
      exact div_pos (hχ' k t (interior_subset ht)) (sub_pos.2 hxy)
  set T₀ : ℝ → ℝ := fun s => t₀ (r s)
  set T₁ : ℝ → ℝ := fun s => t₁ (r s)
  have hT₀ : ContDiff ℝ ∞ T₀ := hΦ.contDiffOn_zero.comp_contDiff hrs hrI
  have hT₁ : ContDiff ℝ ∞ T₁ := hΦ.contDiffOn_one.comp_contDiff hrs hrI
  set w : ℝ → ℝ → ℂ := fun s t => Φ (T₀ s + μ t * (T₁ s - T₀ s)) (stripFoot M (r s))
  set E : ℝ → ℝ → ℂ × ℝ := fun s t => g (w s t)
  have hEs : ContDiff ℝ ∞ fun p : ℝ × ℝ => E p.1 p.2 := by
    refine hg.contDiff.comp (hΦ.contDiff.comp (f := fun p : ℝ × ℝ =>
      (T₀ p.1 + μ p.2 * (T₁ p.1 - T₀ p.1), stripFoot M (r p.1))) (ContDiff.prodMk ?_ ?_))
    · exact (hT₀.comp contDiff_fst).add ((hμs.comp contDiff_snd).mul
        ((hT₁.comp contDiff_fst).sub (hT₀.comp contDiff_fst)))
    · exact (Complex.ofRealCLM.contDiff.comp (hrs.comp contDiff_fst)).sub contDiff_const
  have hpos : ∀ s, 0 < T₁ s - T₀ s := fun s => sub_pos.2 (hΦ.lt _ (hrI s))
  have hwre : ∀ s t, (w s t).re ∈ Icc 0 X := fun s t => hΦ.re_mem _ (hrI s) _
  have hmem : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, (E s t).2 ∈ Icc 0 1 := fun s t ht => by
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [show (E s 0).2 = 0 from (hΦ.zero _ (hrI s) _).2 (by simp [hμ0]; rfl)]
      simp
    rcases ht.2.eq_or_lt with rfl | h1
    · rw [show (E s 1).2 = 1 from (hΦ.one _ (hrI s) _).2 (by simp [hμ1]; rfl)]
      simp
    have ha1 := hμmono (left_mem_Icc.2 zero_le_one) ht h0
    have ha2 := hμmono ht (right_mem_Icc.2 zero_le_one) h1
    rw [hμ0] at ha1
    rw [hμ1] at ha2
    exact Ioo_subset_Icc_self (hΦ.between _ (hrI s) _
      ⟨by nlinarith [hpos s], by nlinarith [hpos s]⟩)
  have hEd : ∀ s t, HasDerivAt (E s)
      (fderiv ℝ g (w s t) ((deriv (χ k) t / (y k - x k) * (T₁ s - T₀ s)) • V (w s t))) t :=
    fun s t => (hg.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hΦ.hasDerivAt _ _).scomp t (((hμd t).mul_const _).const_add _))
  have hend : ∀ s t, t = 0 ∨ t = 1 → 0 < (deriv (E s) t).2 := fun s t ht => by
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hh : fderiv ℝ h (w s t) = (ContinuousLinearMap.snd ℝ ℂ ℝ).comp (fderiv ℝ g (w s t)) :=
      ((hg.contDiff.differentiable (by simp) (w s t)).hasFDerivAt.snd).fderiv
    have h1 : 0 < fderiv ℝ h (w s t) (V (w s t)) := hΦ.transverse _ (hrI s) _ (by
      rcases ht with rfl | rfl
      · exact Or.inl ((hΦ.zero _ (hrI s) _).2 (by simp [hμ0]; rfl))
      · exact Or.inr ((hΦ.one _ (hrI s) _).2 (by simp [hμ1]; rfl)))
    rw [(hEd s t).deriv, map_smul, Prod.smul_snd, smul_eq_mul]
    rw [hh] at h1
    exact mul_pos (mul_pos (div_pos (hχ' k t htI) (sub_pos.2 hxy)) (hpos s)) h1
  -- the two edges
  have hfoot0 : ∀ u : ℝ, Φ u (stripFoot M 0) = ((u - (M + 3) : ℝ) : ℂ) * Complex.I := fun u => by
    rw [hΦ.side 0 (Or.inl rfl), stripFoot]
    push_cast
    ring
  have hg0 : ∀ u : ℝ, g (Φ u (stripFoot M 0)) = Ψ (P k, u - (M + 3)) := fun u => by
    rw [hfoot0, (hg.left _ (by simp)).eq_of_nhds]
    simp [stripMap]
  have hgX : ∀ u : ℝ, g (Φ u (stripFoot M X)) = (P k + X • e, u - (M + 3)) := fun u => by
    rw [hΦ.side X (Or.inr rfl), hg.right _ (by simp [stripFoot]; linarith [hg.level_zero.pos.1])]
    simp [stripFoot]
    ring
  have hXI : (X : ℝ) ∈ Icc 0 X := right_mem_Icc.2 hX.le
  have h0I : (0 : ℝ) ∈ Icc 0 X := left_mem_Icc.2 hX.le
  have hE1 : ∀ t, E 1 t = Ψ (P k, χ k t) := fun t => by
    have e0 : t₀ 0 = x k + (M + 3) := by
      refine ((hΦ.zero 0 h0I _).1 ?_).symm
      show (g _).2 = 0
      rw [hg0]
      simpa using (hP.zero k (x k)).2 rfl
    have e1 : t₁ 0 = y k + (M + 3) := by
      refine ((hΦ.one 0 h0I _).1 ?_).symm
      show (g _).2 = 1
      rw [hg0]
      simpa using (hP.one k (y k)).2 rfl
    show g (Φ (t₀ (r 1) + μ t * (t₁ (r 1) - t₀ (r 1))) (stripFoot M (r 1))) = _
    rw [hr1, hg0, e0, e1]
    congr 2
    simp only [μ]
    field_simp [sub_ne_zero.2 hxy.ne']
    ring
  have hE0 : ∀ t, E 0 t = (P k + X • e, μ t) := fun t => by
    have e0 : t₀ X = M + 3 := ((hΦ.zero X hXI _).1 (by
      show (g _).2 = 0
      rw [hgX]
      simp)).symm
    have e1 : t₁ X = M + 4 := ((hΦ.one X hXI _).1 (by
      show (g _).2 = 1
      rw [hgX]
      ring)).symm
    show g (Φ (t₀ (r 0) + μ t * (t₁ (r 0) - t₀ (r 0))) (stripFoot M (r 0))) = _
    rw [hr0, hgX, e0, e1]
    congr 1
    ring
  refine ⟨E, hEs, fun s hs => ⟨hEs.comp (contDiff_const.prodMk contDiff_id), fun t ht => ?_,
    fun t ht t' ht' htt => ?_, fun t ht => ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    fun t ht => (hend s t ht).ne'⟩, fun s hs i hi t ht t' ht' he => ?_,
    fun t ht => (hE1 t).trans (ha k t ht).symm, Or.inl ⟨fun t ht => ?_, fun t ht => ?_⟩⟩
  · rw [(hEd s t).deriv]
    refine fun h0 => ?_
    have h1 := hg.immersed _ (hwre s t) (h0.trans (map_zero _).symm)
    exact (smul_ne_zero (mul_ne_zero (div_pos (hχ' k t ht) (sub_pos.2 hxy)).ne' (hpos s).ne')
      (hΦ.ne_zero _)) h1
  · have h1 : w s t = w s t' :=
      hg.injOn ⟨hwre s t, hmem s t ht⟩ ⟨hwre s t', hmem s t' ht'⟩ htt
    have h2 := hΦ.injective _ (hrI s) h1
    exact hμmono.injOn ht ht' (mul_right_cancel₀ (hpos s).ne' (add_left_cancel h2))
  · exact mem_ball_zero_iff.2 (hg.norm_lt _
      ⟨(hwre s t).1, hΦ.re_lt _ ⟨(hrI s).1, hrlt s hs.1⟩ _⟩)
  · have ha1 := hμmono (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1
    have ha2 := hμmono (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2
    rw [hμ0] at ha1
    rw [hμ1] at ha2
    exact hΦ.between _ (hrI s) _ ⟨by nlinarith [hpos s], by nlinarith [hpos s]⟩
  · exact hg.norm_lt _ ⟨(hwre s 0).1, hΦ.re_lt _ ⟨(hrI s).1, hrlt s hs.1⟩ _⟩
  · exact (hΦ.zero _ (hrI s) _).2 (by simp [hμ0]; rfl)
  · exact hg.norm_lt _ ⟨(hwre s 1).1, hΦ.re_lt _ ⟨(hrI s).1, hrlt s hs.1⟩ _⟩
  · exact (hΦ.one _ (hrI s) _).2 (by simp [hμ1]; rfl)
  · rw [ha i t' ht'] at he
    rcases (hrI s).1.eq_or_lt with h0 | h0
    · have h1 : E s t = Ψ (P k, T₀ s + μ t * (T₁ s - T₀ s) - (M + 3)) := by
        show g (Φ _ (stripFoot M (r s))) = _
        rw [← h0, hg0]
      rw [h1] at he
      have h2 := hP.injective (Prod.mk.inj (Ψ.injective he)).1
      exact hi.ne (by rw [h2])
    · exact hg.off_lines _ ⟨hΦ.re_pos _ ⟨h0, (hrI s).2⟩ _, (hwre s t).2⟩ i _ he
  · rw [hE0]
    rw [frontier_cylinder]
    refine ⟨⟨mem_closedBall_zero_iff.2 hg.side.le, ?_⟩, fun ho => (mem_ball_zero_iff.1 ho.1).ne hg.side⟩
    have h1 := hmem 0 t ht
    rw [hE0] at h1
    exact h1
  · have h1 : HasDerivAt (fun t => E 0 t) ((0 : ℂ), deriv (χ k) t / (y k - x k)) t := by
      simp only [hE0]
      exact (hasDerivAt_const t _).prodMk (hμd t)
    rw [h1.deriv]
    exact div_pos (hχ' k t ht) (sub_pos.2 hxy)

end GrigsbyNi

end FloerLinks
