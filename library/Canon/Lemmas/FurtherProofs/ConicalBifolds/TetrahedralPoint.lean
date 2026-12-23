/-
Tetrahedral points of a foam lie on no facet and on no seam.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamStrata
import Canon.Lemmas.FurtherProofs.ConicalBifolds.TetrahedralSymmetry

/-!
# Tetrahedral points

The cone on the edges of a regular tetrahedron is not a surface at its apex, and it contains no
half-plane which is bounded by a line through the apex.  So a tetrahedral point of a foam is neither
a point of a facet nor one of a seam.

## Main results

* `FoamBifolds.not_isSurfaceAt_of_tetrahedralCone`
* `FoamBifolds.not_isSeamAt_of_tetrahedralCone`
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

variable {S Z : Set SpaceTime} {p w u : SpaceTime}

/-- The derivative at `0` of a map which carries a cone to a closed cone does so, too. -/
private theorem apply_mem_of_hasFDerivAt {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set V} {T : Set W} {k : V → W} {L : V →L[ℝ] W}
    (hT : IsClosed T) (hS : ∀ (r : ℝ) (x : V), 0 < r → x ∈ S → r • x ∈ S)
    (hT' : ∀ (r : ℝ) (x : W), 0 < r → x ∈ T → r • x ∈ T) (hk : HasFDerivAt k L 0) (hk0 : k 0 = 0)
    (h : ∀ᶠ x in 𝓝 0, x ∈ S → k x ∈ T) {x : V} (hx : x ∈ S) : L x ∈ T := by
  have h1 : Tendsto (fun c : ℝ => c⁻¹ • x) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const x
  refine hT.mem_of_tendsto (hk.lim_real x) ?_
  filter_upwards [h1.eventually h, eventually_gt_atTop 0] with c hc h0
  rw [hk0, sub_zero, zero_add]
  exact hT' _ _ h0 (hc (hS _ _ (inv_pos.2 h0) hx))

private theorem eq_zero_of_inner {x : Space} (h : ∀ k, ⟪tetrahedronVertex k, x⟫ = 0) : x = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp [tetrahedronVertex, PiLp.inner_apply, Fin.sum_univ_three] at h0 h1 h2 h3
  ext k
  fin_cases k <;> simp <;> linarith

private theorem sum_inner (x : Space) : ∑ k, ⟪tetrahedronVertex k, x⟫ = 0 := by
  simp [tetrahedronVertex, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

private theorem inner_eq {i k : Fin 4}
    (h1 : ⟪tetrahedronVertex i, w.2⟫ = ⟪tetrahedronVertex k, w.2⟫)
    (h2 : ∀ l, l ≠ i → l ≠ k → ⟪tetrahedronVertex i, w.2⟫ < ⟪tetrahedronVertex l, w.2⟫)
    (h : ∀ t : ℝ, t • w + u ∈ tetrahedralCone) :
    ⟪tetrahedronVertex i, u.2⟫ = ⟪tetrahedronVertex k, u.2⟫ := by
  have h3 : ∀ᶠ t : ℝ in atTop, ∀ l, l ≠ i → l ≠ k →
      ⟪tetrahedronVertex i, (t • w + u).2⟫ < ⟪tetrahedronVertex l, (t • w + u).2⟫ := by
    refine eventually_all.2 fun l => eventually_imp_distrib_left.2 fun hi =>
      eventually_imp_distrib_left.2 fun hk => ?_
    have h4 := sub_pos.2 (h2 l hi hk)
    filter_upwards [eventually_gt_atTop ((⟪tetrahedronVertex i, u.2⟫ - ⟪tetrahedronVertex l, u.2⟫) /
      (⟪tetrahedronVertex l, w.2⟫ - ⟪tetrahedronVertex i, w.2⟫))] with t ht
    rw [div_lt_iff₀ h4] at ht
    simp only [Prod.snd_add, Prod.smul_snd, inner_add_right, inner_smul_right]
    linarith
  obtain ⟨t, ht⟩ := h3.exists
  obtain ⟨-, a, b, hab, h4, h5⟩ := mem_tetrahedralCone_iff.1 (h t)
  have h6 {l} (hl : ⟪tetrahedronVertex l, (t • w + u).2⟫ ≤ ⟪tetrahedronVertex i, (t • w + u).2⟫) :
      l = i ∨ l = k := by
    by_contra! hn
    exact (ht l hn.1 hn.2).not_ge hl
  have h7 : ⟪tetrahedronVertex i, (t • w + u).2⟫ = ⟪tetrahedronVertex k, (t • w + u).2⟫ := by
    obtain h7 | h7 := h6 (h5 i) <;> obtain h8 | h8 := h6 (h4 ▸ h5 i) <;> rw [h7, h8] at h4
    exacts [(hab (h7.trans h8.symm)).elim, h4, h4.symm, (hab (h7.trans h8.symm)).elim]
  simpa only [Prod.snd_add, Prod.smul_snd, inner_add_right, inner_smul_right, h1, add_right_inj]
    using h7

/-- The cone contains no half-plane. -/
private theorem exists_eq_smul (h : ∀ t r : ℝ, 0 ≤ r → t • w + r • u ∈ tetrahedralCone)
    (hw : w ≠ 0) : ∃ c : ℝ, u = c • w := by
  obtain ⟨hw0, i, k, hik, h1, h2⟩ := mem_tetrahedralCone_iff.1 (by simpa using h 1 0 le_rfl)
  obtain ⟨-, i', k', hik', h1', h2'⟩ := mem_tetrahedralCone_iff.1
    (by simpa using h (-1) 0 le_rfl : -w ∈ tetrahedralCone)
  simp only [Prod.snd_neg, inner_neg_right, neg_inj, neg_le_neg_iff] at h1' h2'
  have h3 : ⟪tetrahedronVertex i, w.2⟫ < ⟪tetrahedronVertex i', w.2⟫ := by
    refine (h2 i').lt_of_ne fun h3 => hw (Prod.ext hw0 (eq_zero_of_inner fun l => ?_))
    have h4 (l) : ⟪tetrahedronVertex l, w.2⟫ = ⟪tetrahedronVertex i, w.2⟫ :=
      le_antisymm (h3 ▸ h2' l) (h2 l)
    have h5 := sum_inner w.2
    simp only [h4, Finset.sum_const] at h5 ⊢
    simpa using h5
  have h4 : Finset.univ = {i, k, i', k'} ∧ i ∉ ({k, i', k'} : Finset (Fin 4)) ∧
      k ∉ ({i', k'} : Finset (Fin 4)) ∧ i' ∉ ({k'} : Finset (Fin 4)) :=
    (by decide : ∀ i k i' k' : Fin 4, (i ≠ k ∧ i' ≠ k') ∧ (i ≠ i' ∧ i ≠ k') ∧ k ≠ i' ∧ k ≠ k' →
      Finset.univ = {i, k, i', k'} ∧ i ∉ ({k, i', k'} : Finset (Fin 4)) ∧
        k ∉ ({i', k'} : Finset (Fin 4)) ∧ i' ∉ ({k'} : Finset (Fin 4))) i k i' k' ⟨⟨hik, hik'⟩,
      ⟨fun e => h3.ne (e ▸ rfl), fun e => h3.ne (by rw [h1', e])⟩, fun e => h3.ne (by rw [h1, e]),
      fun e => h3.ne (by rw [h1, h1', e])⟩
  have hl (l) : l = i ∨ l = k ∨ l = i' ∨ l = k' := by
    simpa [h4.1] using Finset.mem_univ l
  have hsum (x : Space) : ⟪tetrahedronVertex i, x⟫ + (⟪tetrahedronVertex k, x⟫ +
      (⟪tetrahedronVertex i', x⟫ + ⟪tetrahedronVertex k', x⟫)) = 0 := by
    simpa only [h4.1, Finset.sum_insert h4.2.1, Finset.sum_insert h4.2.2.1,
      Finset.sum_insert h4.2.2.2, Finset.sum_singleton] using sum_inner x
  have h5 := inner_eq (u := u) h1 (fun l hi hk => ?_) fun t => by simpa using h t 1 zero_le_one
  · have h6 := inner_eq (w := -w) (u := u) (by simpa using h1') (fun l hi hk => ?_)
      fun t => by simpa using h (-t) 1 zero_le_one
    · have h7 := hsum w.2
      have h8 := hsum u.2
      have h9 : ⟪tetrahedronVertex i, w.2⟫ ≠ 0 := fun h9 => by linarith
      refine ⟨⟪tetrahedronVertex i, u.2⟫ / ⟪tetrahedronVertex i, w.2⟫, Prod.ext ?_ (sub_eq_zero.1
        (eq_zero_of_inner fun l => ?_))⟩
      · simpa [hw0] using (h 0 1 zero_le_one).1
      · have h10 : ⟪tetrahedronVertex i', w.2⟫ = -⟪tetrahedronVertex i, w.2⟫ := by linarith
        have h11 : ⟪tetrahedronVertex i', u.2⟫ = -⟪tetrahedronVertex i, u.2⟫ := by linarith
        rw [inner_sub_right, Prod.smul_snd, inner_smul_right, sub_eq_zero, div_mul_eq_mul_div,
          eq_div_iff h9]
        obtain e | e | e | e := hl l <;> rw [e]
        · rw [← h1, ← h5]
        · rw [h10, h11, neg_mul, mul_neg]
        · rw [← h1', ← h6, h10, h11, neg_mul, mul_neg]
    · obtain e | e | e | e := hl l
      exacts [by simpa [e] using h3, by simpa [e, ← h1] using h3, (hi e).elim, (hk e).elim]
  · obtain e | e | e | e := hl l
    exacts [(hi e).elim, (hk e).elim, e ▸ h3, by rwa [e, ← h1']]

private theorem zero_mem_tetrahedralCone : (0 : SpaceTime) ∈ tetrahedralCone :=
  ⟨rfl, 0, 0, 0, 0, le_rfl, le_rfl, by simp⟩

/-- Tetrahedral points are not points of facets. -/
theorem not_isSurfaceAt_of_tetrahedralCone (h : HasLocalModel S p tetrahedralCone) :
    ¬ IsSurfaceAt S p := by
  obtain ⟨κ, h0, hκ, he⟩ := exists_isLocalDiffeomorphAt_of_hasLocalModel h
  rw [isSurfaceAt_iff hκ he, h0]
  rintro ⟨f, hf, hs⟩
  have h1 {q} (hq : q ∈ tetrahedralCone) : fderiv ℝ f 0 q = 0 :=
    apply_mem_of_hasFDerivAt (T := {0}) isClosed_singleton
      (fun r x hr => (smul_mem_tetrahedralCone hr x).2) (fun r x _ hx => by simpa using .inr hx)
      (hf.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
      (hf.self_of_nhds.2.2 zero_mem_tetrahedralCone) (hf.mono fun q hq => hq.2.2) hq
  have h2 : (fderiv ℝ f 0).toLinearMap ∘ₗ .inr ℝ ℝ Space = 0 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => h1 ⟨rfl, 0, i.succ, 1 / 2, 1 / 2,
      by norm_num, by norm_num, by
        ext k
        fin_cases i <;> fin_cases k <;> simp [tetrahedronVertex] <;> norm_num⟩
  have h3 (q : SpaceTime) : fderiv ℝ f 0 q = q.1 • fderiv ℝ f 0 (1, 0) := by
    have h4 : fderiv ℝ f 0 (0, q.2) = 0 := LinearMap.congr_fun h2 q.2
    rw [← map_smul, ← sub_eq_zero, ← map_sub, ← h4]
    exact congrArg _ (Prod.ext (by simp) (by simp))
  obtain ⟨a, ha⟩ := hs 1
  obtain ⟨b, hb⟩ := hs Complex.I
  rw [h3] at ha hb
  have h4 : b.1 • (1 : ℂ) = a.1 • Complex.I := by rw [← ha, ← hb, smul_comm]
  have h5 := congrArg Complex.im h4
  simp at h5
  simp [← h5] at ha

/-- Tetrahedral points are not points of seams. -/
theorem not_isSeamAt_of_tetrahedralCone (h : HasLocalModel S p tetrahedralCone) :
    ¬ IsSeamAt S Z p := fun hZ => by
  obtain ⟨κ, h0, hκ, he⟩ := exists_isLocalDiffeomorphAt_of_hasLocalModel h
  obtain ⟨μ, d, hμ0, hd, -, hμ, hμe⟩ := hZ
  have h1 : hμ.localInverse 0 = p := by
    rw [← hμ0]
    exact hμ.localInverse_left_inv hμ.localInverse_mem_target
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ hμ.localInverse 0 := by
    simpa only [hμ0] using hμ.localInverse_isLocalDiffeomorphAt
  have h3 := h2.comp (g := κ) _ _ (by rwa [h1])
  set k := κ ∘ hμ.localInverse
  have h4 : ∀ᶠ q in 𝓝 0, q ∈ seamModel d → k q ∈ tetrahedralCone := by
    have h5 : Tendsto hμ.localInverse (𝓝 0) (𝓝 p) := by
      simpa only [ContinuousAt, h1] using h2.contMDiffAt.continuousAt
    have h6 := hμ.localInverse_eventuallyEq_right
    rw [hμ0] at h6
    filter_upwards [h5.eventually he, h5.eventually hμe, h6] with q h7 h8 h9 hq
    refine h7.1 (h8.1.2 ?_)
    rwa [show μ (hμ.localInverse q) = q from h9]
  have h5 {q} (hq : q ∈ seamModel d) : fderiv ℝ k 0 q ∈ tetrahedralCone := by
    refine apply_mem_of_hasFDerivAt isClosed_tetrahedralCone ?_
      (fun r x hr => (smul_mem_tetrahedralCone hr x).2)
      (h3.contMDiffAt.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      ((congrArg κ h1).trans h0) h4 hq
    rintro r q hr ⟨i, t, ht, hi⟩
    exact ⟨i, r * t, by positivity, by rw [Prod.smul_snd, hi, smul_smul]⟩
  have h6 : Function.Injective (fderiv ℝ k 0) := by
    rw [← mfderiv_eq_fderiv]
    exact (h3.mfderivToContinuousLinearEquiv (by simp)).injective
  obtain ⟨c, hc⟩ := exists_eq_smul (w := fderiv ℝ k 0 (1, 0)) (u := fderiv ℝ k 0 (0, d 0))
    (fun t r hr => by
      rw [← map_smul, ← map_smul, ← map_add]
      exact h5 ⟨0, r, hr, by simp⟩)
    fun e => by simpa using congrArg Prod.fst (h6 (e.trans (map_zero _).symm))
  rw [← map_smul] at hc
  exact hd 0 (by simpa using congrArg Prod.snd (h6 hc))

end FoamBifolds
