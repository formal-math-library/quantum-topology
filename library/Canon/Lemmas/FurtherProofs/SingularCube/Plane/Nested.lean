/-
Nested discs in the plane.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.RoundCurve
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Circles
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Order
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.PlaneLinks

/-!
# Nested discs

If a disc in the plane grows to a larger disc, the map of this growth has an inverse up to sign: the
map of the reversed growth.

## Main result

* `FurtherProofs.SingularCube.LinkGroups.exists_eq_smul_of_nested`
-/

open Set Filter Function Manifold Metric Jordan PlaneCurve
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- A function whose levels are circles round a point inside a smooth Jordan curve.  One of them is
this curve, and the small ones are round. -/
private theorem exists_radius {C : Set ℂ} (hC : IsJordanCurve C) (hs : ∀ p ∈ C, IsCurveAt C p)
    {p : ℂ} (hp : p ∈ inside C) :
    ∃ q : ℂ → ℝ, ContDiff ℝ ∞ q ∧ (∀ z, q z ≠ 0 → fderiv ℝ q z ≠ 0) ∧
      (∀ c > 0, IsJordanCurve {z | q z = c}) ∧ {z | q z ≤ 1} = cell C ∧ {z | q z = 1} = C ∧
        ∃ r > 0, ∀ c < r, ∀ z, q z = c ↔ ‖z - p‖ ^ 2 = c := by
  obtain ⟨γ, hγ, hγi, rfl⟩ := hC
  obtain ⟨β, ⟨O, hO, hDO, hβ, hβi, hβd⟩, hβs, -, hβ0⟩ :=
    FurtherNotions.AnnularCobordism.exists_smoothDisc_center hγ hγi hs hp
  obtain ⟨Θ, hΘ, hΘs⟩ := FurtherNotions.AnnularCobordism.exists_isSupportedFamily_disc hO hDO
    (hβ.sub contDiffOn_const) (fun z hz w hw h => hβi hz hw (sub_left_injective h))
    (fun z hz => by rw [fderiv_sub_const]; exact hβd z hz) (sub_eq_zero.2 hβ0) one_pos
  obtain ⟨e, he, hes, hes'⟩ := FurtherNotions.AnnularCobordism.exists_homeomorph hΘ 1
  obtain ⟨K, hK, hK0, hΘK⟩ := hΘ.2.2.2
  obtain ⟨ρ, hρ, hρK⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl (0 : ℂ) fun h => hK0 h rfl
  have heρ {z : ℂ} (hz : ‖z‖ < ρ) : e z = z :=
    he ▸ hΘK 1 z (hρK (mem_ball_zero_iff.2 hz))
  let E : ℂ ≃ₜ ℂ := e.trans (Homeomorph.addRight p)
  have hE (w) : E w = e w + p := rfl
  have hE' (z) : E.symm z = e.symm (z - p) := rfl
  have hEs : E '' sphere 0 1 = range γ := by
    rw [← hβs, show ⇑E = (fun z => z + p) ∘ Θ 1 from he ▸ rfl, image_comp, hΘs, image_image]
    simp
  have hq (c : ℝ) (z : ℂ) (hc : 0 < c) : ‖E.symm z‖ ^ 2 = c ↔ z ∈ E '' sphere 0 (√c) := by
    rw [E.image_eq_preimage_symm, mem_preimage, mem_sphere_zero_iff_norm, eq_comm,
      ← Real.sqrt_eq_iff_eq_sq hc.le (norm_nonneg _), eq_comm]
  have hEsm : ContDiff ℝ ∞ E := hes.add contDiff_const
  have hEsm' : ContDiff ℝ ∞ E.symm := hes'.comp (contDiff_id.sub contDiff_const)
  refine ⟨fun z => ‖E.symm z‖ ^ 2, hEsm'.norm_sq ℝ, fun z hz h => hz ?_, fun c hc => ?_, ?_, ?_,
    ρ ^ 2, by positivity, fun c hc z => ?_⟩
  · have h1 : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) (E.symm z) := by
      have h2 := ((hEsm'.norm_sq ℝ).differentiable (by simp) z).hasFDerivAt
      rw [h] at h2
      have h3 := (hEsm.differentiable (by simp) (E.symm z)).hasFDerivAt
      rw [← E.apply_symm_apply z] at h2
      simpa [comp_def] using h2.comp (E.symm z) h3
    have h4 := congrArg (fun L : ℂ →L[ℝ] ℝ => L (E.symm z))
      ((hasStrictFDerivAt_norm_sq (E.symm z)).hasFDerivAt.unique h1)
    simpa using h4
  · rw [show {z | ‖E.symm z‖ ^ 2 = c} = E '' sphere 0 (√c) from ext fun z => hq c z hc]
    exact (isJordanCurve_sphere (Real.sqrt_pos.2 hc)).image E
  · rw [← hEs, cell_image, cell, inside_sphere one_pos, ball_union_sphere, E.image_eq_preimage_symm]
    ext z
    simp
  · rw [← hEs]
    ext z
    rw [mem_ofPred, hq 1 z one_pos, Real.sqrt_one]
  · constructor
    · intro h
      have h1 := E.apply_symm_apply z
      rw [hE, heρ (lt_of_pow_lt_pow_left₀ 2 hρ.le (h.trans_lt hc))] at h1
      rwa [← eq_sub_of_add_eq h1]
    · intro h
      have h1 := heρ (lt_of_pow_lt_pow_left₀ 2 hρ.le (h.trans_lt hc))
      have h2 : E.symm z = z - p := E.symm_apply_eq.2 (by rw [hE, h1, sub_add_cancel])
      exact (congrArg (‖·‖ ^ 2) h2).trans h

/-- A Jordan curve off a closed set is a circle of the union. -/
private theorem isCircleOf_union {Z C : Set ℂ} (hZ : IsClosed Z) (hC : IsJordanCurve C)
    (h : Disjoint C Z) : (Z ∪ C) \ C = Z ∧ IsCircleOf (Z ∪ C) C := by
  have h1 : (Z ∪ C) \ C = Z := by rw [union_sdiff_right, h.symm.sdiff_eq_left]
  exact ⟨h1, hC, subset_union_right, h1.symm ▸ hZ⟩

/-- Levels of `q`, in a region where `f` is positive, are added to the zeros of `f`. -/
private theorem exists_pictures {o f q : ℂ → ℝ} (hf : IsPicture o f) (hq : ContDiff ℝ ∞ q)
    (hq' : ∀ z, q z ≠ 0 → fderiv ℝ q z ≠ 0) (hJ : ∀ c > 0, IsJordanCurve {z | q z = c})
    (hK : IsCompact {z | q z ≤ 1}) (hfq : ∀ z, q z ≤ 1 → 0 < f z) :
    ∃ g : ℝ → ℂ → ℝ, (∀ c ∈ Ioc (0 : ℝ) 1, IsPicture o (g c) ∧
        g c ⁻¹' {0} = f ⁻¹' {0} ∪ {z | q z = c} ∧
        ∀ z, (0 ≤ g c z ↔ 0 ≤ f z ∧ c ≤ q z) ∧ (0 < g c z ↔ 0 < f z ∧ c < q z)) ∧ Antitone g ∧
      ∀ c ∈ Ioc (0 : ℝ) 1, ∀ c' ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z,
        (1 - s) * g c z + s * g c' z = 0 →
          (1 - s) • fderiv ℝ (g c) z + s • fderiv ℝ (g c') z ≠ 0 := by
  obtain ⟨χ, hχ, hχI, hχ1, L, hL, hLf, hχ0⟩ := exists_contDiff_eq_one_near hK
    (isOpen_lt continuous_const hf.contDiff.continuous) hfq
  let g (c : ℝ) (z : ℂ) : ℝ := f z + χ z * (q z - c - f z)
  have hfc := hf.contDiff
  have hg (c) : ContDiff ℝ ∞ (g c) := hfc.add (hχ.mul ((hq.sub contDiff_const).sub hfc))
  have hsign (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1) (z : ℂ) :
      (0 ≤ g c z ↔ 0 ≤ f z ∧ c ≤ q z) ∧ (0 < g c z ↔ 0 < f z ∧ c < q z) := by
    rcases le_or_gt (q z) 1 with h1 | h1
    · have h2 : g c z = q z - c := by
        simp only [g, hχ1.self_of_nhdsSet z h1]
        ring
      rw [h2, sub_nonneg, sub_pos, and_iff_right (hfq z h1).le, and_iff_right (hfq z h1)]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · have h2 : c < q z := hc.2.trans_lt h1
      rw [and_iff_left h2.le, and_iff_left h2]
      rcases le_or_gt (f z) 0 with h3 | h3
      · have h4 : g c z = f z := by
          simp only [g, hχ0 z fun h => h3.not_gt (hLf h), zero_mul, add_zero]
        rw [h4]
        exact ⟨Iff.rfl, Iff.rfl⟩
      · have h4 : 0 < g c z := by
          have h5 : g c z = (1 - χ z) * f z + χ z * (q z - c) := by
            simp only [g]
            ring
          rw [h5]
          obtain ⟨h6, h7⟩ := hχI z
          rcases h6.eq_or_lt with h6 | h6
          · simpa [← h6] using h3
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h7) h3.le)
              (mul_pos h6 (sub_pos.2 h2))
        exact ⟨iff_of_true h4.le h3.le, iff_of_true h4 h3⟩
  have hzero (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1) : g c ⁻¹' {0} = f ⁻¹' {0} ∪ {z | q z = c} := by
    ext z
    obtain ⟨h1, h2⟩ := hsign c hc z
    constructor
    · intro (h : g c z = 0)
      obtain ⟨h3, h4⟩ := h1.1 h.ge
      exact h3.eq_or_lt.imp Eq.symm fun h3 => (h4.antisymm (not_lt.1 fun h4 =>
        (h2.2 ⟨h3, h4⟩).ne' h)).symm
    · rintro (h | h)
      · refine (not_lt.1 fun h3 => (h2.1 h3).1.ne' h).antisymm (h1.2 ⟨h.ge, not_lt.1 fun h3 => ?_⟩)
        exact (hfq z (h3.le.trans hc.2)).ne' h
      · exact (not_lt.1 fun h3 => (h2.1 h3).2.ne' h).antisymm
          (h1.2 ⟨(hfq z (h.trans_le hc.2)).le, h.ge⟩)
  have hpic (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1) : IsPicture o (g c) := by
    refine ⟨hg c, fun {z} hz => ?_, ?_, ?_⟩
    · rcases (hzero c hc).subset hz with h | h
      · have h1 : g c =ᶠ[𝓝 z] f := by
          filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h1 => (hLf h1).ne' h] with y hy
          simp only [g, hχ0 y hy, zero_mul, add_zero]
        rw [h1.fderiv_eq]
        exact hf.fderiv_ne_zero h
      · have h1 : g c =ᶠ[𝓝 z] fun y => q y - c := by
          filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 z (h.trans_le hc.2)] with y hy
          simp only [g, hy]
          ring
        rw [h1.fderiv_eq, fderiv_sub_const]
        exact hq' z (h.trans_ne hc.1.ne')
    · filter_upwards [hf.eventuallyEq, hL.compl_mem_cocompact] with z hz hzL
      simp only [g, hχ0 z hzL, zero_mul, add_zero, hz]
    · rw [hzero c hc]
      obtain ⟨h1, h2⟩ := isCircleOf_union (isClosed_singleton.preimage hfc.continuous) (hJ c hc.1)
        (disjoint_left.2 fun z hz h => (hfq z (hz.trans_le hc.2)).ne' h)
      refine (hf.finite.insert {z | q z = c}).subset fun D hD => or_iff_not_imp_left.2 fun h3 => ?_
      exact h1 ▸ h2.sdiff_iff.2 ⟨hD, h3⟩
  refine ⟨g, fun c hc => ⟨hpic c hc, hzero c hc, hsign c hc⟩, fun c c' h z => ?_,
    fun c hc c' hc' s hs z hz h => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left h (hχI z).1
    simp only [g]
    linarith
  · have h1 : g ((1 - s) * c + s * c') = fun z => (1 - s) * g c z + s * g c' z := by
      ext z
      simp only [g]
      ring
    refine (hpic _ (convex_Ioc (0 : ℝ) 1 hc hc' (sub_nonneg.2 hs.2) hs.1
      (sub_add_cancel 1 s))).fderiv_ne_zero (z := z) ((congrFun h1 z).trans hz) ?_
    rw [← h, smul_eq_mul, smul_eq_mul, h1]
    exact ((((hg c).differentiable (by simp) z).hasFDerivAt.const_mul _).add
      (((hg c').differentiable (by simp) z).hasFDerivAt.const_mul _)).fderiv

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  {U L₀ K : Set Y} {T : LinkGroups U L₀} {κ : ℂ × ℝ → Y} {o : ℂ → ℝ}

/-- If all functions between `f` and `f'` have simple zeros, the growths between their curves are
inverse up to sign. -/
private theorem exists_growths (hκ : IsChartOff U κ) (hKL : IsLink U L₀ K)
    (hK : Disjoint K (range κ)) (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0) {f f' : ℂ → ℝ}
    (hf : IsPicture o f) (hf' : IsPicture o f') (hff' : f' ≤ f)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, (1 - s) * f z + s * f' z = 0 →
      (1 - s) • fderiv ℝ f z + s • fderiv ℝ f' z ≠ 0) {Z Z' : Set ℂ} (hZ : f ⁻¹' {0} = Z)
    (hZ' : f' ⁻¹' {0} = Z') :
    ∃ m m', T.IsGrowth κ (planeLink κ K Z) (planeLink κ K Z') m ∧
      T.IsGrowth κ (planeLink κ K Z') (planeLink κ K Z) m' ∧ (∃ s : ℤˣ, ∀ x, m' (m x) = s • x) ∧
        ∃ s : ℤˣ, ∀ x, m (m' x) = s • x := by
  subst hZ hZ'
  have hex {f f' : ℂ → ℝ} (hf : IsPicture o f) (hf' : IsPicture o f') (hff' : f ≤ f' ∨ f' ≤ f) :
      ∃ m, T.IsGrowth κ (planeLink κ K (f ⁻¹' {0})) (planeLink κ K (f' ⁻¹' {0})) m := by
    have h1 := hκ.isLink_planeLink hKL hK ho hf
    have h2 := isChange_planeLink hκ.injective hK hf hf'
    obtain ⟨m, hm⟩ := T.exists_isMap (h2.isSurface hκ hff' h1.isSubmanifoldAt fun _ => h1.mem_iff)
    exact ⟨m, f, f', h2, hff', hm⟩
  obtain ⟨m, hm⟩ := hex hf hf' (.inr hff')
  obtain ⟨m', hm'⟩ := hex hf' hf (.inl hff')
  refine ⟨m, m', hm, hm', hm.exists_eq_smul_of_segment hκ
    (isChange_planeLink hκ.injective hK hf hf') (.inr hff') h0 hm', hm'.exists_eq_smul_of_segment hκ
      (isChange_planeLink hκ.injective hK hf' hf) (.inl hff') (fun s hs z hz => ?_) hm⟩
  have h1 := h0 (1 - s) ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩ z
  rw [sub_sub_cancel, add_comm] at h1
  rw [add_comm]
  exact h1 hz

/-- The case of a region where the function is positive. -/
private theorem exists_eq_smul_of_pos (hκ : IsChartOff U κ) (hKL : IsLink U L₀ K)
    (hK : Disjoint K (range κ)) (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0) {f : ℂ → ℝ} (hf : IsPicture o f)
    {C C' : Set ℂ} (hC : IsJordanCurve C) (hC' : IsJordanCurve C') (hs : ∀ p ∈ C, IsCurveAt C p)
    (hs' : ∀ p ∈ C', IsCurveAt C' p) (hCC' : cell C ⊆ cell C') (h0 : ∀ z ∈ cell C', 0 < f z)
    {u : T.Group (planeLink κ K (f ⁻¹' {0} ∪ C)) →+ T.Group (planeLink κ K (f ⁻¹' {0} ∪ C'))}
    {v : T.Group (planeLink κ K (f ⁻¹' {0} ∪ C')) →+ T.Group (planeLink κ K (f ⁻¹' {0} ∪ C))}
    (hu : T.IsGrowth κ _ _ u) (hv : T.IsGrowth κ _ _ v) :
    (∃ s : ℤˣ, ∀ x, v (u x) = s • x) ∧ ∃ s : ℤˣ, ∀ x, u (v x) = s • x := by
  have hi : inside C ⊆ inside C' := by
    rw [← hC.interior_cell, ← hC'.interior_cell]
    exact interior_mono hCC'
  obtain ⟨p, hp⟩ := hC.isConnected_inside.nonempty
  obtain ⟨q, hq, hqd, hqJ, hqC, hqC1, r, hr, hqr⟩ := exists_radius hC hs hp
  obtain ⟨q', hq', hqd', hqJ', hqC', hqC1', r', hr', hqr'⟩ := exists_radius hC' hs' (hi hp)
  obtain ⟨c, hc, hcr⟩ : ∃ c ∈ Ioc (0 : ℝ) 1, c < r ∧ c < r' := by
    obtain ⟨c, hc, hc'⟩ := exists_between (lt_min one_pos (lt_min hr hr'))
    rw [lt_min_iff, lt_min_iff] at hc'
    exact ⟨c, ⟨hc, hc'.1.le⟩, hc'.2⟩
  obtain ⟨g, hg, hgm, hgd⟩ := exists_pictures hf hq hqd hqJ (hqC ▸ hC.isCompact_cell) fun z hz =>
    h0 z (hCC' (hqC.subset hz))
  obtain ⟨g', hg', hgm', hgd'⟩ := exists_pictures hf hq' hqd' hqJ' (hqC' ▸ hC'.isCompact_cell)
    fun z hz => h0 z (hqC'.subset hz)
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := right_mem_Ioc.2 one_pos
  set D := {z | q z = c}
  have hD : {z | q' z = c} = D := ext fun z => (hqr' c hcr.2 z).trans (hqr c hcr.1 z).symm
  obtain ⟨a, a', ha, ha', ⟨s₁, h₁⟩, s₂, h₂⟩ := exists_growths (T := T) hκ hKL hK ho (hg c hc).1
    (hg 1 h1).1 (hgm hc.2) (hgd c hc 1 h1) (hg c hc).2.1 ((hg 1 h1).2.1.trans (by rw [hqC1]))
  obtain ⟨b, b', hb, hb', ⟨s₃, h₃⟩, s₄, h₄⟩ := exists_growths (T := T) hκ hKL hK ho (hg' c hc).1
    (hg' 1 h1).1 (hgm' hc.2) (hgd' c hc 1 h1) ((hg' c hc).2.1.trans (by rw [hD]))
      ((hg' 1 h1).2.1.trans (by rw [hqC1']))
  -- the larger disc has a smaller function
  obtain ⟨h, hh, hh0, hhg⟩ := (hg' 1 h1).1.exists_le (hg 1 h1).1 fun z => by
    obtain ⟨h2, h3⟩ := (hg 1 h1).2.2 z
    obtain ⟨h4, h5⟩ := (hg' 1 h1).2.2 z
    rw [h2, h3, h4, h5]
    refine ⟨And.imp_right fun h6 => not_lt.1 fun h7 => ?_, And.imp_right fun h6 => not_le.1
      fun h7 => h6.not_ge (hqC'.superset (hCC' (hqC.subset h7)))⟩
    have h8 := hi ((hqC.subset h7.le).resolve_right fun h8 => h7.ne (hqC1.superset h8))
    exact (disjoint_inside C').le_bot ⟨h8, hqC1'.subset ((hqC'.superset (.inl h8)).antisymm h6)⟩
  have hch {f₁ f₂ : ℂ → ℝ} {Z₁ Z₂ : Set ℂ} (h₁ : IsPicture o f₁) (h₂ : IsPicture o f₂)
      (e₁ : f₁ ⁻¹' {0} = Z₁) (e₂ : f₂ ⁻¹' {0} = Z₂) :
      IsChange κ f₁ f₂ (planeLink κ K Z₁) (planeLink κ K Z₂) :=
    e₁ ▸ e₂ ▸ isChange_planeLink hκ.injective hK h₁ h₂
  have e₁ := (hg c hc).2.1
  have e₂ : g 1 ⁻¹' {0} = f ⁻¹' {0} ∪ C := (hg 1 h1).2.1.trans (by rw [hqC1])
  have e₃ : h ⁻¹' {0} = f ⁻¹' {0} ∪ C' :=
    (ext hh0).trans ((hg' 1 h1).2.1.trans (by rw [hqC1']))
  obtain ⟨s₅, h₅⟩ := ha.exists_apply_eq hκ (hch (hg c hc).1 (hg 1 h1).1 e₁ e₂)
    (hch (hg 1 h1).1 hh e₂ e₃) (.inr ⟨hhg, hgm hc.2⟩) hu hb
  obtain ⟨s₆, h₆⟩ := hv.exists_apply_eq hκ (hch hh (hg 1 h1).1 e₃ e₂)
    (hch (hg 1 h1).1 (hg c hc).1 e₂ e₁) (.inl ⟨hhg, hgm hc.2⟩) ha' hb'
  have hz {G H : Type} [AddCommGroup G] [AddCommGroup H] (m : G →+ H) (s : ℤˣ) (x : G) :
      m (s • x) = s • m x := by rw [Units.smul_def, map_zsmul, ← Units.smul_def]
  have h₇ (x) : x = s₂ • a (a' x) := by rw [h₂, smul_smul, Int.units_mul_self, one_smul]
  have h₈ (x) : u x = s₂ • s₅ • b (a' x) := by
    conv_lhs => rw [h₇ x, hz, h₅]
  have h₉ (x) : v x = s₂ • s₆ • a (b' x) := by
    conv_lhs => rw [h₇ (v x), h₆, hz]
  refine ⟨⟨s₂ * s₆ * s₂ * s₅ * s₃ * s₂, fun x => ?_⟩, s₂ * s₅ * s₂ * s₆ * s₁ * s₄, fun x => ?_⟩
  · rw [h₉, h₈]
    simp only [hz, h₃, h₂, smul_smul, mul_assoc]
  · rw [h₈, h₉]
    simp only [hz, h₁, h₄, smul_smul, mul_assoc]

/-- **Nested discs**: the growth of a disc has an inverse up to sign. -/
theorem LinkGroups.exists_eq_smul_of_nested (hκ : IsChartOff U κ) (hKL : IsLink U L₀ K)
    (hK : Disjoint K (range κ)) (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0) {Z C C' : Set ℂ}
    (hC : IsJordanCurve C) (hC' : IsJordanCurve C') (hCC' : cell C ⊆ cell C') (hZ : IsClosed Z)
    (hC'Z : Disjoint (cell C') Z) (h : AreInOrder o (Z ∪ C) (Z ∪ C) (Z ∪ C'))
    {u : T.Group (planeLink κ K (Z ∪ C)) →+ T.Group (planeLink κ K (Z ∪ C'))}
    {v : T.Group (planeLink κ K (Z ∪ C')) →+ T.Group (planeLink κ K (Z ∪ C))}
    (hu : T.IsGrowth κ _ _ u) (hv : T.IsGrowth κ _ _ v) :
    (∃ s : ℤˣ, ∀ x, v (u x) = s • x) ∧ ∃ s : ℤˣ, ∀ x, u (v x) = s • x := by
  obtain ⟨f₀, f₁, f₂, -, hf₁, hf₂, -, h₁, h₂, -⟩ := h
  have hd := hC'Z.mono_left hCC'
  have hs {f : ℂ → ℝ} {C : Set ℂ} (hf : IsPicture o f) (h : f ⁻¹' {0} = Z ∪ C)
      (hCZ : Disjoint (cell C) Z) (p) (hp : p ∈ C) : IsCurveAt C p := by
    refine ⟨Zᶜ, f, hZ.isOpen_compl, disjoint_left.1 hCZ (subset_cell C hp), hf.contDiff.contDiffOn,
      hf.fderiv_ne_zero (h.superset (.inr hp)), ?_⟩
    ext z
    refine and_congr_left fun hz => ⟨fun h1 => h.superset (.inr h1), fun h1 => ?_⟩
    exact (h.subset h1).resolve_left hz
  obtain ⟨h3, h4⟩ := isCircleOf_union hZ hC (hd.mono_left (subset_cell C))
  obtain ⟨φ, hf, hfZ, -⟩ := hf₁.exists_remove (h₁.symm ▸ h4) (h₁.symm ▸ disjoint_union_right.2
    ⟨hd.mono_left (inside_subset_cell C), disjoint_inside C⟩) isClosed_empty (disjoint_empty _)
  rw [h₁, h3] at hfZ
  have h5 : (∀ z ∈ cell C', 0 < (f₁ + φ) z) ∨ ∀ z ∈ cell C', 0 < (-(f₁ + φ)) z := by
    by_contra! ⟨⟨y, hy, hy'⟩, z, hz, hz'⟩
    obtain ⟨x, hx, hx'⟩ := (hC'.cell_eq_closure ▸
      hC'.isConnected_inside.isPreconnected.closure).intermediate_value hy hz
        hf.contDiff.continuous.continuousOn ⟨hy', neg_nonpos.1 hz'⟩
    exact disjoint_left.1 hC'Z hx (hfZ.subset hx')
  have h6 := hs hf₁ h₁ hd
  have h7 := hs hf₂ h₂ hC'Z
  rcases h5 with h5 | h5
  · subst hfZ
    exact exists_eq_smul_of_pos hκ hKL hK ho hf hC hC' h6 h7 hCC' h5 hu hv
  · have h8 : (-(f₁ + φ)) ⁻¹' {0} = Z := hfZ ▸ ext fun z => neg_eq_zero
    subst h8
    exact exists_eq_smul_of_pos hκ hKL hK (ho.mono fun z => neg_ne_zero.2) hf.neg hC hC' h6 h7 hCC'
      h5 hu hv

end FurtherProofs.SingularCube
