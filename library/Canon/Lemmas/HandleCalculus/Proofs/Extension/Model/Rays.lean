/-
The ends of the rays of the wedge in a cut domain.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Cut
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# Rays of the wedge

A function on a half-line with positive derivative at each zero changes sign at most once.  So
every ray of the wedge leaves the cut domain exactly once, at a distance which depends smoothly
on the slope.

## Main definitions

* `HandleCalculus.rayPoint x σ`: the point `(x, x σ)`.

## Main results

* `HandleCalculus.pos_of_deriv_pos_of_zero`
* `HandleCalculus.IsCut.exists_rayEnd`
-/

open Set Metric Filter Function Topology Manifold Manifold.SpunDomain
open scoped ContDiff

noncomputable section

namespace HandleCalculus

/-- The point over `x` on the ray of slope `σ`. -/
def rayPoint (x σ : ℝ) : Plane :=
  !₂[x, x * σ]

/-- Its first coordinate. -/
@[simp] theorem rayPoint_zero (x σ : ℝ) : rayPoint x σ 0 = x := rfl

/-- Its second coordinate. -/
@[simp] theorem rayPoint_one (x σ : ℝ) : rayPoint x σ 1 = x * σ := rfl

/-- The points of a ray are multiples of one another. -/
theorem rayPoint_eq_smul (x σ : ℝ) : rayPoint x σ = x • rayPoint 1 σ := by
  ext i; fin_cases i <;> simp [rayPoint]

/-- Every point off the vertical axis is on a ray. -/
theorem rayPoint_eta {p : Plane} (hp : p 0 ≠ 0) : rayPoint (p 0) (p 1 / p 0) = p := by
  ext i; fin_cases i <;> simp [rayPoint, mul_div_cancel₀ _ hp]

/-- The coordinates of the ray point are smooth. -/
theorem contDiff_rayPoint : ContDiff ℝ ∞ fun q : ℝ × ℝ => rayPoint q.1 q.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_fst.mul contDiff_snd

/-- A ray point with a small slope is in the wedge. -/
theorem rayPoint_mem_wedge {m : ℕ} {x σ : ℝ} (hx : 1 / 4 ≤ x) (hσ : |σ| ≤ 5 * stepRadius m) :
    rayPoint x σ ∈ thinWedge m := by
  refine ⟨hx, ?_⟩
  rw [rayPoint_one, rayPoint_zero, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < x), mul_comm _ x]
  exact mul_le_mul_of_nonneg_left hσ (by linarith)

/-- A function with positive derivative at its zeros is positive after each point where it is
not negative. -/
theorem pos_of_deriv_pos_of_zero {u u' : ℝ → ℝ} {a z w : ℝ}
    (hu : ∀ x, a ≤ x → HasDerivAt u (u' x) x) (hu' : ∀ x, a ≤ x → u x = 0 → 0 < u' x)
    (haz : a ≤ z) (hzw : z < w) (hz : 0 ≤ u z) : 0 < u w := by
  by_contra hw
  obtain ⟨z', hz'z, hz'w, hz'⟩ : ∃ z', z ≤ z' ∧ z' < w ∧ 0 < u z' := by
    rcases hz.lt_or_eq with h | h
    · exact ⟨z, le_rfl, hzw, h⟩
    · have h1 := hasDerivAt_iff_tendsto_slope.1 (hu z haz)
      have h2 : ∀ᶠ t in 𝓝[>] z, 0 < slope u z t :=
        ((h1.mono_left (nhdsWithin_mono _ fun t (ht : z < t) => ne_of_gt ht)).eventually
          (lt_mem_nhds (hu' z haz h.symm)))
      obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hzw) h2 :
        ∀ᶠ t in 𝓝[>] z, t ∈ Ioo z w ∧ 0 < slope u z t).exists
      refine ⟨t, ht1.le, ht2, ?_⟩
      rw [slope_def_field, ← h, sub_zero] at ht3
      exact (div_pos_iff_of_pos_right (by linarith)).1 ht3
  set S : Set ℝ := Icc z' w ∩ u ⁻¹' Iic 0
  have hc : ContinuousOn u (Icc z' w) := fun x hx =>
    (hu x (haz.trans (hz'z.trans hx.1))).continuousAt.continuousWithinAt
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨t, ⟨⟨ht1, ht2⟩, ht3⟩, htmin⟩ :=
    hS.exists_isLeast ⟨w, ⟨hz'w.le, le_rfl⟩, not_lt.1 hw⟩
  have ht' : z' < t := ht1.lt_of_ne fun h => (h ▸ hz').not_ge ht3
  have hta : a ≤ t := haz.trans (hz'z.trans ht1)
  have hpos : ∀ s ∈ Ico z' t, 0 < u s := fun s hs => not_le.1 fun h =>
    (htmin ⟨⟨hs.1, hs.2.le.trans ht2⟩, h⟩).not_gt hs.2
  have h0 : u t = 0 := by
    refine le_antisymm ht3 ?_
    have h1 : ∀ᶠ s in 𝓝[<] t, 0 ≤ u s := by
      filter_upwards [Ioo_mem_nhdsLT ht'] with s hs
      exact (hpos s ⟨hs.1.le, hs.2⟩).le
    exact ge_of_tendsto ((hu t hta).continuousAt.mono_left nhdsWithin_le_nhds) h1
  have h1 := hasDerivAt_iff_tendsto_slope.1 (hu t hta)
  have h2 : ∀ᶠ s in 𝓝[<] t, 0 < slope u t s :=
    (h1.mono_left (nhdsWithin_mono _ fun s (hs : s < t) => ne_of_lt hs)).eventually
      (lt_mem_nhds (hu' t hta h0))
  obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT ht') h2 :
    ∀ᶠ s in 𝓝[<] t, s ∈ Ioo z' t ∧ 0 < slope u t s).exists
  rw [slope_def_field, h0, sub_zero] at hs3
  exact (div_neg_of_pos_of_neg (hpos s ⟨hs1.le, hs2⟩) (by linarith)).not_gt hs3

variable {m : ℕ}

/-- At a quarter the rays of the wedge are inside the domain of the configuration. -/
theorem stepFun_rayPoint_quarter_neg {σ : ℝ} (hσ : |σ| ≤ 5 * stepRadius m) :
    stepFun m (rayPoint (1 / 4) σ) < 0 := by
  have hr := stepRadius_pos m
  have hr' := stepRadius_le m
  have hσ' := abs_le.1 (hσ.trans (by linarith : 5 * stepRadius m ≤ 1 / 200))
  refine mul_neg_of_neg_of_pos (sub_neg.2 ?_) (Finset.prod_pos fun i _ => sub_pos.2
    (pow_lt_pow_left₀ ?_ hr.le two_ne_zero))
  · rw [plane_norm_sq, rayPoint_zero, rayPoint_one]
    nlinarith
  · rcases eq_or_ne i 0 with rfl | hi
    · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      rw [plane_norm_sq, stepCentre_zero]
      simp only [PiLp.sub_apply, rayPoint_zero, rayPoint_one, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [sq_nonneg (1 / 4 * σ - 0)]
    · exact lt_norm_sub_stepCentre (le_of_eq rfl) hi

namespace IsCut

variable {g : Plane → ℝ} (hg : IsCut m g)

include hg in
/-- The cut function along a ray has positive derivative at its zeros. -/
theorem hasDerivAt_ray (σ : ℝ) (x : ℝ) :
    HasDerivAt (fun x => g (rayPoint x σ)) (fderiv ℝ g (rayPoint x σ) (rayPoint 1 σ)) x := by
  have hl : HasDerivAt (fun x => rayPoint x σ) (rayPoint 1 σ) x := by
    have h := (hasDerivAt_id x).smul_const (rayPoint 1 σ)
    simp only [id_eq, ← rayPoint_eq_smul, one_smul] at h
    exact h
  exact ((hg.contDiff.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt x hl

include hg in
/-- Its sign at the zeros. -/
theorem deriv_ray_pos {σ x : ℝ} (hσ : |σ| ≤ 5 * stepRadius m) (hx : 1 / 4 ≤ x)
    (h0 : g (rayPoint x σ) = 0) : 0 < fderiv ℝ g (rayPoint x σ) (rayPoint 1 σ) := by
  have h := hg.fderiv_pos _ (rayPoint_mem_wedge hx hσ) h0
  generalize hp : rayPoint x σ = p at h ⊢
  have hp' : p = x • rayPoint 1 σ := hp ▸ rayPoint_eq_smul x σ
  nth_rw 2 [hp'] at h
  rw [map_smul, smul_eq_mul] at h
  exact (mul_pos_iff_of_pos_left (by linarith)).1 h

include hg in
/-- **Every ray of the wedge leaves the cut domain once.** -/
theorem exists_rayEnd :
    ∃ X : ℝ → ℝ, ContDiffOn ℝ ∞ X (Ioo (-(5 * stepRadius m)) (5 * stepRadius m)) ∧
      ∀ σ, |σ| ≤ 5 * stepRadius m → 1 / 4 < X σ ∧ X σ < 6 / 5 ∧ g (rayPoint (X σ) σ) = 0 ∧
        (∀ x, 1 / 4 ≤ x → x < X σ → g (rayPoint x σ) < 0) ∧
        ∀ x, X σ < x → 0 < g (rayPoint x σ) := by
  have hr' := stepRadius_le m
  have hr := stepRadius_pos m
  have hsign : ∀ σ, |σ| ≤ 5 * stepRadius m → ∀ z w : ℝ, 1 / 4 ≤ z → z < w →
      0 ≤ g (rayPoint z σ) → 0 < g (rayPoint w σ) := fun σ hσ z w hz hzw h =>
    pos_of_deriv_pos_of_zero (fun x _ => hg.hasDerivAt_ray σ x)
      (fun x hx h0 => hg.deriv_ray_pos hσ hx h0) hz hzw h
  have hend : ∀ σ, |σ| ≤ 5 * stepRadius m → g (rayPoint (1 / 4) σ) < 0 ∧
      0 < g (rayPoint (6 / 5) σ) := fun σ hσ => by
    refine ⟨?_, lt_of_lt_of_le (not_le.1 fun h => ?_) (hg.le _)⟩
    · rw [hg.eq_of _ (.inl (by rw [rayPoint_zero]; linarith))]
      exact stepFun_rayPoint_quarter_neg hσ
    · have h1 := pow_le_one₀ (n := 2) (norm_nonneg _) ((isRound_step m).roundFun_nonpos_iff.1 h).1
      rw [plane_norm_sq, rayPoint_zero, rayPoint_one] at h1
      nlinarith [sq_nonneg (6 / 5 * σ)]
  have hex : ∀ σ, ∃ x, |σ| ≤ 5 * stepRadius m →
      1 / 4 < x ∧ x < 6 / 5 ∧ g (rayPoint x σ) = 0 := fun σ => by
    by_cases hσ : |σ| ≤ 5 * stepRadius m
    · have hc : Continuous fun x => g (rayPoint x σ) :=
        continuous_iff_continuousAt.2 fun x => (hg.hasDerivAt_ray σ x).continuousAt
      obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (by norm_num : (1 / 4 : ℝ) ≤ 6 / 5)
        hc.continuousOn ⟨(hend σ hσ).1, (hend σ hσ).2⟩
      exact ⟨x, fun _ => ⟨hx.1, hx.2, hx0⟩⟩
    · exact ⟨0, fun h => absurd h hσ⟩
  choose X hX using hex
  have hprop : ∀ σ, |σ| ≤ 5 * stepRadius m → 1 / 4 < X σ ∧ X σ < 6 / 5 ∧
      g (rayPoint (X σ) σ) = 0 ∧ (∀ x, 1 / 4 ≤ x → x < X σ → g (rayPoint x σ) < 0) ∧
      ∀ x, X σ < x → 0 < g (rayPoint x σ) := fun σ hσ => by
    obtain ⟨h1, h2, h3⟩ := hX σ hσ
    exact ⟨h1, h2, h3, fun x hx hxX => not_le.1 fun h => (hsign σ hσ x _ hx hxX h).ne' h3,
      fun x hx => hsign σ hσ _ x h1.le hx h3.ge⟩
  refine ⟨X, fun σ₀ hσ₀ => ?_, hprop⟩
  have hσ' : |σ₀| ≤ 5 * stepRadius m := (abs_lt.2 hσ₀).le
  obtain ⟨h1, -, h0, -, -⟩ := hprop σ₀ hσ'
  -- the implicit function
  let G : ℝ × ℝ → ℝ := fun q => g (rayPoint q.1 q.2)
  let F : ℝ × ℝ → ℝ × ℝ := fun q => (G q, q.2)
  have hG : ContDiff ℝ ∞ G := hg.contDiff.comp contDiff_rayPoint
  set p₀ : ℝ × ℝ := (X σ₀, σ₀)
  set D : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ G p₀
  set d : ℝ := fderiv ℝ g (rayPoint (X σ₀) σ₀) (rayPoint 1 σ₀)
  have hd0 : 0 < d := hg.deriv_ray_pos hσ' h1.le h0
  have hpath : HasDerivAt (fun x : ℝ => (x, σ₀)) ((1 : ℝ), (0 : ℝ)) (X σ₀) :=
    (hasDerivAt_id (X σ₀)).prodMk (hasDerivAt_const (X σ₀) σ₀)
  have hGp : HasFDerivAt G D ((fun x : ℝ => (x, σ₀)) (X σ₀)) :=
    ((hG.differentiable (by simp)) p₀).hasFDerivAt
  have hcomp : HasDerivAt (fun x : ℝ => G (x, σ₀)) (D (1, 0)) (X σ₀) :=
    hGp.comp_hasDerivAt (f := fun x : ℝ => (x, σ₀)) (X σ₀) hpath
  have hD1 : D (1, 0) = d := hcomp.unique (hg.hasDerivAt_ray σ₀ (X σ₀))
  have hDv : ∀ v : ℝ × ℝ, D v = v.1 * d + v.2 * D (0, 1) := fun v => by
    conv_lhs => rw [show v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) by ext <;> simp]
    rw [map_add, map_smul, map_smul, hD1, smul_eq_mul, smul_eq_mul]
  have hinj : Injective (D.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) := fun v w hvw => by
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd', Prod.mk.injEq] at hvw
    obtain ⟨e1, e2⟩ := hvw
    have e3 := hDv v
    have e4 := hDv w
    rw [e2] at e3
    exact Prod.ext (mul_right_cancel₀ hd0.ne' (by linarith)) e2
  let L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo (D.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)).toLinearMap
      hinj).toContinuousLinearEquiv
  have hL : (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) = D.prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    ext <;> rfl
  obtain ⟨Γ, hmem, -, hΓ, -, hΓs⟩ := exists_openPartialHomeomorph_contDiffOn isOpen_univ
    (mem_univ p₀) (hG.prodMk contDiff_snd).contDiffOn (A := L)
    (hL ▸ ((hG.differentiable (by simp)) p₀).hasFDerivAt.prodMk hasFDerivAt_snd)
  have ht : ((0 : ℝ), σ₀) ∈ Γ.target := by
    have h2 := Γ.map_source hmem
    rwa [hΓ, show (G p₀, p₀.2) = ((0 : ℝ), σ₀) from Prod.ext h0 rfl] at h2
  have hinv : Γ.symm (0, σ₀) = p₀ := by
    have h2 := Γ.left_inv hmem
    rwa [hΓ, show (G p₀, p₀.2) = ((0 : ℝ), σ₀) from Prod.ext h0 rfl] at h2
  have hline : ContDiff ℝ ∞ fun σ : ℝ => ((0 : ℝ), σ) := contDiff_const.prodMk contDiff_id
  have hY : ContDiffAt ℝ ∞ (fun σ => (Γ.symm (0, σ)).1) σ₀ :=
    contDiffAt_fst.comp σ₀ ((hΓs.contDiffAt (Γ.open_target.mem_nhds ht)).comp σ₀ hline.contDiffAt)
  refine (hY.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hnear : ∀ᶠ σ in 𝓝 σ₀, ((0 : ℝ), σ) ∈ Γ.target :=
    hline.continuous.continuousAt.eventually (Γ.open_target.mem_nhds ht)
  have hfst : ∀ᶠ σ in 𝓝 σ₀, 1 / 4 < (Γ.symm (0, σ)).1 :=
    hY.continuousAt.eventually (lt_mem_nhds
      (show 1 / 4 < (Γ.symm (0, σ₀)).1 by rw [hinv]; exact h1))
  filter_upwards [hnear, hfst, Ioo_mem_nhds hσ₀.1 hσ₀.2] with σ hσt hσ1 hσ
  have h2 := Γ.right_inv hσt
  rw [hΓ] at h2
  have e1 : G (Γ.symm (0, σ)) = 0 := congrArg Prod.fst h2
  have e2 : (Γ.symm (0, σ)).2 = σ := congrArg Prod.snd h2
  simp only [G, e2] at e1
  obtain ⟨-, -, -, hlt, hgt⟩ := hprop σ (abs_lt.2 hσ).le
  rcases lt_trichotomy (Γ.symm (0, σ)).1 (X σ) with h | h | h
  · exact absurd e1 (hlt _ hσ1.le h).ne
  · exact h.symm
  · exact absurd e1 (hgt _ h).ne'

end IsCut

end HandleCalculus
