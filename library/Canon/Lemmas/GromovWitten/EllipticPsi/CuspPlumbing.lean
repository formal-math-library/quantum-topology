/-
Tori with large modulus and two near marks are plumbed from two spheres.
-/
import Canon.Lemmas.GromovWitten.EllipticPsi.CuspCoordinates
import Canon.Lemmas.GromovWitten.EllipticPsi.Exponential
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Assemble
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Body
import Canon.Lemmas.StableMappingClass.Recon.Pinching.Plumbing

/-!
# Plumbing tori

The torus which is the quotient of the punctured plane by the powers of a small number `q`, with
the marks `1`, `a` and `a + d` for a small `d`, is plumbed from a sphere with `0` and `∞` glued and
a second sphere glued at `a`: the first is mapped by the identity of the plane and the second by
`w ↦ a + d w`.

## Main definitions

* `GromovWitten.cuspMap`.

## Main results

* `GromovWitten.isPlumbedBy_cuspMap`.
-/

open Set Function Filter Topology Metric StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

section Map

variable {M : Type*}

/-- The map of the two spheres to the torus away from the nodes. Its values at the nodes have no
meaning. -/
def cuspMap (E : ℂ → M) (a d : ℂ) : OnePoint ℂ ⊕ OnePoint ℂ → M :=
  Sum.elim (fun y => E (chartZero y)) fun y => E (a + d * chartZero y)

theorem cuspMap_inl (E : ℂ → M) (a d w : ℂ) :
    cuspMap E a d (Sum.inl (w : OnePoint ℂ)) = E w :=
  congrArg E (chartZero_coe w)

theorem cuspMap_inr (E : ℂ → M) (a d w : ℂ) :
    cuspMap E a d (Sum.inr (w : OnePoint ℂ)) = E (a + d * w) :=
  congrArg (fun v => E (a + d * v)) (chartZero_coe w)

end Map

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [RiemannSurface M]

/-- A map read on the finite part of a sphere as a local biholomorphism is almost conformal. -/
theorem contMDiffAt_and_hasDilatationLE_of_sphere
    {j : OnePoint ℂ → OnePoint ℂ ⊕ OnePoint ℂ} (hj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j)
    (he : IsOpenEmbedding j) {h : OnePoint ℂ ⊕ OnePoint ℂ → M} {k : ℂ → M}
    (hk : ∀ y, h (j y) = k (chartZero y)) {w : ℂ} (hw : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω k w)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h (j (w : OnePoint ℂ)) ∧
      HasDilatationLE h {j (w : OnePoint ℂ)} ε := by
  have hz : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω chartZero (w : OnePoint ℂ) :=
    isLocalDiffeomorphAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas chartZero_mem_atlas) (by simp [chartZero_source])
  have hc : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (h ∘ j) (w : OnePoint ℂ) := by
    rw [show h ∘ j = k ∘ chartZero from funext hk]
    exact IsLocalDiffeomorphAt.comp 𝓘(ℂ) M hz (by rwa [chartZero_coe])
  exact contMDiffAt_and_hasDilatationLE_of_comp_embedding hj he
    (contMDiffAt_real_of_contMDiffAt hc.contMDiffAt)
    ((hasDilatationLE_of_isLocalDiffeomorphAt hc).mono le_rfl hε)

variable {τ a c d : ℂ} {p : ℂ → M} {r ε : ℝ}

/-- The map is injective and almost conformal near the core. -/
theorem exists_isOpen_cuspMap (hp : IsTorusMap τ p) (ha : ‖a‖ = 1) (hc : c ≠ 0) (hc4 : 4 ≤ ‖c‖)
    (hd : d ≠ 0) (hr : r ∈ Ioc (0 : ℝ) 1) (hq : 64 * ‖cexp τ‖ ≤ r ^ 2)
    (hdr : 8 * ‖c‖ * ‖d‖ < r ^ 2) (hε : 0 ≤ ε) :
    ∃ U, IsOpen U ∧ core (cuspCoord a hc) r ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (cuspMap (expMap p) a d) U ∧
      InjOn (cuspMap (expMap p) a d) U ∧
      HasDilatationLE (cuspMap (expMap p) a d) (core (cuspCoord a hc) r) ε := by
  obtain ⟨hr0, hr1⟩ := hr
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hd0 : 0 < ‖d‖ := norm_pos_iff.2 hd
  set E := expMap p
  set h := cuspMap E a d
  set δ := r / (2 * ‖c‖) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ8 : δ ≤ 1 / 8 := by
    rw [hδ, div_le_iff₀ (by positivity)]
    linarith
  set V₁ : Set ℂ := {u | r / 8 < ‖u‖ ∧ ‖u‖ < 8 / r ∧ δ < ‖u - a‖}
  set V₂ : Set ℂ := {w | ‖d * w‖ < δ}
  have hV₁ : IsOpen V₁ := (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm))
  have hV₂ : IsOpen V₂ := isOpen_lt (continuous_const.mul continuous_id).norm continuous_const
  have hinj : InjOn E {u | r / 8 < ‖u‖ ∧ ‖u‖ < 8 / r} := injOn_expMap hp (by positivity)
    (by positivity) (by rw [mul_div_assoc', div_le_iff₀ hr0]; nlinarith)
  have hmem₂ : ∀ w ∈ V₂, a + d * w ∈ {u | r / 8 < ‖u‖ ∧ ‖u‖ < 8 / r} := fun w hw => by
    have h1 := norm_sub_norm_le a (-(d * w))
    have h2 := norm_add_le a (d * w)
    rw [norm_neg, sub_neg_eq_add, ha] at h1
    rw [ha] at h2
    have hw' : ‖d * w‖ < δ := hw
    have h8 : (8 : ℝ) ≤ 8 / r := by rw [le_div_iff₀ hr0]; linarith
    exact ⟨by linarith, by linarith⟩
  have hl : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inl : OnePoint ℂ → OnePoint ℂ ⊕ OnePoint ℂ) :=
    (ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero
  have hrr : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inr : OnePoint ℂ → OnePoint ℂ ⊕ OnePoint ℂ) :=
    (ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero
  set U : Set (OnePoint ℂ ⊕ OnePoint ℂ) :=
    Sum.inl '' (((↑) : ℂ → OnePoint ℂ) '' V₁) ∪ Sum.inr '' (((↑) : ℂ → OnePoint ℂ) '' V₂)
  have hU : IsOpen U :=
    (IsOpenEmbedding.inl.isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ hV₁)).union
      (IsOpenEmbedding.inr.isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ hV₂))
  have hcore : core (cuspCoord a hc) r ⊆ U := by
    intro y hy
    rcases (mem_core_cuspCoord hc hr0).1 hy with ⟨w, rfl, h1, h2, h3⟩ | ⟨w, rfl, h1⟩
    · refine Or.inl ⟨_, ⟨w, ⟨by linarith, ?_, ?_⟩, rfl⟩, rfl⟩
      · rw [lt_div_iff₀ hr0]
        linarith
      · rw [hδ, div_lt_iff₀ (by positivity)]
        linarith
    · refine Or.inr ⟨_, ⟨w, ?_, rfl⟩, rfl⟩
      show ‖d * w‖ < δ
      rw [hδ, norm_mul, lt_div_iff₀ (by positivity)]
      refine lt_of_mul_lt_mul_right ?_ hr0.le
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_pos hd0 hc0).le]
  have hloc : ∀ y ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h y ∧ HasDilatationLE h {y} ε := by
    rintro _ (⟨_, ⟨w, hw, rfl⟩, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
    · refine contMDiffAt_and_hasDilatationLE_of_sphere hl IsOpenEmbedding.inl (k := E)
        (fun _ => rfl) (isLocalDiffeomorphAt_expMap hp ?_) hε
      exact norm_pos_iff.1 (lt_trans (by positivity) hw.1)
    · refine contMDiffAt_and_hasDilatationLE_of_sphere hrr IsOpenEmbedding.inr
        (k := fun v => E (a + d * v)) (fun _ => rfl) ?_ hε
      have h1 : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun v => a + d * v) w := by
        refine isLocalDiffeomorphAt_of_deriv_ne_zero (Eventually.of_forall fun v =>
          (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt) ?_
        rw [deriv_const_add, deriv_const_mul_id]
        exact hd
      exact IsLocalDiffeomorphAt.comp 𝓘(ℂ) M h1 (isLocalDiffeomorphAt_expMap hp
        (norm_pos_iff.1 (lt_trans (by positivity) (hmem₂ w hw).1)))
  refine ⟨U, hU, hcore, fun y hy => (hloc y hy).1.contMDiffWithinAt, ?_,
    fun y hy => (hloc y (hcore hy)).2 y rfl⟩
  have hmix : ∀ u ∈ V₁, ∀ w ∈ V₂, h (Sum.inl (u : OnePoint ℂ)) ≠ h (Sum.inr (w : OnePoint ℂ)) := by
    intro u hu w hw he
    simp only [h, cuspMap_inl, cuspMap_inr] at he
    have h1 := hinj ⟨hu.1, hu.2.1⟩ (hmem₂ w hw) he
    have h2 := hu.2.2
    rw [h1, add_sub_cancel_left] at h2
    exact absurd (show ‖d * w‖ < δ from hw) h2.not_gt
  rintro _ (⟨_, ⟨u, hu, rfl⟩, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, rfl⟩) _
    (⟨_, ⟨u', hu', rfl⟩, rfl⟩ | ⟨_, ⟨w', hw', rfl⟩, rfl⟩) he
  · simp only [h, cuspMap_inl] at he
    rw [hinj ⟨hu.1, hu.2.1⟩ ⟨hu'.1, hu'.2.1⟩ he]
  · exact absurd he (hmix u hu w' hw')
  · exact absurd he.symm (hmix u' hu' w hw)
  · simp only [h, cuspMap_inr] at he
    rw [mul_left_cancel₀ hd (add_left_cancel (hinj (hmem₂ w hw) (hmem₂ w' hw') he))]

/-- **The torus is plumbed from the two spheres.** -/
theorem isPlumbedBy_cuspMap {D : StableNodalCurve 1 3} {p : ℂ → D.carrier} (hD : D.nodes = 0)
    (hp : IsTorusMap τ p) (ha : ‖a‖ = 1) (hc : c ≠ 0) (hc4 : 4 ≤ ‖c‖) (hd : d ≠ 0)
    (hr : r ∈ Ioc (0 : ℝ) 1) (hq : 64 * ‖cexp τ‖ < r ^ 2) (hdr : 8 * ‖c‖ * ‖d‖ < r ^ 2)
    (hε : 0 ≤ ε) (h0 : D.mark 0 = expMap p 1) (h1 : D.mark 1 = expMap p a)
    (h2 : D.mark 2 = expMap p (a + d))
    {z : Fin 3 → OpenPartialHomeomorph (OnePoint ℂ ⊕ OnePoint ℂ) ℂ}
    (hz : ∀ j, (z j).symm 0 = (![Sum.inl ((1 : ℂ) : OnePoint ℂ), Sum.inr ((0 : ℂ) : OnePoint ℂ),
      Sum.inr ((1 : ℂ) : OnePoint ℂ)] : Fin 3 → OnePoint ℂ ⊕ OnePoint ℂ) j) :
    IsPlumbedBy (Sum.elim (cuspCoord a hc) z) r ε D (cuspMap (expMap p) a d)
      (fun b => cond b (4 * c * d) (16 * cexp τ))
      fun b w => cond b (expMap p (a + w / c)) (expMap p (w / 4)) := by
  have hr' := hr
  obtain ⟨hr0, hr1⟩ := hr'
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hd0 : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hq0 : 0 < ‖cexp τ‖ := norm_pos_iff.2 (cexp_ne_zero τ)
  have hrr : r ^ 2 ≤ r := by nlinarith
  set E := expMap p
  obtain ⟨U, hU, hKU, hsm, hinj, hdil⟩ := exists_isOpen_cuspMap hp ha hc hc4 hd hr hq.le hdr hε
  -- the two annuli
  have hinjA : InjOn E {u | 2 * ‖cexp τ‖ / r < ‖u‖ ∧ ‖u‖ < 2 / r} := injOn_expMap hp
    (by positivity) (by positivity) (by rw [mul_div_assoc', mul_comm])
  have hinjB : InjOn E {u | r / 8 < ‖u‖ ∧ ‖u‖ < 8 / r} := injOn_expMap hp (by positivity)
    (by positivity) (by rw [mul_div_assoc', div_le_iff₀ hr0]; nlinarith)
  have hA : ∀ w : ℂ, 16 * ‖cexp τ‖ / r ≤ ‖w‖ → ‖w‖ ≤ r →
      w / 4 ∈ {u | 2 * ‖cexp τ‖ / r < ‖u‖ ∧ ‖u‖ < 2 / r} := fun w h1 h2 => by
    have hn : ‖w / 4‖ = ‖w‖ / 4 := by rw [norm_div, Complex.norm_ofNat]
    rw [div_le_iff₀ hr0] at h1
    refine ⟨?_, ?_⟩
    · rw [hn, div_lt_iff₀ hr0]
      linarith
    · rw [hn, lt_div_iff₀ hr0]
      nlinarith [norm_nonneg w]
  have hB : ∀ w : ℂ, ‖w‖ ≤ 1 / 4 → a + w ∈ {u | 2 * ‖cexp τ‖ / r < ‖u‖ ∧ ‖u‖ < 2 / r} ∧
      a + w ∈ {u | r / 8 < ‖u‖ ∧ ‖u‖ < 8 / r} := fun w hw => by
    have h3 := norm_sub_norm_le a (-w)
    have h4 := norm_add_le a w
    rw [norm_neg, sub_neg_eq_add, ha] at h3
    rw [ha] at h4
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [div_lt_iff₀ hr0]
      nlinarith
    · rw [lt_div_iff₀ hr0]
      nlinarith
    · linarith
    · rw [lt_div_iff₀ hr0]
      nlinarith
  have hcw : ∀ w : ℂ, ‖w‖ ≤ r → ‖w / c‖ ≤ 1 / 4 := fun w hw => by
    rw [norm_div, div_le_iff₀ hc0]
    linarith
  have hEc : ∀ u ∈ {u : ℂ | r / 8 < ‖u‖ ∧ ‖u‖ < 8 / r} ∪
      {u | 2 * ‖cexp τ‖ / r < ‖u‖ ∧ ‖u‖ < 2 / r}, ContinuousAt E u := by
    rintro u (hu | hu)
    all_goals exact (isLocalDiffeomorphAt_expMap hp (norm_pos_iff.1
      (lt_trans (by positivity) hu.1))).contMDiffAt.continuousAt
  have ht0 : ‖16 * cexp τ‖ = 16 * ‖cexp τ‖ := by rw [norm_mul, Complex.norm_ofNat]
  have ht1 : ‖4 * c * d‖ = 4 * ‖c‖ * ‖d‖ := by rw [norm_mul, norm_mul, Complex.norm_ofNat]
  have hAB : ∀ w : ℂ, 16 * ‖cexp τ‖ / r ≤ ‖w‖ → ‖w‖ ≤ r → ∀ x : ℂ, ‖x‖ ≤ 1 / 4 →
      E (a + x) ≠ E (w / 4) := fun w h1 h2 x hx he => by
    have h3 := congrArg norm (hinjA (hB x hx).1 (hA w h1 h2) he)
    have h4 := norm_sub_norm_le a (-x)
    rw [norm_neg, sub_neg_eq_add, ha, h3, norm_div, Complex.norm_ofNat] at h4
    linarith
  have hdv : ∀ v : ℂ, ‖v‖ * r ≤ 4 → ‖d * v‖ ≤ 1 / 4 := fun v hv => by
    rw [norm_mul]
    refine le_of_mul_le_mul_right ?_ hr0
    nlinarith [mul_le_mul_of_nonneg_left hv hd0.le]
  refine ⟨hD, ?_, ?_, ⟨U, hU, hKU, hsm, hinj⟩, hdil, fun j => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _)
    · exact mul_ne_zero (by norm_num) (cexp_ne_zero τ)
    · exact mul_ne_zero (mul_ne_zero (by norm_num) hc) hd
  · rintro (_ | _)
    · show ‖16 * cexp τ‖ < r ^ 2
      linarith
    · show ‖4 * c * d‖ < r ^ 2
      nlinarith [mul_pos hc0 hd0]
  · show cuspMap E a d ((z j).symm 0) = _
    rw [hz]
    fin_cases j
    · exact (cuspMap_inl _ _ _ _).trans h0.symm
    · exact (cuspMap_inr _ _ _ _).trans (by rw [mul_zero, add_zero]; exact h1.symm)
    · exact (cuspMap_inr _ _ _ _).trans (by rw [mul_one]; exact h2.symm)
  · rintro (_ | _) w ⟨hw, hw'⟩
    all_goals rw [mem_closedBall_zero_iff] at hw; rw [mem_ball_zero_iff, not_lt] at hw'
    · have hw'' : 16 * ‖cexp τ‖ / r ≤ ‖w‖ := ht0 ▸ hw'
      exact ((hEc _ (Or.inr (hA w hw'' hw))).comp (f := fun w : ℂ => w / 4)
        (by fun_prop)).continuousWithinAt
    · exact ((hEc _ (Or.inl (hB _ (hcw w hw)).2)).comp (f := fun w : ℂ => a + w / c)
        (by fun_prop)).continuousWithinAt
  · rintro (_ | _) w ⟨hw, hw'⟩ v ⟨hv, hv'⟩ he
    all_goals rw [mem_closedBall_zero_iff] at hw hv; rw [mem_ball_zero_iff, not_lt] at hw' hv'
    · have hw'' : 16 * ‖cexp τ‖ / r ≤ ‖w‖ := ht0 ▸ hw'
      have hv'' : 16 * ‖cexp τ‖ / r ≤ ‖v‖ := ht0 ▸ hv'
      have := hinjA (hA w hw'' hw) (hA v hv'' hv) he
      exact (div_left_inj' (by norm_num)).1 this
    · have := hinjB (hB _ (hcw w hw)).2 (hB _ (hcw v hv)).2 he
      exact (div_left_inj' hc).1 (add_left_cancel this)
  · rintro (_ | _) w hw
    · show E (w / 4) = cuspMap E a d (Sum.inl ((nearCoord 0).symm w))
      rw [nearCoord_symm_apply, cuspMap_inl, zero_add]
    · show E (a + w / c) = cuspMap E a d (Sum.inl ((pointCoord a hc).symm w))
      rw [pointCoord_symm_apply, cuspMap_inl]
  · rintro (_ | _) w hw
    · have hw0 : w ≠ 0 := norm_pos_iff.1 (hw ▸ div_pos (by
        show 0 < ‖16 * cexp τ‖
        rw [ht0]
        positivity) hr0)
      show E (w / 4) = cuspMap E a d (Sum.inl (farCoord.symm (16 * cexp τ / w)))
      rw [farCoord_symm_apply, sphereInv_coe_of_ne (by simp [hw0, cexp_ne_zero]), cuspMap_inl,
        eq_comm]
      refine (expMap_eq_iff hp (by simp [hw0, cexp_ne_zero]) (by simp [hw0])).2 ⟨1, ?_⟩
      have := cexp_ne_zero τ
      field_simp
      norm_num
    · have hw0 : w ≠ 0 := norm_pos_iff.1 (hw ▸ div_pos (by
        show 0 < ‖4 * c * d‖
        rw [ht1]
        positivity) hr0)
      show E (a + w / c) = cuspMap E a d (Sum.inr (farCoord.symm (4 * c * d / w)))
      rw [farCoord_symm_apply, sphereInv_coe_of_ne (by simp [hw0, hc, hd]), cuspMap_inr]
      congr 2
      field_simp
  · rintro (_ | _) _ ⟨⟨w, ⟨hw, hw'⟩, rfl⟩, y, hy, he⟩
    all_goals rw [mem_closedBall_zero_iff] at hw; rw [mem_ball_zero_iff, not_lt] at hw'
    · have hw'' : 16 * ‖cexp τ‖ / r ≤ ‖w‖ := ht0 ▸ hw'
      have hw0 : w / 4 ≠ 0 := norm_pos_iff.1 (lt_trans (by positivity) (hA w hw'' hw).1)
      have hn : ‖w / 4‖ = ‖w‖ / 4 := by rw [norm_div, Complex.norm_ofNat]
      rcases (mem_core_cuspCoord hc hr0).1 hy with ⟨v, rfl, g1, g2, g3⟩ | ⟨v, rfl, g1⟩
      · have hv0 : v ≠ 0 := norm_pos_iff.1 (by linarith)
        rw [cuspMap_inl] at he
        obtain ⟨k, hk⟩ := (expMap_eq_iff hp hw0 hv0).1 he.symm
        have hq1 : ‖cexp τ‖ ≤ 1 := by nlinarith
        obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
        · refine Or.inl ⟨_, (mem_rim_cuspCoord (a := a) hc).1 (le_antisymm ?_ g1), by
            rw [cuspMap_inl]; exact he⟩
          rw [hk, zpow_natCast, norm_mul, norm_pow, hn]
          have := mul_le_of_le_one_right (norm_nonneg w) (pow_le_one₀ hq0.le hq1 (n := n))
          linarith
        · rcases eq_or_ne n 0 with rfl | hn0
          · refine Or.inl ⟨_, (mem_rim_cuspCoord (a := a) hc).1 (le_antisymm ?_ g1), by
              rw [cuspMap_inl]; exact he⟩
            rw [hk, Nat.cast_zero, neg_zero, zpow_zero, mul_one, hn]
            linarith
          refine Or.inr ⟨_, (mem_rim_cuspCoord (a := a) hc).2.1 (le_antisymm g2 ?_), by
            rw [cuspMap_inl]; exact he⟩
          have hwv : w / 4 = v * cexp τ ^ n := by
            rw [hk, zpow_neg, zpow_natCast,
              inv_mul_cancel_right₀ (pow_ne_zero _ (cexp_ne_zero τ))]
          have h5 := congrArg norm hwv
          rw [hn, norm_mul, norm_pow] at h5
          have h6 : ‖w‖ / 4 ≤ ‖v‖ * ‖cexp τ‖ := h5.trans_le
            (mul_le_mul_of_nonneg_left (pow_le_of_le_one hq0.le hq1 hn0) (norm_nonneg v))
          rw [div_le_iff₀ hr0] at hw''
          refine le_of_mul_le_mul_right ?_ hq0
          nlinarith
      · rw [cuspMap_inr] at he
        exact absurd he (hAB w hw'' hw _ (hdv v g1))
    · rcases (mem_core_cuspCoord hc hr0).1 hy with ⟨v, rfl, g1, g2, g3⟩ | ⟨v, rfl, g1⟩
      · rw [cuspMap_inl] at he
        have hv : v = a + w / c := hinjB ⟨by linarith, by rw [lt_div_iff₀ hr0]; linarith⟩
          (hB _ (hcw w hw)).2 he
        refine Or.inl ⟨_, (mem_rim_cuspCoord (a := a) hc).2.2.1 (le_antisymm ?_ g3), by
          rw [cuspMap_inl]; exact he⟩
        rwa [hv, add_sub_cancel_left, norm_div, mul_div_cancel₀ _ hc0.ne']
      · rw [cuspMap_inr] at he
        have hv : d * v = w / c := add_left_cancel
          (hinjB (hB _ (hdv v g1)).2 (hB _ (hcw w hw)).2 he)
        refine Or.inr ⟨_, (mem_rim_cuspCoord (a := a) hc).2.2.2 (le_antisymm g1 ?_), by
          rw [cuspMap_inr]; exact he⟩
        have h5 : ‖d‖ * ‖v‖ * ‖c‖ = ‖w‖ := by
          rw [← norm_mul, hv, norm_div, div_mul_cancel₀ _ hc0.ne']
        have h6 : 4 * ‖c‖ * ‖d‖ / r ≤ ‖w‖ := ht1 ▸ hw'
        rw [div_le_iff₀ hr0, ← h5] at h6
        refine le_of_mul_le_mul_right ?_ (mul_pos hc0 hd0)
        linarith
  · have key : Disjoint ((fun w => E (w / 4)) '' (closedBall 0 r \ ball 0 (‖16 * cexp τ‖ / r)))
        ((fun w => E (a + w / c)) '' (closedBall 0 r \ ball 0 (‖4 * c * d‖ / r))) := by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩ ⟨v, ⟨hv, hv'⟩, he⟩
      rw [mem_closedBall_zero_iff] at hw hv
      rw [mem_ball_zero_iff, not_lt, ht0] at hw'
      exact hAB w hw' hw _ (hcw v hv) he
    rintro (_ | _) (_ | _) hne
    exacts [absurd rfl hne, key, key.symm, absurd rfl hne]
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨u, hu, hu', rfl⟩ := exists_expMap_eq_of_lt hp (b := 4 / r) (by positivity)
      (by nlinarith) x
    rcases le_or_gt (4 * ‖u‖) r with h | h
    · refine Or.inr (mem_iUnion.2 ⟨false, 4 * u, ⟨?_, ?_⟩, ?_⟩)
      · rwa [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
      · rw [mem_ball_zero_iff, not_lt, norm_mul, Complex.norm_ofNat]
        show ‖16 * cexp τ‖ / r ≤ 4 * ‖u‖
        rw [ht0, div_le_iff₀ hr0]
        rw [mul_div_assoc', div_lt_iff₀ hr0] at hu
        linarith
      · show E (4 * u / 4) = _
        rw [mul_div_cancel_left₀ _ (by norm_num)]
    rw [le_div_iff₀ hr0] at hu'
    rcases le_or_gt r (‖c‖ * ‖u - a‖) with h' | h'
    · exact Or.inl ⟨_, (mem_core_cuspCoord hc hr0).2 (Or.inl ⟨u, rfl, h.le, hu', h'⟩),
        cuspMap_inl _ _ _ _⟩
    rcases le_or_gt (4 * ‖d‖) (‖u - a‖ * r) with h3 | h3
    · refine Or.inr (mem_iUnion.2 ⟨true, c * (u - a), ⟨?_, ?_⟩, ?_⟩)
      · rw [mem_closedBall_zero_iff, norm_mul]
        exact h'.le
      · rw [mem_ball_zero_iff, not_lt, norm_mul]
        show ‖4 * c * d‖ / r ≤ ‖c‖ * ‖u - a‖
        rw [ht1, div_le_iff₀ hr0]
        nlinarith
      · show E (a + c * (u - a) / c) = _
        rw [mul_div_cancel_left₀ _ hc, add_sub_cancel]
    · refine Or.inl ⟨_, (mem_core_cuspCoord hc hr0).2 (Or.inr ⟨(u - a) / d, rfl, ?_⟩),
        (cuspMap_inr _ _ _ _).trans ?_⟩
      · rw [norm_div, div_mul_eq_mul_div, div_le_iff₀ hd0]
        exact h3.le
      · rw [mul_div_cancel₀ _ hd, add_sub_cancel]

end GromovWitten
