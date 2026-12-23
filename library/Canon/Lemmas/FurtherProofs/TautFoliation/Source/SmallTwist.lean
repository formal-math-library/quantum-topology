/-
Twists in the tube about a leaf loop that are as small as we like.
-/
import Canon.Lemmas.Manifold.TorusDuality
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.TwistedForm

/-!
# Small twists

If the holonomy along a leaf loop moves points near the loop, then there are twists near the loop
that are so small that the twisted form has the same positive products as the form of the foliation.

## Main results

* `FurtherProofs.TautFoliation.IsLeafFamily.exists_isTwistedTube`
-/

open Set Filter
open scoped Manifold ContDiff Topology NNReal
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} {b : Space3 → Space3 [⋀^Fin 2]→L[ℝ] ℝ}
  {r ρ κ κ' : ℝ} {H : ℝ × ℝ → ℝ → ℝ} {g f k : ℝ ≃o ℝ} {σ : ℝ} {J : Set ℝ}

/-- A box in space is compact. -/
theorem isCompact_box {I₀ I₁ I₂ : Set ℝ} (h0 : IsCompact I₀) (h1 : IsCompact I₁)
    (h2 : IsCompact I₂) : IsCompact {z : Space3 | z 0 ∈ I₀ ∧ z 1 ∈ I₁ ∧ z 2 ∈ I₂} := by
  refine ((h0.prod (h1.prod h2)).image (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ =>
    (!₂[p.1, p.2.1, p.2.2] : Space3))).of_isClosed_subset ?_ fun z hz => ⟨(z 0, z 1, z 2), hz, ?_⟩
  · have h : ∀ i : Fin 3, Continuous fun z : Space3 => z i := fun i => by fun_prop
    exact (h0.isClosed.preimage (h 0)).inter
      ((h1.isClosed.preimage (h 1)).inter (h2.isClosed.preimage (h 2)))
  · exact (atHeight_eq z (z 2)).symm.trans (atHeight_self z)

/-- The holonomy of a family of leaves fixes zero and is Lipschitz, with its inverse. -/
theorem IsLeafFamily.exists_lipschitzWith_holonomy (h : IsLeafFamily a r ρ H g) :
    g 0 = 0 ∧ ∃ L, LipschitzWith L g ∧ LipschitzWith L g.symm := by
  obtain ⟨C, h1, h2⟩ := h.isBilipschitzFamily
  have hr := h.pos
  have hρ := h.pos'
  have h3 : ∀ l, H (1, 0) l = g l := fun l => by
    simpa using h.eq_holonomy 0 ⟨by linarith, hr⟩ 0 ⟨by linarith, hρ⟩ l
  refine ⟨by rw [← h3, h.apply_zero 1 ⟨by linarith, by linarith⟩], C,
    LipschitzWith.of_dist_le_mul fun x y => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · have h4 := h1.dist_le_mul ((1, 0), x) ((1, 0), y)
    rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, h3, h3] at h4
  · have h4 : ∀ x y, x ≤ y → dist (g.symm x) (g.symm y) ≤ C * dist x y := fun x y hxy => by
      have h5 := h2 (1, 0) _ _ (g.symm.monotone hxy)
      rw [h3, h3, g.apply_symm_apply, g.apply_symm_apply] at h5
      rwa [dist_comm, dist_comm x, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy),
        abs_of_nonneg (sub_nonneg.2 (g.symm.monotone hxy))]
    rcases le_total x y with hxy | hxy
    · exact h4 x y hxy
    · rw [dist_comm, dist_comm x]
      exact h4 y x hxy

/-- A small twist is a twist of a larger size. -/
theorem IsTwist.mono {δ : ℝ} (h : IsTwist g δ f k σ J) (hδ : δ ≤ κ) : IsTwist g κ f k σ J :=
  { h with subset := h.subset.trans (Ioo_subset_Ioo (neg_le_neg hδ) hδ) }

/-- The two leaves between which the twisted form interpolates are close if the twist is small. -/
theorem IsTwistedTube.abs_sub_le (h : IsTwistedTube a r ρ κ κ' H g f k σ J) {C : ℝ≥0}
    (hC : LipschitzWith C fun q : (ℝ × ℝ) × ℝ => H q.1 q.2) {δ : ℝ} (hδ : 0 ≤ δ)
    (hJ : IsTwist g δ f k σ J) (z : Space3) :
    |h.first z - z 2| ≤ C * (2 * δ) ∧ |h.second z - z 2| ≤ C * (2 * δ) := by
  have h1 := h.twistedHeight_label z
  have h2 : |h.second z - h.first z| ≤ C * (2 * δ) := by
    have h3 := hC.dist_le_mul ((z 0, z 1), turning f k r (z 0) (h.label z))
      ((z 0, z 1), h.label z)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
    by_cases hl : h.label z ∈ J
    · have h4 := hJ.subset hl
      have h5 := hJ.turning_mem_Ioo (r := r) (t := z 0) h4
      exact abs_le.2 ⟨by linarith [h4.2, h5.1], by linarith [h4.1, h5.2]⟩
    · rw [hJ.turning_eq_self hl, dist_self]
      linarith
  have h3 := step_mem_Icc (σ := σ) (κ := κ) (y := z 1)
  have h4 : (1 - step σ κ (z 1)) * h.first z + step σ κ (z 1) * h.second z = z 2 := h1
  constructor
  · rw [show h.first z - z 2 = -(step σ κ (z 1) * (h.second z - h.first z)) by rw [← h4]; ring,
      abs_neg, abs_mul, abs_of_nonneg h3.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h3.2).trans h2
  · rw [show h.second z - z 2 = (1 - step σ κ (z 1)) * (h.second z - h.first z) by rw [← h4]; ring,
      abs_mul, abs_of_nonneg (sub_nonneg.2 h3.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [h3.1])).trans h2

/-- The product of a form between two leaves with a two-form is positive if the leaves are close. -/
theorem exists_blend_pos (ha : Continuous a) (hb : Continuous b) {D : Set Space3} (hD : IsCompact D)
    (hab : ∀ z ∈ D, 0 < Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (a z) (b z)
      fun i => EuclideanSpace.single i 1) (σ κ : ℝ) :
    ∃ θ > 0, ∀ z ∈ D, ∀ A B : Space3 → ℝ, |A z - z 2| < θ → |B z - z 2| < θ →
      0 < Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (blend a (step σ κ) A B z) (b z)
        fun i => EuclideanSpace.single i 1 := by
  let F : Space3 × ℝ × ℝ → Space3 [⋀^Fin 1]→L[ℝ] ℝ := fun q =>
    blend a (step σ κ) (fun _ => q.2.1) (fun _ => q.2.2) q.1
  have hη : Continuous (step σ κ) := contDiff_step.continuous
  have hη' : Continuous (deriv (step σ κ)) := contDiff_step.continuous_deriv (by simp)
  have hF : Continuous F := by
    have h1 : Continuous fun q : Space3 × ℝ × ℝ => atHeight q.1 q.2.1 := by
      unfold atHeight
      fun_prop
    have h2 : Continuous fun q : Space3 × ℝ × ℝ => atHeight q.1 q.2.2 := by
      unfold atHeight
      fun_prop
    have h3 : Continuous fun q : Space3 × ℝ × ℝ => q.1 1 := by fun_prop
    exact (((continuous_const.sub (hη.comp h3)).smul (ha.comp h1)).add
      ((hη.comp h3).smul (ha.comp h2))).sub
        (((by fun_prop : Continuous fun q : Space3 × ℝ × ℝ => q.2.2 - q.2.1).mul
          (hη'.comp h3)).smul continuous_const)
  let G : Space3 × ℝ × ℝ → ℝ := fun q => Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (F q)
    (b q.1) fun i => EuclideanSpace.single i 1
  have hG : Continuous G := by
    simp only [G, Manifold.wedgeOneAt_mul_apply_three]
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((ContinuousAlternatingMap.apply ℝ Space3 ℝ _).continuous.comp hF).mul
      ((ContinuousAlternatingMap.apply ℝ Space3 ℝ _).continuous.comp (hb.comp continuous_fst))
  have hd : Continuous fun z : Space3 => (z, z 2, z 2) := by fun_prop
  obtain ⟨θ, hθ, h1⟩ := (hD.image hd).exists_thickening_subset_open
    (isOpen_lt continuous_const hG) (by
      rintro _ ⟨z, hz, rfl⟩
      have : F (z, z 2, z 2) = a z := by
        simp only [F, blend, atHeight_self, sub_self, zero_mul, zero_smul, sub_zero, ← add_smul,
          sub_add_cancel, one_smul]
      change 0 < G _
      simp only [G, this]
      exact hab z hz)
  refine ⟨θ, hθ, fun z hz A B hA hB => h1 (a := (z, A z, B z)) ?_⟩
  refine Metric.mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hz, ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq, dist_self]
  exact max_lt hθ (max_lt hA hB)

/-- A family of leaves whose holonomy moves points near the axis has small twists. -/
theorem IsLeafFamily.exists_isTwistedTube (h : IsLeafFamily a r ρ H g)
    (ha : ∀ z, ∃ K, ∃ U ∈ 𝓝 z, LipschitzOnWith K a U) (hb : Continuous b) {ε : ℝ} (hε : 0 < ε)
    (hab : ∀ z : Space3, z 1 ∈ Ioo (-ε) ε → z 2 ∈ Ioo (-ε) ε →
      0 < Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (a z) (b z)
        fun i => EuclideanSpace.single i 1) {P : ℝ → Prop}
    (hP : ∀ δ > 0, ∃ l, |l| < δ ∧ g l ≠ l ∧ P l) :
    ∃ κ κ' f k σ J, κ ≤ ε ∧ κ' ≤ ε ∧ (∃ l ∈ J, P l) ∧ ∃ T : IsTwistedTube a r ρ κ κ' H g f k σ J,
      ∀ z ∈ region r κ κ', 0 < Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (T.form z) (b z)
        fun i => EuclideanSpace.single i 1 := by
  obtain ⟨C, hC, hC'⟩ := id h.isBilipschitzFamily
  have hC0 : (0 : ℝ) ≤ C := C.coe_nonneg
  have hr := h.pos
  have hr1 := h.le
  have hρ := h.pos'
  -- the size of the tube
  set κ' := min (ε / 2) (ρ / (2 * (C + 1)))
  have hκ' : 0 < κ' := by positivity
  have hκ'ε : κ' ≤ ε / 2 := min_le_left _ _
  have hκ'ρ : κ' * (2 * (C + 1)) ≤ ρ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  set κ := min κ' (min ρ (κ' / (2 * (C + 1))))
  have hκ : 0 < κ := by positivity
  have hκκ' : κ ≤ κ' := min_le_left _ _
  have hκρ : κ ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hκC : κ * (2 * (C + 1)) ≤ κ' :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hH : ∀ t ∈ Ioo (-r) (1 + r), ∀ y ∈ Ioo (-κ) κ, ∀ l ∈ Ioo (-κ) κ, |H (t, y) l| < κ' / 2 := by
    intro t ht y hy l hl
    have h1 := hC.dist_le_mul ((t, y), l) ((t, 0), 0)
    rw [h.apply_zero t ht, Prod.dist_eq, Prod.dist_eq, dist_self, dist_zero_right, dist_zero_right,
      dist_zero_right, max_eq_right (norm_nonneg _), Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs] at h1
    have h2 : max |y| |l| < κ := max_lt (abs_lt.2 hy) (abs_lt.2 hl)
    nlinarith
  -- the size of the twist
  have hac : Continuous a := continuous_iff_continuousAt.2 fun z => by
    obtain ⟨K, U, hU, hK⟩ := ha z
    exact hK.continuousOn.continuousAt hU
  set D : Set Space3 := {z | z 0 ∈ Icc (-r) (1 + r) ∧ z 1 ∈ Icc (-κ) κ ∧ z 2 ∈ Icc (-κ') κ'}
  have hD : IsCompact D := isCompact_box isCompact_Icc isCompact_Icc isCompact_Icc
  have hDab : ∀ z ∈ D, 0 < Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (a z) (b z)
      fun i => EuclideanSpace.single i 1 := fun z hz =>
    hab z ⟨by linarith [hz.2.1.1], by linarith [hz.2.1.2]⟩
      ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
  obtain ⟨θ₁, hθ₁, h1⟩ := exists_blend_pos hac hb hD hDab 1 κ
  obtain ⟨θ₂, hθ₂, h2⟩ := exists_blend_pos hac hb hD hDab (-1) κ
  set δ := min κ (min θ₁ θ₂ / (4 * (C + 1)))
  have hδ : 0 < δ := by positivity
  have hδκ : δ ≤ κ := min_le_left _ _
  have hδC : δ * (4 * (C + 1)) ≤ min θ₁ θ₂ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hδθ : C * (2 * δ) < min θ₁ θ₂ := by nlinarith
  obtain ⟨hg0, L, hg, hg'⟩ := h.exists_lipschitzWith_holonomy
  obtain ⟨δ', hδ', htw⟩ := exists_isTwist hg hg' hg0 hδ
  obtain ⟨l, hl, hgl, hPl⟩ := hP δ' hδ'
  obtain ⟨f, k, σ, J, hJ, hlJ⟩ := htw l hl hgl
  have T : IsTwistedTube a r ρ κ κ' H g f k σ J := ⟨h, ha, hJ.mono hδκ, hκ, hκρ,
    fun t ht y hy l hl => abs_lt.1 (hH t ht y hy l hl), fun t ht y hy l hl => by
      have h0 : |l| ≤ C * |H (t, y) l - H (t, y) 0| := by
        rcases le_total 0 l with h3 | h3
        · have h4 := hC' (t, y) 0 l h3
          rw [sub_zero] at h4
          rw [abs_of_nonneg h3]
          exact h4.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC0)
        · have h4 := hC' (t, y) l 0 h3
          rw [zero_sub] at h4
          rw [abs_of_nonpos h3, abs_sub_comm]
          exact h4.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC0)
      have h3 := hH t ht y hy 0 ⟨by linarith, hκ⟩
      have h4 := abs_sub (H (t, y) l) (H (t, y) 0)
      have h5 := abs_lt.2 hl
      exact abs_lt.1 (by nlinarith)⟩
  refine ⟨κ, κ', f, k, σ, J, by linarith, by linarith, ⟨l, hlJ, hPl⟩, T, fun z hz => ?_⟩
  have hzD : z ∈ D := ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2.1,
    Ioo_subset_Icc_self hz.2.2⟩
  obtain ⟨h3, h4⟩ := T.abs_sub_le hC hδ.le hJ z
  rcases hJ.sign with rfl | rfl
  · exact h1 z hzD T.first T.second (h3.trans_lt (hδθ.trans_le (min_le_left _ _)))
      (h4.trans_lt (hδθ.trans_le (min_le_left _ _)))
  · exact h2 z hzD T.first T.second (h3.trans_lt (hδθ.trans_le (min_le_right _ _)))
      (h4.trans_lt (hδθ.trans_le (min_le_right _ _)))

end FurtherProofs.TautFoliation
