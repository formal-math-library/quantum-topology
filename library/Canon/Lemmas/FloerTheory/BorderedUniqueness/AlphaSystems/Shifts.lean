/-
Small shifts of the centres of a capped surface and the motion of a line under its centre.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Steps
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Canon.Lemmas.Sutured.Slides.Capping

/-!
# Shifts in the discs and the motion of a line

The centres of a capped surface are shifted by small vectors of their discs by diffeomorphisms
which depend smoothly on the vectors.  In the plane a supported family pushes the line at height
two down to the profile of a slide, and the point at height five to the origin.

## Main results

* `FloerTheory.BorderedUniqueness.exists_capShifts`: the shifts.
* `FloerTheory.BorderedUniqueness.exists_slideMotion`: the motion of the line.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Sutured.Slides FloerTheory.BorderedMoves Manifold

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Shifts

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ} {γ : Fin n → Circle → X}
  (C : Capping γ)

/-- Each disc is an open set. -/
theorem isOpenEmbedding_cap (p : Fin n × Bool) :
    Topology.IsOpenEmbedding (C.cap p) ∧
      ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (C.cap p) z) := by
  have hb : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (C.cap p) z) := fun z =>
    ⟨C.injective_mfderiv_cap p z, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (C.cap p) z).toLinearMap) rfl).1
      (C.injective_mfderiv_cap p z)⟩
  exact ⟨Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (C.contMDiff_cap p).continuous
    (C.injective_cap p) (Manifold.isOpenMap_of_bijective_mfderiv
      ((C.contMDiff_cap p).of_le (by simp)) hb), hb⟩

/-- **Shifts in the discs.**  About a point off the centres nothing moves. -/
theorem exists_capShifts {x₀ : C.Surface} (hx₀ : x₀ ∉ range C.centre) :
    ∃ ρ > 0, ∃ N ∈ 𝓝 x₀,
      ∃ τ : (Fin n × Bool → ℂ) → C.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Surface,
        ContMDiff (𝓘(ℝ, Fin n × Bool → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
          (fun q : (Fin n × Bool → ℂ) × C.Surface => τ q.1 q.2) ∧
        (∀ x, τ 0 x = x) ∧ (∀ v, ∀ x ∈ N, τ v x = x) ∧
        ∀ v p z, ‖z‖ ≤ ρ → ‖v p‖ ≤ ρ → τ v (C.cap p z) = C.cap p (z + v p) := by
  classical
  suffices h : ∀ S : Finset (Fin n × Bool), ∃ ρ > 0, ∃ N ∈ 𝓝 x₀,
      ∃ τ : (Fin n × Bool → ℂ) → C.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Surface,
        ContMDiff (𝓘(ℝ, Fin n × Bool → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
          (fun q : (Fin n × Bool → ℂ) × C.Surface => τ q.1 q.2) ∧
        (∀ x, τ 0 x = x) ∧ (∀ v, ∀ x ∈ N, τ v x = x) ∧
        (∀ v p, p ∉ S → ∀ z, τ v (C.cap p z) = C.cap p z) ∧
        ∀ v, ∀ p ∈ S, ∀ z, ‖z‖ ≤ ρ → ‖v p‖ ≤ ρ → τ v (C.cap p z) = C.cap p (z + v p) by
    obtain ⟨ρ, hρ, N, hN, τ, h1, h2, h3, -, h5⟩ := h Finset.univ
    exact ⟨ρ, hρ, N, hN, τ, h1, h2, h3, fun v p => h5 v p (Finset.mem_univ p)⟩
  intro S
  induction S using Finset.induction with
  | empty =>
    exact ⟨1, one_pos, univ, univ_mem, fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) C.Surface ∞,
      contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ h => absurd h (Finset.notMem_empty _)⟩
  | insert p S hp ih =>
    obtain ⟨ρ₀, hρ₀, N₀, hN₀, τ₀, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨ho, hb⟩ := isOpenEmbedding_cap C p
    obtain ⟨R, hR, hRx⟩ : ∃ R > 0, x₀ ∉ C.cap p '' closedBall 0 R := by
      by_cases hr : x₀ ∈ range (C.cap p)
      · obtain ⟨z, rfl⟩ := hr
        have hz : z ≠ 0 := fun h => hx₀ ⟨p, by rw [h]; rfl⟩
        refine ⟨‖z‖ / 2, half_pos (norm_pos_iff.2 hz), fun ⟨w, hw, hwz⟩ => ?_⟩
        rw [C.injective_cap p hwz, mem_closedBall_zero_iff] at hw
        linarith [norm_pos_iff.2 hz]
      · exact ⟨1, one_pos, fun h => hr (image_subset_range _ _ h)⟩
    obtain ⟨ε, T, hε, hT, hT', hfix, htr, hT0⟩ :=
      BumpTranslation.exists_family (0 : ℂ) (r := R / 2) (half_pos hR)
    have hTd : ∀ v z, Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (T v) z) := fun v z => by
      let e : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
        { toEquiv := (T v).toEquiv
          contMDiff_toFun := (hT.comp (contDiff_const.prodMk contDiff_id)).contMDiff
          contMDiff_invFun := (hT'.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
      exact ((e.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv (by simp)).bijective
    obtain ⟨τ₁, g1, g2, g3, g4⟩ := Manifold.exists_diffeomorph_family_extend (J := 𝓘(ℝ, ℂ)) ho
      (C.contMDiff_cap p) hb (g := fun v z => T v z)
      (by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hT.contMDiff)
      (fun v => (T v).bijective) hTd (isCompact_closedBall (0 : ℂ) R) fun v z hz => hfix v z fun h =>
        hz (ball_subset_closedBall (by rwa [mul_div_cancel₀ R two_ne_zero] at h))
    have hother : ∀ v q, q ≠ p → ∀ z, τ₁ v (C.cap q z) = C.cap q z := fun v q hq z =>
      g4 v _ fun ⟨w, _, hw⟩ => disjoint_left.1 (C.disjoint_cap hq) (mem_range_self z) ⟨w, hw⟩
    refine ⟨min ρ₀ (min ε (R / 2)), lt_min hρ₀ (lt_min hε (half_pos hR)),
      N₀ ∩ (C.cap p '' closedBall 0 R)ᶜ, inter_mem hN₀
        (((isCompact_closedBall (0 : ℂ) R).image
          (C.contMDiff_cap p).continuous).isClosed.isOpen_compl.mem_nhds hRx),
      fun v => (τ₀ v).trans (τ₁ (v p)), ?_, fun x => ?_, fun v x hx => ?_, fun v q hq z => ?_,
      fun v q hq z hz hv => ?_⟩
    · exact g1.comp (f := fun q : (Fin n × Bool → ℂ) × C.Surface => (q.1 p, τ₀ q.1 q.2))
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Bool => ℂ) p).contMDiff.comp
          contMDiff_fst).prodMk h1)
    · show τ₁ _ (τ₀ 0 x) = x
      rw [h2]
      exact g3 0 (funext hT0) x
    · show τ₁ (v p) (τ₀ v x) = x
      rw [h3 v x hx.1, g4 _ _ hx.2]
    · obtain ⟨hqp, hqS⟩ : q ≠ p ∧ q ∉ S := by simpa using hq
      show τ₁ (v p) (τ₀ v (C.cap q z)) = _
      rw [h4 v q hqS, hother _ q hqp]
    · show τ₁ (v p) (τ₀ v (C.cap q z)) = _
      rcases Finset.mem_insert.1 hq with rfl | hqS
      · rw [h4 v q hp, g2, htr _ (hv.trans ((min_le_right _ _).trans (min_le_left _ _))) z
          (mem_closedBall_zero_iff.2 (hz.trans ((min_le_right _ _).trans (min_le_right _ _))))]
      · rw [h5 v q hqS z (hz.trans (min_le_left _ _)) (hv.trans (min_le_left _ _)),
          hother _ q fun h => hp (h ▸ hqS)]

end Shifts

/-- A family of the line which moves the points between minus three and five down at unit speed
until the time five has passed. -/
theorem exists_lineDescent : ∃ θ : ℝ → ℝ → ℝ, IsSupportedFamily (ball (0 : ℝ) 21) θ ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (2 : ℝ) 5, θ t y = y - 5 * t := by
  obtain ⟨ε, T, hε, hT, hT', hfix, htr, h0⟩ :=
    BumpTranslation.exists_family (0 : ℝ) (r := 10) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (5 / ε)
  have hN0 : 0 < (N : ℝ) := lt_of_le_of_lt (div_nonneg (by norm_num) hε.le) hN
  have key : ∀ j ≤ N, ∃ θ : ℝ → ℝ → ℝ, IsSupportedFamily (ball (0 : ℝ) 21) θ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (2 : ℝ) 5, θ t y = y - j * (5 / N * t) := by
    intro j hj
    induction j with
    | zero => exact ⟨_, IsSupportedFamily.refl _, fun t _ y _ => by simp⟩
    | succ j ih =>
      obtain ⟨θ, hθ, he⟩ := ih (Nat.le_of_succ_le hj)
      have hTt : IsSupportedFamily (ball (0 : ℝ) 21) fun t y => T (-(5 / N * t)) y := by
        refine ⟨hT.comp ((contDiff_const.mul contDiff_fst).neg.prodMk contDiff_snd),
          fun y => by simp [h0], ⟨fun t y => (T (-(5 / N * t))).symm y,
            hT'.comp ((contDiff_const.mul contDiff_fst).neg.prodMk contDiff_snd), fun t y =>
              ⟨(T _).symm_apply_apply y, (T _).apply_symm_apply y⟩⟩,
          closedBall 0 (2 * 10), isCompact_closedBall _ _, closedBall_subset_ball (by norm_num),
          fun t y hy => hfix _ y fun h => hy (ball_subset_closedBall h)⟩
      refine ⟨_, hTt.comp hθ, fun t ht y hy => ?_⟩
      show T (-(5 / N * t)) (θ t y) = _
      rw [he t ht y hy]
      have hs : 0 ≤ 5 / N * t ∧ 5 / N * t ≤ 5 / N :=
        ⟨mul_nonneg (div_nonneg (by norm_num) hN0.le) ht.1,
          mul_le_of_le_one_right (div_nonneg (by norm_num) hN0.le) ht.2⟩
      have hjN : (j : ℝ) * (5 / N * t) ≤ 5 := by
        calc (j : ℝ) * (5 / N * t) ≤ N * (5 / N) :=
            mul_le_mul (Nat.cast_le.2 (Nat.le_of_succ_le hj)) hs.2 hs.1 hN0.le
          _ = 5 := by field_simp
      rw [htr _ ?_ _ ?_]
      · push_cast; ring
      · rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hs.1]
        refine hs.2.trans ?_
        rw [div_le_iff₀ hN0]
        rw [div_lt_iff₀ hε] at hN
        linarith
      · rw [mem_closedBall, Real.dist_0_eq_abs, abs_le]
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hs.1
        constructor <;> linarith [hy.1, hy.2]
  obtain ⟨θ, hθ, he⟩ := key N le_rfl
  exact ⟨θ, hθ, fun t ht y hy => by rw [he t ht y hy]; field_simp⟩

/-- **The motion of a line.**  Points of the line at height two either stay or move within the
closed disc of radius four. -/
theorem exists_slideMotion : ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily (ball (0 : ℂ) 30) Θ ∧
    Θ 1 (5 * Complex.I) = 0 ∧
    ∀ z : ℂ, z.im = 2 → Θ 1 z = ⟨z.re, slideProfile z.re⟩ ∧
      (Θ 1 z = z ∨ (z ∈ closedBall 0 4 ∧ Θ 1 z ∈ closedBall 0 4)) := by
  obtain ⟨θ, hθ, he⟩ := exists_lineDescent
  set φ : ℝ → ℝ := fun x => Real.smoothTransition (x + 3) * Real.smoothTransition (3 - x)
  have hφ : ContDiff ℝ ∞ φ :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hφ0 : ∀ x ∉ Icc (-3 : ℝ) 3, φ x = 0 := fun x hx => by
    rcases not_and_or.1 hx with h | h
    · simp [φ, Real.smoothTransition.zero_of_nonpos (show x + 3 ≤ 0 by linarith)]
    · simp [φ, Real.smoothTransition.zero_of_nonpos (show 3 - x ≤ 0 by linarith)]
  have hφ01 : ∀ x, φ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hΦ := hθ.fibre_snd (V := ball (0 : ℝ) 4) hφ isCompact_Icc
    (fun x hx => by rw [mem_ball, Real.dist_0_eq_abs, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    hφ0
  set e : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  obtain ⟨h1, h2, ⟨Φ', h3, h4⟩, K, hK, hKsub, hid⟩ := hΦ
  have hre : ∀ p : ℝ × ℝ, e p = ⟨p.1, p.2⟩ := fun p => Complex.ext (by simp [e]) (by simp [e])
  refine ⟨fun t z => e (((z.re, θ (t * φ z.re) z.im))),
    ⟨e.contDiff.comp (h1.comp (contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd))),
      fun z => ?_, ⟨fun t z => e (Φ' t (e.symm z)),
        e.contDiff.comp (h3.comp (contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd))),
        fun t z => ?_⟩, e '' K, hK.image e.continuous, ?_, fun t z hz => ?_⟩, ?_, fun z hz => ?_⟩
  · exact Complex.ext (by simp [hre]) (by simp [hre, hθ.2.1])
  · have := h4 t (e.symm z)
    exact ⟨(congrArg e ((congrArg (Φ' t) (e.symm_apply_apply _)).trans this.1)).trans
        (e.apply_symm_apply z), (congrArg e this.2).trans (e.apply_symm_apply z)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hx, hy⟩ := hKsub hp
    rw [mem_ball, Real.dist_0_eq_abs] at hx hy
    rw [mem_ball_zero_iff, hre]
    exact lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) (by show |p.1| + |p.2| < 30; linarith)
  · show e _ = z
    have h := hid t (e.symm z) fun h => hz ⟨_, h, e.apply_symm_apply z⟩
    exact (congrArg e h).trans (e.apply_symm_apply z)
  · have hφ1 : φ 0 = 1 := by
      simp [φ, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 by norm_num)]
    show e (_, _) = _
    rw [hre]
    refine Complex.ext (by simp) ?_
    simp [hφ1, he 1 ⟨zero_le_one, le_rfl⟩ 5 ⟨by norm_num, le_rfl⟩]
  · have h1 : θ (1 * φ z.re) z.im = slideProfile z.re := by
      rw [one_mul, hz, he _ (hφ01 _) 2 ⟨le_rfl, by norm_num⟩]
      rfl
    simp only [hre, h1]
    refine ⟨trivial, ?_⟩
    by_cases hx : z.re ∈ Icc (-3 : ℝ) 3
    · have hhalf : ∀ u ≤ (1 / 2 : ℝ), Real.smoothTransition u ≤ 1 / 2 := fun u hu =>
        (Real.smoothTransition.monotone hu).trans (le_of_eq (by
          have h := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
          rw [Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
          field_simp
          ring))
      have hcase : slideProfile z.re ∈ Icc (-3 : ℝ) 2 ∧
          (5 / 2 < |z.re| → -(1 / 2 : ℝ) ≤ slideProfile z.re) := by
        have := hφ01 z.re
        refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
        · show -3 ≤ 2 - 5 * φ z.re; linarith [this.2]
        · show 2 - 5 * φ z.re ≤ 2; linarith [this.1]
        · have : φ z.re ≤ 1 / 2 := by
            rcases lt_abs.1 h with h | h
            · exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
                (Real.smoothTransition.le_one _)).trans (hhalf _ (by linarith))
            · exact (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
                (Real.smoothTransition.le_one _)).trans (hhalf _ (by linarith))
          show -(1 / 2) ≤ 2 - 5 * φ z.re
          linarith
      obtain ⟨⟨l1, l2⟩, l3⟩ := hcase
      right
      simp only [mem_closedBall_zero_iff]
      refine ⟨(sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_,
        (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_⟩
      · rw [Complex.sq_norm, Complex.normSq_apply, hz]
        nlinarith [hx.1, hx.2]
      · rw [Complex.sq_norm, Complex.normSq_apply]
        show z.re * z.re + slideProfile z.re * slideProfile z.re ≤ _
        rcases le_or_gt |z.re| (5 / 2) with h | h
        · obtain ⟨a, b⟩ := abs_le.1 h
          nlinarith
        · have := l3 h
          nlinarith [hx.1, hx.2]
    · left
      refine Complex.ext rfl ?_
      show slideProfile z.re = z.im
      rw [hz, show slideProfile z.re = 2 - 5 * φ z.re from rfl, hφ0 _ hx]
      norm_num

end FloerTheory.BorderedUniqueness

end
