/-
Two bouquets of loops that are rays of one disc near their common point.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.BouquetBook

/-!
# Two stars in one disc

Loops at a point that are rays of a disc near it are put together with other such loops, which leave
and reach the point along different rays.

## Main results

* `FurtherProofs.ContactClass.IsBouquet.sumElim`: two bouquets make up a bouquet.
* `FurtherProofs.ContactClass.IsStar.sumElim`: two stars make up a star.
* `FurtherProofs.ContactClass.IsStar.eventually_eq_of_ne`: near the point they meet there only.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {κ κ' : Type*}
  {w : M} {g : κ → ℝ → M} {g' : κ' → ℝ → M} {χ : ℂ → M} {a : κ × Bool → ℂ} {a' : κ' × Bool → ℂ}

/-- The loops do not return to the point in between. -/
theorem IsBouquet.apply_ne (hg : IsBouquet w g) {k : κ} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    g k u ≠ w := fun he =>
  hu.1.ne' (hg.eq_of_eq k k u hu 0 ⟨le_rfl, zero_le_one⟩ (he.trans (hg.apply_zero k).symm)).2

/-- Some of the loops. -/
theorem IsBouquet.comp_injective (h : IsBouquet w g) {f : κ' → κ} (hf : Injective f) :
    IsBouquet w (g ∘ f) where
  contMDiff k := h.contMDiff (f k)
  mfderiv_ne_zero k := h.mfderiv_ne_zero (f k)
  apply_zero k := h.apply_zero (f k)
  apply_one k := h.apply_one (f k)
  eq_of_eq k l u hu v hv he := (h.eq_of_eq (f k) (f l) u hu v hv he).imp_left fun he => hf he

/-- Two bouquets that meet in their common point only make up a bouquet. -/
theorem IsBouquet.sumElim (hg : IsBouquet w g) (hg' : IsBouquet w g')
    (h : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ l, ∀ v ∈ Icc (0 : ℝ) 1, g k u = g' l v → g k u = w) :
    IsBouquet w (Sum.elim g g') where
  contMDiff := Sum.rec hg.contMDiff hg'.contMDiff
  mfderiv_ne_zero := Sum.rec hg.mfderiv_ne_zero hg'.mfderiv_ne_zero
  apply_zero := Sum.rec hg.apply_zero hg'.apply_zero
  apply_one := Sum.rec hg.apply_one hg'.apply_one
  eq_of_eq := by
    rintro (k | l) (k' | l') u hu v hv he
    · exact (hg.eq_of_eq k k' u hu v hv he).imp_left (congrArg _)
    · exact absurd (h k u (Ioo_subset_Icc_self hu) l' v hv he) (hg.apply_ne hu)
    · exact absurd (he.trans (h k' v hv l u (Ioo_subset_Icc_self hu) he.symm)) (hg'.apply_ne hu)
    · exact (hg'.eq_of_eq l l' u hu v hv he).imp_left (congrArg _)

/-- Two stars with different rays in one disc make up a star. -/
theorem IsStar.sumElim (h : IsStar g χ a) (h' : IsStar g' χ a') (ha : ∀ p q, a p ≠ a' q) :
    IsStar (Sum.elim g g') χ
      fun p => Sum.elim (fun k => a (k, p.2)) (fun l => a' (l, p.2)) p.1 where
  contMDiffAt := h.contMDiffAt
  injective_mfderiv := h.injective_mfderiv
  injective := by
    rintro ⟨k | l, b⟩ ⟨k' | l', b'⟩ he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.injective he)
      rfl
    · exact absurd he (ha _ _)
    · exact absurd he.symm (ha _ _)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h'.injective he)
      rfl
  norm_eq := by
    rintro ⟨k | l, b⟩
    exacts [h.norm_eq _, h'.norm_eq _]
  eq_ray := Sum.rec h.eq_ray h'.eq_ray

variable [T2Space M]

/-- Near their common point the loops of a star are its rays. -/
theorem IsStar.eventually_exists_ray [Finite κ] (h : IsStar g χ a) (hg : IsBouquet w g) {U : Set ℂ}
    (hU : U ∈ 𝓝 0) : ∀ᶠ x in 𝓝 w, ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, g k u = x →
      ∃ (b : Bool) (r : ℝ), 0 ≤ r ∧ r * a (k, b) ∈ U ∧ χ (r * a (k, b)) = x := by
  refine eventually_all.2 fun k => ?_
  have hray : ∀ b, ∀ᶠ u : ℝ in 𝓝 0, (u : ℂ) * a (k, b) ∈ U := fun b =>
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually hU
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff_ball.1
    ((h.eq_ray k).and ((hray false).and (hray true)))
  obtain ⟨ε, hε, hεη, hε2⟩ : ∃ ε > 0, ε < η ∧ ε < 1 / 2 :=
    ⟨min (η / 2) (1 / 4), by positivity, by linarith [min_le_left (η / 2) (1 / 4)],
      by linarith [min_le_right (η / 2) (1 / 4)]⟩
  have h2 : ∀ᶠ x in 𝓝 w, x ∉ g k '' Icc ε (1 - ε) :=
    (isCompact_Icc.image (hg.contMDiff k).continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨u, hu, he⟩ => hg.apply_ne ⟨hε.trans_le hu.1, by linarith [hu.2]⟩ he
  filter_upwards [h2] with x hx u hu he
  have h3 : u < ε ∨ 1 - u < ε := by
    by_contra! h3
    exact hx ⟨u, ⟨h3.1, by linarith [h3.2]⟩, he⟩
  have h4 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  rcases h3 with h3 | h3
  · have h5 := h1 u (mem_ball_zero_iff.2 ((Real.norm_of_nonneg hu.1).trans_lt (h3.trans hεη)))
    exact ⟨false, u, hu.1, h5.2.1, h5.1.1.symm.trans he⟩
  · have h5 := h1 (1 - u) (mem_ball_zero_iff.2 ((Real.norm_of_nonneg h4).trans_lt (h3.trans hεη)))
    exact ⟨true, 1 - u, h4, h5.2.2, h5.1.2.symm.trans (by rwa [sub_sub_cancel])⟩

/-- Stars with different rays in one disc meet near their common point in this point only. -/
theorem IsStar.eventually_eq_of_ne [Finite κ] [Finite κ'] (h : IsStar g χ a) (hg : IsBouquet w g)
    (h' : IsStar g' χ a') (hg' : IsBouquet w g') {U : Set ℂ} (hU : U ∈ 𝓝 0) (hχ : InjOn χ U)
    (ha : ∀ p q, a p ≠ a' q) : ∀ᶠ x in 𝓝 w, (∃ k, ∃ u ∈ Icc (0 : ℝ) 1, g k u = x) →
      (∃ l, ∃ v ∈ Icc (0 : ℝ) 1, g' l v = x) → x = w := by
  filter_upwards [h.eventually_exists_ray hg hU, h'.eventually_exists_ray hg' hU]
  rintro x h1 h2 ⟨k, u, hu, hx⟩ ⟨l, v, hv, hx'⟩
  obtain ⟨b, r, hr, hrU, hrx⟩ := h1 k u hu hx
  obtain ⟨c, s, hs, hsU, hsx⟩ := h2 l v hv hx'
  have h3 := hχ hrU hsU (hrx.trans hsx.symm)
  have h4 := congrArg norm h3
  rw [norm_mul, norm_mul, h.norm_eq, h'.norm_eq, mul_one, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hr, Real.norm_of_nonneg hs] at h4
  subst h4
  rcases eq_or_ne r 0 with rfl | h0
  · rw [Complex.ofReal_zero, zero_mul] at hrx
    have h5 := (h.eq_ray k).self_of_nhds.1
    rw [Complex.ofReal_zero, zero_mul] at h5
    rw [← hrx, ← h5, hg.apply_zero]
  · exact absurd (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) h3) (ha _ _)

end FurtherProofs.ContactClass
