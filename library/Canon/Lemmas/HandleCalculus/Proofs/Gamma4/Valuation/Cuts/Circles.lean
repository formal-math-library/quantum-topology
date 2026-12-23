/-
Cuts along the circles of a straight ball which have empty discs.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Tangency
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.CutSides
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneLevel
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneDiscs

/-!
# Circles on the levels and cuts

The boundary of a straight ball meets each level in finitely many circles, one of which has a
disc free of the others if there is any. Along such a circle there are cuts of arbitrarily small
scale whose boxes meet the boundary in the wall only.

## Main results

* `HandleCalculus.Gamma4.IsStraight.exists_circles`
* `HandleCalculus.Gamma4.exists_innermost`
* `HandleCalculus.Gamma4.IsStraight.exists_cut`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder cutBox)

/-- The differential of a diffeomorphism of the plane has a determinant of one sign. -/
theorem exists_det_sign (ψ : ℂ ≃ₘ[ℝ] ℂ) :
    ∃ σ : ℝ, σ ≠ 0 ∧
      ∀ x, 0 < LinearMap.det ((fderiv ℝ ψ x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) * σ := by
  set D : ℂ → ℝ := fun x => LinearMap.det ((fderiv ℝ ψ x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
  have hne : ∀ x, D x ≠ 0 := fun x h0 => by
    have h1 : (fderiv ℝ ψ.symm (ψ x)).comp (fderiv ℝ ψ x) = ContinuousLinearMap.id ℝ ℂ := by
      rw [← fderiv_comp x (ψ.symm.contDiff.differentiable (by simp) _)
        (ψ.contDiff.differentiable (by simp) _),
        show ⇑ψ.symm ∘ ⇑ψ = id from funext ψ.symm_apply_apply]
      exact fderiv_id
    have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)) h1
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at h2
    simp only [D] at h0
    rw [h0, mul_zero] at h2
    exact zero_ne_one h2
  refine ⟨D 0, hne 0, fun x => ?_⟩
  by_contra hx
  rw [not_lt] at hx
  have hc : Continuous D := ContinuousLinearMap.continuous_det.comp
    (ψ.contDiff.continuous_fderiv (by simp))
  obtain ⟨y, -, hy⟩ : ∃ y ∈ (univ : Set ℂ), D y = 0 := by
    rcases le_total (D x) 0 with h | h
    · exact isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ 0) hc.continuousOn
        ⟨h, by nlinarith [(hne x).lt_or_gt, h.lt_of_ne (hne x), hx]⟩
    · exact isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ x) hc.continuousOn
        ⟨by nlinarith [h.lt_of_ne' (hne x), hx], h⟩
  exact hne y hy

/-- **A circle with an empty disc** among finitely many disjoint circles. -/
theorem exists_innermost {n : ℕ} (ψ : Fin n → ℂ ≃ₘ[ℝ] ℂ)
    (hd : Pairwise (Disjoint on fun i => ψ i '' sphere 0 1)) (i₀ : Fin n) :
    ∃ i, ∀ j ≠ i, Disjoint (ψ j '' sphere 0 1) (ψ i '' closedBall 0 1) := by
  classical
  let inside : Fin n → Finset (Fin n) := fun i =>
    Finset.univ.filter fun j => ψ j '' sphere 0 1 ⊆ ψ i '' ball 0 1
  obtain ⟨i, -, hmin⟩ := Finset.univ.exists_min_image (fun i => (inside i).card)
    ⟨i₀, Finset.mem_univ _⟩
  refine ⟨i, fun j hj => ?_⟩
  rcases Canon.Alexander.subset_disc_or_compl (ψ i)
    ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ) zero_le_one).image _
      (ψ j).continuous.continuousOn).isPreconnected (hd hj) with hs | hs
  · exfalso
    have hin : j ∈ inside i := Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩
    refine (hmin j (Finset.mem_univ _)).not_gt (Finset.card_lt_card ?_)
    refine (Finset.ssubset_iff_of_subset fun k hk => ?_).2 ⟨j, hin, fun hjj => ?_⟩
    · simp only [inside, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.trans ((image_mono ball_subset_closedBall).trans
        (Canon.Alexander.closedDisc_subset_disc hs))
    · simp only [inside, Finset.mem_filter, Finset.mem_univ, true_and] at hjj
      exact Canon.Alexander.not_subset_disc_both hjj hjj
  · exact disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 (disjoint_image_of_injective (ψ i).injective disjoint_compl_right) hx' (hs hx)

namespace IsStraight

variable {A : Finset ℝ} {B : Set (ℂ × ℝ)} {a : ℝ}

/-- **The circles on a level.** -/
theorem exists_circles (hB : IsBall B) (hs : IsStraight A B) (ha : a ∈ A) :
    ∃ (n : ℕ) (ψ : Fin n → ℂ ≃ₘ[ℝ] ℂ), Pairwise (Disjoint on fun i => ψ i '' sphere 0 1) ∧
      ⋃ i, ψ i '' sphere 0 1 = {x : ℂ | ((x, a) : ℂ × ℝ) ∈ frontier B} := by
  obtain ⟨φ, -, rfl⟩ := id hB
  have hreg := isRegularLevel_image_iff.1 (hs.isRegularLevel ha)
  have hK : IsCompact {x : ℂ | ((x, a) : ℂ × ℝ) ∈ frontier (φ '' unitBall)} := by
    refine (hB.isCompact_frontier.image continuous_fst).of_isClosed_subset
      (isClosed_frontier.preimage (continuous_id.prodMk continuous_const))
      fun x hx => ⟨(x, a), hx, rfl⟩
  refine Canon.Alexander.exists_circles (h := fun x => ballFun φ (x, a)) isOpen_univ hK
    (subset_univ _) ((contDiff_ballFun φ).comp (contDiff_id.prodMk contDiff_const)).contDiffOn
    (fun x _ => by rw [mem_ofPred_eq, frontier_image_unitBall]; rfl) fun x hx => ?_
  rw [mem_ofPred_eq, frontier_image_unitBall] at hx
  obtain ⟨v, hv⟩ := hreg x hx
  intro h0
  refine hv ?_
  have hd : HasFDerivAt (fun y : ℂ => ballFun φ (y, a))
      ((fderiv ℝ (ballFun φ) (x, a)).comp ((ContinuousLinearMap.id ℝ ℂ).prod 0)) x :=
    ((contDiff_ballFun φ).differentiable (by simp) (x, a)).hasFDerivAt.comp (f := fun y => (y, a)) x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const a x))
  have := DFunLike.congr_fun (hd.fderiv.symm.trans h0) v
  simpa using this

/-- **Cuts along a circle with an empty disc**, of arbitrarily small scale. -/
theorem exists_cut (hs : IsStraight A B) (ha : a ∈ A) {ψ : ℂ ≃ₘ[ℝ] ℂ} {K' : Set ℂ}
    (hK' : IsClosed K') (hd : Disjoint K' (ψ '' closedBall 0 1))
    (hslice : {x : ℂ | ((x, a) : ℂ × ℝ) ∈ frontier B} = ψ '' sphere 0 1 ∪ K') {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : Cut) (κ : ℝ), c.IsAt A ∧ c.height = a ∧ c.chart = ψ ∧ |c.scale| < δ ∧ 0 < κ ∧
      c.map ⁻¹' frontier B ∩ cutBox κ = cylinder (Icc (-5) 5) := by
  obtain ⟨w, hw, hA⟩ := hs
  obtain ⟨σ, hσ, hdet⟩ := exists_det_sign ψ
  obtain ⟨η, hη, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    (t := ψ ⁻¹' K'ᶜ) (hK'.isOpen_compl.preimage ψ.continuous)
    fun y hy hm => disjoint_left.1 hd hm ⟨y, hy, rfl⟩
  -- the scale
  obtain ⟨r, hr, hrw, hrδ, hrgap⟩ : ∃ r > 0, 5 * r ≤ w ∧ r < δ ∧
      ∀ b ∈ A, b ≠ a → 10 * r < |b - a| := by
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 5 * r ≤ w ∧ r < δ ∧
        ∀ b ∈ A, b ≠ a → 10 * r < |b - a| := by
      refine ((Tendsto.eventually_le_const hw ?_).and ((eventually_lt_nhds hδ).filter_mono
        nhdsWithin_le_nhds |>.and ((Finset.eventually_all A).2 fun b hb => ?_))).mono fun r h => h
      · exact ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).mono_left
          nhdsWithin_le_nhds
      · rcases eq_or_ne b a with rfl | hne
        · exact .of_forall fun _ h => absurd rfl h
        · exact ((((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).mono_left
            nhdsWithin_le_nhds).eventually_lt_const (abs_pos.2 (sub_ne_zero.2 hne))).mono
              fun r h _ => h
    obtain ⟨r, hr, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨r, hr0, hr⟩
  set s : ℝ := if 0 < σ then r else -r
  have hs0 : |s| = r := by
    simp only [s]; split_ifs <;> simp [abs_of_pos hr]
  have hsne : s ≠ 0 := fun h => by rw [h, abs_zero] at hs0; linarith
  refine ⟨⟨ψ, a, s, hsne, fun x => ?_⟩, η,
    ⟨ha, fun b hb hne => show 10 * |s| < |b - a| from hs0.symm ▸ hrgap b hb hne⟩, rfl, rfl,
    show |s| < δ from hs0.symm ▸ hrδ, hη, ?_⟩
  · simp only [s]
    set D := LinearMap.det ((fderiv ℝ ψ x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
    have := hdet x
    split_ifs with h
    · exact mul_pos ((pos_iff_pos_of_mul_pos this).2 h) hr
    · nlinarith [(not_lt.1 h).lt_of_ne hσ, mul_pos hr hr]
  · ext ⟨x, z⟩
    simp only [mem_inter_iff, mem_preimage, Cut.map_apply]
    constructor
    · rintro ⟨hm, hx, hz⟩
      refine ⟨?_, hz⟩
      have hm' : ψ x ∈ {x : ℂ | ((x, a) : ℂ × ℝ) ∈ frontier B} :=
        (hA a ha _ _ (by
          rw [add_sub_cancel_left, abs_mul, hs0]
          have : |z| ≤ 5 := abs_le.2 hz
          nlinarith [abs_nonneg z])).1 hm
      rw [hslice] at hm'
      rcases hm' with ⟨y, hy, e⟩ | hm'
      · show ‖x‖ = 1
        rw [← ψ.injective e]
        exact mem_sphere_zero_iff_norm.1 hy
      · exfalso
        refine hsub ?_ hm'
        rw [cthickening_closedBall hη.le zero_le_one, add_comm]
        exact hx
    · rintro ⟨h1, h2⟩
      refine ⟨(hA a ha _ _ (by
          rw [add_sub_cancel_left, abs_mul, hs0]
          have : |z| ≤ 5 := abs_le.2 h2
          nlinarith [abs_nonneg z])).2 ?_, cylinder_subset_cutBox hη.le Subset.rfl ⟨h1, h2⟩⟩
      show ψ x ∈ {x : ℂ | ((x, a) : ℂ × ℝ) ∈ frontier B}
      rw [hslice]
      exact Or.inl ⟨x, mem_sphere_zero_iff_norm.2 h1, rfl⟩

end IsStraight

end HandleCalculus.Gamma4

end
