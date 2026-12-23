/-
A function cutting out a smooth handlebody is a positive multiple of the standard defect.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Follow.Tangent
import Canon.Lemmas.Manifold3.SmoothHandlebody

/-!
# Functions cutting out handlebodies

If a smooth handlebody is where a smooth function with zero a regular value is not positive, then
in some parametrisation near the standard handlebody this function is a positive smooth multiple of
the standard defect `z² - P (x, y)`.

## Main results

* `HandleCalculus.Trisect.exists_defect_form`: this parametrisation.
-/

noncomputable section

open Set Filter Topology Surface.StandardModel
open scoped Manifold ContDiff

namespace HandleCalculus.Trisect

theorem contDiff_defect_top (g : ℕ) : ContDiff ℝ ∞ (defect g) := by
  unfold defect profile
  fun_prop

/-- A function cutting out a handlebody is, in a parametrisation near the standard one, a positive
multiple of the standard defect. -/
theorem exists_defect_form {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {A : M → ℝ}
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A) (hreg : ∀ q, A q = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) A q ≠ 0)
    {g : ℕ} (h : Manifold3.IsSmoothHandlebody g {q | A q ≤ 0}) :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → M) (U : Set (EuclideanSpace ℝ (Fin 3)))
      (l : EuclideanSpace ℝ (Fin 3) → ℝ), IsOpen U ∧ Manifold3.smoothHandlebody g ⊆ U ∧
      InjOn f U ∧ IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f U ∧ ContDiffOn ℝ ∞ l U ∧
      (∀ y ∈ U, 0 < l y ∧ A (f y) = l y * defect g y) ∧
      f '' Manifold3.smoothHandlebody g = {q | A q ≤ 0} := by
  obtain ⟨f, hf, hinj, himg⟩ := h
  set K := Manifold3.smoothHandlebody g with hKdef
  have hK : IsCompact K := Manifold3.isCompact_smoothHandlebody g
  set U₀ : Set (EuclideanSpace ℝ (Fin 3)) := {y | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y} with hU₀
  have hU₀o : IsOpen U₀ := isOpen_iff_mem_nhds.2 fun y ⟨Φ, hy, he⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hy) fun z hz => ⟨Φ, hz, he⟩
  have hKU : K ⊆ U₀ := fun y hy => hf ⟨y, hy⟩
  have hinjnhds : ∃ t ∈ 𝓝ˢ K, InjOn f t := by
    refine hinj.exists_mem_nhdsSet hK (fun y hy =>
      (show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y from hKU hy).contMDiffAt.continuousAt)
      fun y hy => ?_
    obtain ⟨Φ, hyΦ, he⟩ := hKU hy
    exact ⟨Φ.source, Φ.open_source.mem_nhds hyΦ, fun a ha b hb hab =>
      Φ.toPartialEquiv.injOn ha hb (by rw [← he ha, ← he hb]; exact hab)⟩
  obtain ⟨t, ht, htinj⟩ := hinjnhds
  obtain ⟨U₁, hU₁, hKU₁, hU₁t⟩ := mem_nhdsSet_iff_exists.1 ht
  set U := U₁ ∩ U₀ with hUdef
  have hUo : IsOpen U := hU₁.inter hU₀o
  have hKU' : K ⊆ U := subset_inter hKU₁ hKU
  have hUinj : InjOn f U := htinj.mono (inter_subset_left.trans hU₁t)
  have hUd : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f U := fun y => y.2.2
  set a : EuclideanSpace ℝ (Fin 3) → ℝ := A ∘ f with hadef
  have ha : ContDiffOn ℝ ∞ a U := fun y hy =>
    ((hA _).comp y (show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y from hy.2).contMDiffAt
      ).contDiffAt.contDiffWithinAt
  -- the signs agree
  have hle : ∀ y ∈ U, (a y ≤ 0 ↔ defect g y ≤ 0) := fun y hy => by
    have hK' : y ∈ K ↔ defect g y ≤ 0 := by rw [hKdef, Manifold3.smoothHandlebody_eq]; rfl
    refine ⟨fun h0 => hK'.1 ?_, fun h0 => (himg.le (mem_image_of_mem f (hK'.2 h0)) :)⟩
    obtain ⟨z, hz, he⟩ := himg.ge (show f y ∈ {q | A q ≤ 0} from h0)
    exact hUinj (hKU' hz) hy he ▸ hz
  have hda : ∀ y ∈ U, a y = 0 → fderiv ℝ a y ≠ 0 := fun y hy h0 e => by
    have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y := hy.2
    have hc := mfderiv_comp y ((hA (f y)).mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, show A ∘ f = a from rfl, e] at hc
    refine hreg (f y) h0 (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := (hd.mfderivToContinuousLinearEquiv (by simp)).surjective v
    exact (DFunLike.congr_fun hc w).symm
  have hneg : ∀ y ∈ U, defect g y < 0 → a y < 0 := fun y hy h0 => by
    refine ((hle y hy).2 h0.le).lt_of_ne fun he => hda y hy he (IsLocalMax.fderiv_eq_zero ?_)
    filter_upwards [hUo.mem_nhds hy, ((contDiff_defect_top g).continuous.tendsto y).eventually
      (eventually_lt_nhds h0)] with z hz hz0
    rw [he]
    exact (hle z hz).2 hz0.le
  have hzero : ∀ y ∈ U, (a y = 0 ↔ defect g y = 0) := fun y hy => by
    refine ⟨fun h0 => ((hle y hy).1 h0.le).eq_of_not_lt fun h1 => (hneg y hy h1).ne h0,
      fun h0 => ((hle y hy).2 h0.le).eq_of_not_lt fun h1 => ?_⟩
    -- a point of the boundary is not interior
    refine fderiv_defect_ne_zero (g := g) (q := y) (by rw [carrier_eq_zeroSet]; exact h0) ?_
    refine IsLocalMax.fderiv_eq_zero ?_
    filter_upwards [(ha.continuousOn.continuousAt (hUo.mem_nhds hy)).eventually
      (eventually_lt_nhds h1), hUo.mem_nhds hy] with z hz hzU
    rw [h0]
    exact (hle z hzU).1 hz.le
  -- the quotient
  set l : EuclideanSpace ℝ (Fin 3) → ℝ := fun y =>
    if defect g y = 0 then ‖fderiv ℝ a y‖ / ‖fderiv ℝ (defect g) y‖ else a y / defect g y
  have hlpos : ∀ y ∈ U, 0 < l y := fun y hy => by
    simp only [l]
    split_ifs with h0
    · exact div_pos (norm_pos_iff.2 (hda y hy ((hzero y hy).2 h0)))
        (norm_pos_iff.2 (fderiv_defect_ne_zero (by rw [carrier_eq_zeroSet]; exact h0)))
    · rcases lt_or_gt_of_ne h0 with h1 | h1
      · exact div_pos_of_neg_of_neg (hneg y hy h1) h1
      · refine div_pos (lt_of_not_ge fun h2 => h1.not_ge ((hle y hy).1 h2)) h1
  have hl : ∀ y ∈ U, a y = l y * defect g y := fun y hy => by
    simp only [l]
    split_ifs with h0
    · rw [h0, mul_zero, (hzero y hy).2 h0]
    · rw [div_mul_cancel₀ _ h0]
  refine ⟨f, U, l, hUo, hKU', hUinj, hUd, fun y hy => ?_, fun y hy => ⟨hlpos y hy, hl y hy⟩, himg⟩
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h0 : defect g y = 0
  swap
  · refine ((ha.contDiffAt (hUo.mem_nhds hy)).div (contDiff_defect_top g).contDiffAt
      h0).congr_of_eventuallyEq ?_
    filter_upwards [((contDiff_defect_top g).continuous.tendsto y).eventually_ne h0] with z hz
    simp [l, hz]
  obtain ⟨V, k, hV, hyV, hVU, hk, hkeq⟩ := exists_contDiffOn_mul hUo hy
    (contDiff_defect_top g).contDiffOn ha h0
    (fderiv_defect_ne_zero (by rw [carrier_eq_zeroSet]; exact h0))
    (fun z hz hz0 => (hzero z hz).2 hz0)
  refine (hk.contDiffAt (hV.mem_nhds hyV)).congr_of_eventuallyEq ?_
  -- near a boundary point the quotient is the factor of Hadamard
  have hboundary : ∀ z ∈ V, defect g z = 0 → |k z| = l z := fun z hz hz0 => by
    have hd : HasFDerivAt a (k z • fderiv ℝ (defect g) z + defect g z • fderiv ℝ k z) z := by
      refine (((hk.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.mul
        ((contDiff_defect_top g).differentiable (by simp) z).hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [hV.mem_nhds hz] with w hw
      exact hkeq w hw
    simp only [l, if_pos hz0]
    rw [hd.fderiv, hz0, zero_smul, add_zero, norm_smul, Real.norm_eq_abs,
      mul_div_cancel_right₀ _
        (norm_ne_zero_iff.2 (fderiv_defect_ne_zero (by rw [carrier_eq_zeroSet]; exact hz0)))]
  have hoff : ∀ z ∈ V, defect g z ≠ 0 → k z = l z := fun z hz hz0 =>
    mul_right_cancel₀ hz0 ((hkeq z hz).symm.trans (hl z (hVU hz)))
  have hknn : ∀ z ∈ V, 0 ≤ k z := fun z hz => by
    by_contra! hlt
    -- the factor would be negative on an open set of boundary points
    have hev : ∀ᶠ w in 𝓝 z, w ∈ V ∧ k w < 0 := (hV.eventually_mem hz).and
      ((hk.continuousOn.continuousAt (hV.mem_nhds hz)).eventually (eventually_lt_nhds hlt))
    have hev0 : defect g =ᶠ[𝓝 z] fun _ => 0 := hev.mono fun w hw => by
      by_contra hw0
      exact hw.2.not_ge ((hoff w hw.1 hw0).symm ▸ (hlpos w (hVU hw.1)).le)
    exact fderiv_defect_ne_zero (q := z) (g := g)
        (by rw [carrier_eq_zeroSet]; exact hev0.self_of_nhds)
      (by rw [hev0.fderiv_eq, fderiv_const_apply])
  filter_upwards [hV.mem_nhds hyV] with z hz
  by_cases hz0 : defect g z = 0
  · rw [← hboundary z hz hz0, abs_of_nonneg (hknn z hz)]
  · exact (hoff z hz hz0).symm

end HandleCalculus.Trisect

end
