/-
Open collars of surfaces in three-manifolds.
-/
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Maps to the circle with a given collar

An embedding of the product of a closed surface and the line is the collar of a fibre of a map to
the circle.

## Main results

* `FurtherProofs.InstantonKnot.exists_forall_isCollar`,
  `FurtherProofs.InstantonKnot.exists_isCollar_of_injective`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP

/-- A smooth function that is the identity next to zero and runs from `-π` to `π`. -/
private theorem exists_angle : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, |t| ≤ 1 → g t = t) ∧
    (∀ t, 2 ≤ t → g t = Real.pi ∧ g (-t) = -Real.pi) ∧
      ∀ t, |g t| ≤ Real.pi ∧ (1 ≤ |t| → 1 ≤ |g t|) := by
  let τ := Real.smoothTransition
  let g : ℝ → ℝ := fun t => t + (Real.pi - t) * τ (t - 1) - (Real.pi + t) * τ (-t - 1)
  have hg : ContDiff ℝ ∞ g := by
    have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
    exact (contDiff_id.add ((contDiff_const.sub contDiff_id).mul
      (hτ.comp (contDiff_id.sub contDiff_const)))).sub ((contDiff_const.add contDiff_id).mul
        (hτ.comp (contDiff_id.neg.sub contDiff_const)))
  have hodd (t) : g (-t) = -g t := by
    simp only [g, neg_neg]
    ring
  have hπ := Real.two_le_pi
  have h0 {t : ℝ} (ht : t ≤ 0) : τ t = 0 := Real.smoothTransition.zero_of_nonpos ht
  have key (t) (ht : 0 ≤ t) : g t = t + (Real.pi - t) * τ (t - 1) := by
    simp only [g, h0 (show -t - 1 ≤ 0 by linarith), mul_zero, sub_zero]
  have h1 (P : ℝ → ℝ → Prop) (hP : ∀ t s, P t s → P (-t) (-s)) (h : ∀ t, 0 ≤ t → P t (g t)) (t) :
      P t (g t) := by
    rcases le_total 0 t with ht | ht
    · exact h t ht
    · simpa [hodd] using hP _ _ (h (-t) (neg_nonneg.2 ht))
  refine ⟨g, hg, h1 (fun t s => |t| ≤ 1 → s = t) (by simp) fun t ht h => ?_, fun t ht => ?_,
    h1 (fun t s => |s| ≤ Real.pi ∧ (1 ≤ |t| → 1 ≤ |s|)) (by simp) fun t ht => ?_⟩
  · rw [abs_of_nonneg ht] at h
    rw [key t ht, h0 (sub_nonpos.2 h), mul_zero, add_zero]
  · rw [hodd, neg_inj, and_self, key t (by linarith),
      show τ (t - 1) = 1 from Real.smoothTransition.one_of_one_le (by linarith), mul_one,
      add_sub_cancel]
  · have h2 : 0 ≤ τ (t - 1) := Real.smoothTransition.nonneg _
    have h3 : τ (t - 1) ≤ 1 := Real.smoothTransition.le_one _
    rw [key t ht, abs_of_nonneg ht]
    rcases le_total t 2 with h | h
    · have h4 := mul_nonneg (show 0 ≤ Real.pi - t by linarith) h2
      rw [abs_of_nonneg (by linarith)]
      exact ⟨by nlinarith, fun h5 => by linarith⟩
    · rw [show τ (t - 1) = 1 from Real.smoothTransition.one_of_one_le (by linarith), mul_one,
        add_sub_cancel, abs_of_pos Real.pi_pos]
      exact ⟨le_rfl, fun _ => by linarith⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [CompactSpace S]
  {u : S × ℝ → N}

variable (N S) in
/-- **Open collars** belong to maps to the circle, which are regular on their fibres.  On the
collars the angle is the function `g` of the height. -/
theorem exists_forall_isCollar : ∃ g : ℝ → ℝ, Continuous g ∧
    (∀ t, 2 ≤ t → g t = Real.pi ∧ g (-t) = -Real.pi) ∧ ∀ {u : S × ℝ → N},
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u → Injective u → ∃ θ : N → ℂ,
        IsCircleMap θ ∧ IsCollar θ u 1 ∧ (∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (u (s, 0)) ≠ 0) ∧
          (∀ p, θ (u p) = exp (g p.2 * I)) ∧ ∀ y ∉ range u, θ y = -1 := by
  obtain ⟨g, hg, hg1, hg2, hg3⟩ := exists_angle
  refine ⟨g, hg.continuous, hg2, fun {u} hs hu => ?_⟩
  have hexp {t : ℝ} (ht : |t| = Real.pi) : exp (t * I) = -1 := by
    rcases (abs_eq Real.pi_pos.le).1 ht with rfl | rfl
    · exact exp_pi_mul_I
    · rw [ofReal_neg, neg_mul, exp_neg, exp_pi_mul_I, inv_neg_one]
  have hg2 (t : ℝ) (ht : 2 ≤ |t|) : |g t| = Real.pi := by
    rcases abs_cases t with h | h <;> rw [h.1] at ht
    · rw [(hg2 t ht).1, abs_of_pos Real.pi_pos]
    · rw [← neg_neg t, (hg2 _ ht).2, abs_neg, abs_of_pos Real.pi_pos]
  let F : S × ℝ → ℂ := fun p => exp (g p.2 * I) + 1
  have hF : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ F :=
    (((((ofRealCLM.contDiff.comp hg).mul contDiff_const).cexp).add contDiff_const).contMDiff).comp
      contMDiff_snd
  have hθ := Manifold.contMDiff_extend_zero hs hu hF (K := univ ×ˢ Icc (-2) 2)
    (isCompact_univ.prod isCompact_Icc) fun p hp => by
      have h1 : 2 ≤ |p.2| := le_of_not_ge fun h => hp ⟨mem_univ _, abs_le.1 h⟩
      simp only [F, hexp (hg2 _ h1), neg_add_cancel]
  let θ : N → ℂ := fun y => extend u F 0 y - 1
  have h1 (p) : θ (u p) = exp (g p.2 * I) := by
    simp only [θ, hu.extend_apply, F, add_sub_cancel_right]
  have h2 (y) (hy : y ∉ range u) : θ y = -1 := by
    simp only [θ, extend_apply' _ _ _ hy, Pi.zero_apply, zero_sub]
  have hθ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ := hθ.sub contMDiff_const
  refine ⟨θ, ⟨hθ', fun y => ?_⟩, ⟨one_pos, hs.contMDiff, hu.injOn,
    fun s t _ => hs _, fun s t ht => by rw [h1, hg1 t (abs_lt.2 ht).le], fun y hy => ?_⟩,
    fun s h3 => ?_, h1, h2⟩
  · by_cases hy : y ∈ range u
    · obtain ⟨p, rfl⟩ := hy
      rw [h1, norm_exp_ofReal_mul_I]
    · rw [h2 y hy, norm_neg, norm_one]
  · have hπ := Real.two_le_pi
    by_cases h : y ∈ range u
    · obtain ⟨⟨s, t⟩, rfl⟩ := h
      rw [h1] at hy ⊢
      dsimp only at hy ⊢
      have h3 : |arg (exp (g t * I))| = |g t| := by
        rcases (hg3 t).1.eq_or_lt with h4 | h4
        · rw [hexp h4, arg_neg_one, abs_of_pos Real.pi_pos, h4]
        · rw [arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos |>.2]
          obtain ⟨h5, h6⟩ := abs_lt.1 h4
          exact ⟨h5, by linarith⟩
      have h4 : |t| < 1 := not_le.1 fun h4 => (h3 ▸ hy).not_ge ((hg3 t).2 h4)
      refine ⟨s, ?_⟩
      rw [hg1 t h4.le, arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos |>.2]
      obtain ⟨h5, h6⟩ := abs_lt.1 h4
      exact ⟨by linarith, by linarith⟩
    · rw [h2 y h, arg_neg_one, abs_of_pos Real.pi_pos] at hy
      linarith
  · have h4 : HasDerivAt g 1 0 := by
      refine (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-1) 1 by simp)] with t ht
      exact hg1 t (abs_lt.2 ht).le
    have h5 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => u (s, t)) 0 :=
      (hs.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    have h6 := (hθ'.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ) h5.hasMFDerivAt
    rw [h3] at h6
    have h7 := DFunLike.congr_fun (hasMFDerivAt_unique (h6.congr_of_eventuallyEq
      (.of_forall fun t => (h1 (s, t)).symm))
        (h4.ofReal_comp.mul_const I).cexp.hasFDerivAt.hasMFDerivAt) (1 : ℝ)
    have h8 : (0 : ℂ) = (1 : ℝ) • (exp (g 0 * I) * ((1 : ℝ) * I)) := h7
    simp at h8

/-- **An open collar** belongs to a map to the circle, which is regular on its fibre. -/
theorem exists_isCollar_of_injective (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (hu : Injective u) : ∃ θ : N → ℂ, IsCircleMap θ ∧ IsCollar θ u 1 ∧
      ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (u (s, 0)) ≠ 0 := by
  obtain ⟨g, -, -, h⟩ := exists_forall_isCollar N S
  obtain ⟨θ, h1, h2, h3, -⟩ := h hs hu
  exact ⟨θ, h1, h2, h3⟩

end FurtherProofs.InstantonKnot

end
