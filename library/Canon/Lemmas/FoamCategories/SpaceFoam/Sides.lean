/-
Making the gaps of a foam constant at the sides.
-/
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The gaps of a foam at the sides

An isotopy of foams moves nothing at the sides of the square.  The seams keep away from the sides
anyhow, and a positive factor makes the gaps there equal to `1` or `-1`.

## Main definition

* `FoamCat.SpaceFoam.sideFactor`: the factor.
-/

open Set Filter Topology
open scoped ContDiff

namespace FoamCat.SpaceFoam

/-- Functions of `a` without zeros for `1 ≤ |a|` which depend continuously on parameters in a
compact set have no zeros for `ρ ≤ |a|`, when `ρ < 1` is large enough. -/
theorem eventually_abs_lt {Q : Type*} [TopologicalSpace Q] {K : Set Q} (hK : IsCompact K)
    {f : Q × ℝ → ℝ} (hf : Continuous f) (h : ∀ q ∈ K, ∀ a, 1 ≤ |a| → f (q, a) ≠ 0) :
    ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∀ q ∈ K, ∀ a, f (q, a) = 0 → |a| < ρ := by
  have hZ : IsCompact (K ×ˢ Icc (-1 : ℝ) 1 ∩ f ⁻¹' {0}) :=
    (hK.prod isCompact_Icc).inter_right (isClosed_singleton.preimage hf)
  obtain ⟨m, hm, hmZ⟩ : ∃ m < (1 : ℝ), ∀ p ∈ K ×ˢ Icc (-1 : ℝ) 1 ∩ f ⁻¹' {0}, |p.2| ≤ m := by
    rcases (K ×ˢ Icc (-1 : ℝ) 1 ∩ f ⁻¹' {0}).eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, by simp [he]⟩
    · obtain ⟨p, hp, hmax⟩ := hZ.exists_isMaxOn hne continuous_snd.abs.continuousOn
      exact ⟨|p.2|, not_le.1 fun h' => h p.1 hp.1.1 p.2 h' hp.2, fun q hq => hmax hq⟩
  filter_upwards [Ioo_mem_nhdsLT hm] with ρ hρ q hq a ha
  have h1 : |a| < 1 := not_le.1 fun h' => h q hq a h' ha
  exact (hmZ (q, a) ⟨⟨hq, (abs_le.1 h1.le)⟩, ha⟩).trans_lt hρ.1

/-- A smooth step from `0` for `|a| ≤ ρ` to `1` for `1 ≤ |a|`. -/
noncomputable def sideStep (ρ a : ℝ) : ℝ :=
  Real.smoothTransition ((a ^ 2 - ρ ^ 2) / (1 - ρ ^ 2))

/-- The positive factor which makes a gap `g` at the place `a` equal to `1` or `-1` for `1 ≤ |a|`
and keeps it for `|a| ≤ ρ`. -/
noncomputable def sideFactor (ρ a g : ℝ) : ℝ :=
  1 - sideStep ρ a + sideStep ρ a * |g|⁻¹

variable {ρ a g : ℝ}

theorem sideStep_eq_zero (hρ : ρ ∈ Ico (0 : ℝ) 1) (ha : |a| ≤ ρ) : sideStep ρ a = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_)
  · exact sub_nonpos.2 (sq_le_sq' (by linarith [neg_abs_le a]) ((le_abs_self a).trans ha))
  · nlinarith [hρ.1, hρ.2]

theorem sideStep_eq_one (hρ : ρ ∈ Ico (0 : ℝ) 1) (ha : 1 ≤ |a|) : sideStep ρ a = 1 := by
  refine Real.smoothTransition.one_of_one_le ((one_le_div (by nlinarith [hρ.1, hρ.2])).2 ?_)
  have : 1 ≤ a ^ 2 := by
    rw [← sq_abs]
    exact one_le_pow₀ ha
  linarith

theorem sideFactor_pos (hρ : ρ ∈ Ico (0 : ℝ) 1) (h : g = 0 → |a| < ρ) : 0 < sideFactor ρ a g := by
  have h₀ : 0 ≤ sideStep ρ a := Real.smoothTransition.nonneg _
  have h₁ : sideStep ρ a ≤ 1 := Real.smoothTransition.le_one _
  by_cases hg : g = 0
  · rw [sideFactor, sideStep_eq_zero hρ (h hg).le]
    norm_num
  · have := inv_pos.2 (abs_pos.2 hg)
    rcases h₁.lt_or_eq with h₁ | h₁
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h₁) (by positivity)
    · rw [sideFactor, h₁]
      simpa using hg

/-- At the sides the factor makes the gap `1` or `-1`. -/
theorem sideFactor_mul (hρ : ρ ∈ Ico (0 : ℝ) 1) (ha : 1 ≤ |a|) :
    sideFactor ρ a g * g = SignType.sign g := by
  rw [sideFactor, sideStep_eq_one hρ ha, sub_self, zero_add, one_mul]
  rcases lt_trichotomy g 0 with h | rfl | h
  · rw [abs_of_neg h, sign_neg h, inv_neg, neg_mul, inv_mul_cancel₀ h.ne]
    rfl
  · simp
  · rw [abs_of_pos h, sign_pos h, inv_mul_cancel₀ h.ne']
    rfl

/-- The factor is smooth when the gap has no zeros outside `|a| < ρ`. -/
theorem contDiff_sideFactor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f b : E → ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b)
    (h : ∀ x, f x = 0 → |b x| < ρ) : ContDiff ℝ ∞ fun x => sideFactor ρ (b x) (f x) := by
  have hs : ContDiff ℝ ∞ fun x => sideStep ρ (b x) :=
    Real.smoothTransition.contDiff.comp (((hb.pow 2).sub contDiff_const).div_const _)
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : f x = 0
  · refine contDiffAt_const (c := (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hb.continuous.abs.continuousAt.eventually_lt_const (h x hx)] with y hy
    rw [sideFactor, sideStep_eq_zero hρ hy.le]
    norm_num
  · have ha : ContDiffAt ℝ ∞ (fun x => |f x|⁻¹) x :=
      ((contDiffAt_abs hx).comp x hf.contDiffAt).inv (abs_ne_zero.2 hx)
    exact (contDiffAt_const.sub hs.contDiffAt).add (hs.contDiffAt.mul ha)

end FoamCat.SpaceFoam
