/-
Smooth crossing times of rising lines.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth crossing times

The time at which the lines of a family cross a value, rising, depends smoothly on the line; and a
clamp of the numbers near the unit interval.

## Main results

* `FloerLinks.GrigsbyNi.contDiffOn_crossing`
* `FloerLinks.GrigsbyNi.exists_clamp`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped ContDiff

namespace FloerLinks

namespace GrigsbyNi

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The crossing of a value depends smoothly on the line where the lines rise through it. -/
theorem contDiffOn_crossing {g : V × ℝ → ℝ} {S : Set V} {J : Set ℝ} {m : ℝ} {a : V → ℝ}
    (hg : ContDiff ℝ ∞ g) (hJ : IsOpen J) (haJ : ∀ v ∈ S, a v ∈ J)
    (ha : ∀ v ∈ S, ∀ s ∈ J, g (v, s) = m ↔ s = a v)
    (hpos : ∀ v ∈ S, 0 < deriv (fun x => g (v, x)) (a v)) : ContDiffOn ℝ ∞ a S := fun v₀ hv₀ => by
  -- near a line the time is the inverse of the value
  set s₀ := a v₀
  set F : V × ℝ → V × ℝ := fun q => (q.1, g q)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk hg
  set A : V × ℝ →L[ℝ] V × ℝ :=
    (ContinuousLinearMap.fst ℝ V ℝ).prod (fderiv ℝ g (v₀, s₀))
  have hA : HasFDerivAt F A (v₀, s₀) :=
    hasFDerivAt_fst.prodMk (hg.differentiable (by simp) _).hasFDerivAt
  have hslope : fderiv ℝ g (v₀, s₀) (0, 1) ≠ 0 := by
    have h1 : HasDerivAt (fun x => g (v₀, x)) (fderiv ℝ g (v₀, s₀) (0, 1)) s₀ :=
      (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s₀
        ((hasDerivAt_const s₀ v₀).prodMk (hasDerivAt_id s₀))
    rw [← h1.deriv]
    exact (hpos v₀ hv₀).ne'
  have hinj : Injective A := (injective_iff_map_eq_zero A).2 fun x hx => by
    have h1 : x.1 = 0 := congrArg Prod.fst hx
    have h2 : fderiv ℝ g (v₀, s₀) x = 0 := congrArg Prod.snd hx
    have hx' : x = x.2 • ((0 : V), (1 : ℝ)) := Prod.ext (by simp [h1]) (by simp)
    rw [hx', map_smul, smul_eq_mul, mul_eq_zero] at h2
    rw [hx', h2.resolve_right hslope, zero_smul]
  set L := (LinearEquiv.ofInjectiveEndo (A : V × ℝ →ₗ[ℝ] V × ℝ) hinj).toContinuousLinearEquiv
  have hL : HasFDerivAt F (L : V × ℝ →L[ℝ] V × ℝ) (v₀, s₀) := hA
  set inv := hF.contDiffAt.localInverse hL (by simp)
  have hFs : F (v₀, s₀) = (v₀, m) := Prod.ext rfl ((ha v₀ hv₀ _ (haJ v₀ hv₀)).2 rfl)
  have hinv : ContDiffAt ℝ ∞ inv (v₀, m) := hFs ▸ hF.contDiffAt.to_localInverse hL (by simp)
  have hr := (hF.contDiffAt.hasStrictFDerivAt' hL (by simp)).eventually_right_inverse
  rw [hFs] at hr
  have hψ : ContDiffAt ℝ ∞ (fun v => (inv (v, m)).2) v₀ :=
    contDiffAt_snd.comp v₀ (hinv.comp v₀ (contDiffAt_id.prodMk contDiffAt_const))
  have hs : s₀ = (inv (v₀, m)).2 := by
    rw [← hFs]
    exact (congrArg Prod.snd (hF.contDiffAt.localInverse_apply_image hL (by simp))).symm
  refine hψ.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hv₀
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually hr :
      ∀ᶠ v in 𝓝 v₀, F (inv (v, m)) = (v, m)), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hψ.continuousAt.preimage_mem_nhds (hJ.mem_nhds (hs ▸ haJ v₀ hv₀)))]
    with v hv hvS hvJ
  refine ((ha v hvS _ hvJ).1 ?_).symm
  have h1 : (inv (v, m)).1 = v := congrArg Prod.fst hv
  have h2 : g (inv (v, m)) = m := congrArg Prod.snd hv
  rwa [show (v, (inv (v, m)).2) = inv (v, m) from Prod.ext h1.symm rfl]

/-- A smooth clamp of the numbers near the unit interval. -/
theorem exists_clamp : ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ t, κ t ∈ Ioo (-1 : ℝ) 2) ∧
    ∀ t ∈ Ioo (-(1 / 8) : ℝ) (9 / 8), κ t = t := by
  set b : ContDiffBump (1 / 2 : ℝ) := ⟨3 / 4, 1, by norm_num, by norm_num⟩
  refine ⟨fun t => b t * t, b.contDiff.mul contDiff_id, fun t => ?_, fun t ht => ?_⟩
  · rcases lt_or_ge (dist t (1 / 2)) 1 with h | h
    · rw [Real.dist_eq, abs_lt] at h
      exact ⟨by nlinarith [b.nonneg (x := t), b.le_one (x := t)],
        by nlinarith [b.nonneg (x := t), b.le_one (x := t)]⟩
    · simp only [b.zero_of_le_dist h, zero_mul]
      norm_num
  · show b t * t = t
    rw [b.one_of_mem_closedBall, one_mul]
    rw [mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [ht.1, ht.2]

end GrigsbyNi

end FloerLinks

end
