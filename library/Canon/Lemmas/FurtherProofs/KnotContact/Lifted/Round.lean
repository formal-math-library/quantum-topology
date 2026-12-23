/-
The structures between that of the round sphere and the standard one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Convex
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Flow

/-!
# The structure of the round sphere

The standard structure, carried by the Reeb flow from the planes through the origin, is the lift of
the structure that the round metric gives to the cotangent bundle of the sphere.  It is joined to
the standard structure, far away in `ℝ³`, through structures for which balls are convex.

## Main definition

* `KnotContact.roundStructure c`: the lift where `c` is one, and the standard structure where it is
  zero.

## Main results

* `KnotContact.isCylindrical_roundStructure`, `KnotContact.isConvexAt_roundStructure`.
* `KnotContact.roundStructure_eq_flowStructure`, `KnotContact.roundStructure_eq_standard`.
-/

open Set FloerAnalysis HolomorphicCurve
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

open StructureModels (standard standard_apply)

/-- The structure of the round sphere where `c` is one, and the standard one where it is zero. -/
def roundStructure (c : Space → ℝ) : Phase → Phase →L[ℝ] Phase :=
  planarStructure (fun x => -(c x.1 * level x / (1 + (1 - c x.1) * level x ^ 2))) fun x =>
    (1 + level x ^ 2) / (1 + (1 - c x.1) * level x ^ 2)

variable {c : Space → ℝ} {x : Phase}

private theorem pos (h : c x.1 ≤ 1) : 0 < 1 + (1 - c x.1) * level x ^ 2 := by
  have := mul_nonneg (sub_nonneg.2 h) (sq_nonneg (level x))
  linarith

/-- **These structures are cylindrical.** -/
theorem isCylindrical_roundStructure (hc : ContDiff ℝ ∞ c) (h : ∀ q, c q ≤ 1) :
    IsCylindrical (roundStructure c) := by
  have hc' : ContDiffOn ℝ ∞ (fun x : Phase => c x.1) {x | x.2 ≠ 0} :=
    (hc.comp contDiff_fst).contDiffOn
  have hm : ContDiffOn ℝ ∞ (fun x : Phase => 1 + (1 - c x.1) * level x ^ 2) {x | x.2 ≠ 0} :=
    contDiffOn_const.add ((contDiffOn_const.sub hc').mul (contDiffOn_level.pow 2))
  refine isCylindrical_planarStructure ?_ ?_ (fun x _ => div_pos (by positivity) (pos (h x.1)))
    (fun x r _ hr => ?_) fun x r _ hr => ?_
  · exact ((hc'.mul contDiffOn_level).div hm fun x _ => (pos (h x.1)).ne').neg
  · exact (contDiffOn_const.add (contDiffOn_level.pow 2)).div hm fun x _ => (pos (h x.1)).ne'
  · simp only [level_scale x hr]
  · simp only [level_scale x hr]

/-- The structure of the round sphere is carried by the Reeb flow. -/
theorem roundStructure_eq_flowStructure (hx : x.2 ≠ 0) (h : c x.1 = 1) :
    roundStructure c x = flowStructure x := by
  refine ContinuousLinearMap.ext fun X => ?_
  obtain ⟨σ, τ, v, w, hv, hw, rfl⟩ := exists_frameVector_eq hx X
  have h0 : 1 + level x ^ 2 ≠ 0 := by positivity
  rw [roundStructure, planarStructure_frameVector hx _ _ hv hw,
    flowStructure_frameVector hx _ _ hv hw]
  simp only [h, sub_self, zero_mul, add_zero, div_one, one_mul, even_two, Even.neg_pow, div_self h0]
  congr 1 <;> module

theorem planarStructure_eq_standard {a b : Phase → ℝ} (hx : x.2 ≠ 0) (ha : a x = 0)
    (hb : b x = 1) : planarStructure a b x = standard x := by
  refine ContinuousLinearMap.ext fun X => ?_
  obtain ⟨σ, τ, v, w, hv, hw, rfl⟩ := exists_frameVector_eq hx X
  rw [planarStructure_frameVector hx _ _ hv hw, standard_apply]
  simp [frameVector, ha, hb, norm_ne_zero_iff.2 hx, add_comm]

/-- Far away the structure is the standard one. -/
theorem roundStructure_eq_standard (hx : x.2 ≠ 0) (h : c x.1 = 0) :
    roundStructure c x = standard x := by
  refine planarStructure_eq_standard hx (by simp [h]) ?_
  rw [h, sub_zero, one_mul, div_self (by positivity)]

/-- **Balls are convex** for these structures. -/
theorem isConvexAt_roundStructure {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (h : ∀ r, k r ≤ 1)
    (hx : x.2 ≠ 0) :
    IsConvexAt (roundStructure fun q => k (‖q‖ ^ 2)) (fun y => ‖y.1‖ ^ 2) x := by
  set f : Phase → ℝ := fun y => ‖y.1‖ ^ 2 with hf
  set κ : Phase → ℝ := fun y => k (f y) with hκ
  set m : Phase → ℝ := fun y => 1 + (1 - κ y) * level y ^ 2 with hm
  set b : Phase → ℝ := fun y => (1 + level y ^ 2) / m y with hb
  set a : Phase → ℝ := fun y => -(κ y * level y / m y) with ha
  have hm0 (y : Phase) : 0 < m y := pos (c := fun q => k (‖q‖ ^ 2)) (h _)
  have sz := contDiffAt_of_snd_ne_zero contDiffOn_level hx
  have sκ : ContDiffAt ℝ ∞ κ x := hk.contDiffAt.comp x (contDiffAt_fst.norm_sq ℝ)
  have sm : ContDiffAt ℝ ∞ m x :=
    contDiffAt_const.add ((contDiffAt_const.sub sκ).mul (sz.pow 2))
  have df : DifferentiableAt ℝ f x := differentiableAt_fst.norm_sq ℝ
  have dz := sz.differentiableAt (by simp)
  have dκ := sκ.differentiableAt (by simp)
  have da : DifferentiableAt ℝ a x :=
    ((sκ.mul sz).div sm (hm0 x).ne').neg.differentiableAt (by simp)
  have sb : ContDiffAt ℝ ∞ b x := (contDiffAt_const.add (sz.pow 2)).div sm (hm0 x).ne'
  have e0 : a * level + b = fun _ => 1 := by
    funext y
    simp only [Pi.add_apply, Pi.mul_apply, ha, hb]
    field_simp [(hm0 y).ne']
    simp only [hm]
    ring
  have hb0 : 0 < b x := div_pos (by positivity) (hm0 x)
  have e1 : a x * level x + b x = 1 := congrFun e0 x
  change IsConvexAt (planarStructure a b) f x
  refine isConvexAt_planarStructure (β := 2 * level x * (1 - b x * (1 - κ x)) / m x) (γ := 0) hx da
    (sb.differentiableAt (by simp)) hb0 (by rw [e1]; exact one_pos) (by rw [e1]; simp)
    (fun ζ h0 => ?_) fun ζ _ => by simp [e0]
  have dm := sm.differentiableAt (by simp)
  have e2 : dirDeriv ζ κ x = 0 := by
    rw [hκ, dirDeriv_comp (hk.differentiable (by simp) (f x)) df]
    exact (congrArg _ h0).trans (map_zero _)
  have e3 : dirDeriv ζ m x = (1 - κ x) * (2 * level x * dirDeriv ζ level x) := by
    have h1 : m = fun y => 1 + (1 - κ y) * (level y * level y) := funext fun y => by
      simp only [hm, sq]
    rw [h1, dirDeriv_add (differentiableAt_const _) ((dκ.const_sub 1).fun_mul (dz.fun_mul dz)),
      dirDeriv_mul (dκ.const_sub 1) (dz.fun_mul dz), dirDeriv_mul dz dz]
    have h2 : dirDeriv ζ (fun y => 1 - κ y) x = 0 := by
      simpa [dirDeriv, fderiv_const_sub] using e2
    rw [h2, dirDeriv, fderiv_fun_const, Pi.zero_apply, zero_apply]
    ring
  have h1 : (fun y => b y * m y) = fun y => 1 + level y * level y := funext fun y => by
    simp only [hb, div_mul_cancel₀ _ (hm0 y).ne', sq]
  have h2 : dirDeriv ζ (fun y => b y * m y) x = _ := congrArg (fun g => dirDeriv ζ g x) h1
  rw [dirDeriv_mul (sb.differentiableAt (by simp)) dm,
    dirDeriv_add (differentiableAt_const _) (dz.fun_mul dz), dirDeriv_mul dz dz, e3] at h2
  simp only [dirDeriv, fderiv_fun_const, Pi.zero_apply, zero_apply] at h2 ⊢
  have := (hm0 x).ne'
  field_simp
  linear_combination h2

end KnotContact

end
