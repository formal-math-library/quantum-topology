import Canon.KnotResurgence.Stokes

/-!
# The distinguished entry of the upper Stokes matrix

Garoufalidis, Gu and Mariño conjecture that the entry `(σ₁, σ₁)` of the upper Stokes matrix of a
hyperbolic knot is the rotated 3D index, where `σ₁` is the geometric solution whose exponential
grows.  That solution has the largest volume, and then the entry collects the Stokes constants of
its series with itself: no chain of rays leaves `σ₁` and comes back.  So the entry is the ratio of
the two lateral Borel sums on the imaginary axis.

## Main results

* `FurtherProofs.RotatedIndex.upperStokesMatrix_self`: the entry `(σ₁, σ₁)` in terms of the
  Stokes constants.
* `FurtherProofs.RotatedIndex.hasSum_upperStokesMatrix_self`: the lateral sums of the series of
  `σ₁` on the imaginary axis differ by the entry as a factor.
-/

noncomputable section

open Complex Filter
open scoped Real Topology

namespace FurtherProofs.RotatedIndex

open Resurgence

variable {J : Type*} (F : ExponentialFamily J)

/-- A singular point in terms of the exponents: its real part is the difference of their imaginary
parts, up to the factor `2 π`. -/
theorem singularPoint_eq (σ σ' : J) (k : ℤ) :
    F.singularPoint σ σ' k =
      ⟨((F.action σ).im - (F.action σ').im) / (2 * π),
        ((F.action σ').re - (F.action σ).re) / (2 * π) + 2 * π * k⟩ := by
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [ExponentialFamily.singularPoint, ← eq_sub_iff_add_eq, div_eq_iff hπ]
  apply Complex.ext <;> simp

/-- A chain whose points all have positive real part ends at an index whose exponent has the smaller
imaginary part. -/
theorem im_action_getLast_le (c : List (J × ℤ)) (σ : J)
    (h : ∀ z ∈ List.zipWith (fun a p => F.singularPoint a p.1 p.2) (σ :: c.map Prod.fst) c,
      0 < z.re) :
    (F.action ((σ :: c.map Prod.fst).getLast (List.cons_ne_nil _ _))).im ≤ (F.action σ).im := by
  induction c generalizing σ with
  | nil => simp
  | cons p c ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    have h1 := h.1
    rw [singularPoint_eq] at h1
    have h2 := ih p.1 h.2
    rw [div_pos_iff_of_pos_right (by positivity)] at h1
    simp only [List.map_cons, List.getLast_cons_cons]
    linarith

/-- A point of the upper half-plane of smaller argument than one with non-negative real part has
positive real part. -/
theorem re_pos_of_arg_lt {z w : ℂ} (hz : z ∈ ExponentialFamily.upperHalf) (hre : 0 ≤ z.re)
    (hw : w ∈ ExponentialFamily.upperHalf) (h : 0 < (z * (starRingEnd ℂ) w).im) : 0 < w.re := by
  simp only [mul_im, conj_re, conj_im] at h
  rcases hz with hz | ⟨hz, hz'⟩ <;> rcases hw with hw | ⟨hw, hw'⟩
  · have := mul_nonneg hre hw.le
    exact pos_of_mul_pos_right (by linarith : 0 < z.im * w.re) hz.le
  · exact hw'
  · rw [hz] at h
    nlinarith
  · exact hw'

/-- Where no exponent has a larger imaginary part than that of `σ₁`, the chains in the upper
half-plane from `σ₁` to itself are the empty one and single steps along the imaginary axis. -/
theorem isChain_self_iff {σ₁ : J} (hmax : ∀ σ, (F.action σ).im ≤ (F.action σ₁).im) (d : ℤ)
    (c : List (J × ℤ)) :
    F.IsChain ExponentialFamily.upperHalf σ₁ σ₁ d c ↔
      d = 0 ∧ c = [] ∨ 0 < d ∧ c = [(σ₁, d)] := by
  have hself : ∀ k : ℤ, F.singularPoint σ₁ σ₁ k ∈ ExponentialFamily.upperHalf ↔ 0 < k := fun k => by
    rw [singularPoint_eq, ExponentialFamily.upperHalf]
    simp [Real.pi_pos]
  match c with
  | [] => simp [ExponentialFamily.IsChain, eq_comm]
  | [p] =>
    obtain ⟨σ, k⟩ := p
    simp only [ExponentialFamily.IsChain, List.map_cons, List.map_nil, List.getLast_cons_cons,
      List.getLast_singleton, List.sum_singleton, List.zipWith_cons_cons, List.zipWith_nil_right,
      List.mem_singleton, forall_eq, List.pairwise_singleton, and_true]
    constructor
    · rintro ⟨rfl, rfl, h⟩
      exact Or.inr ⟨(hself _).1 h, rfl⟩
    · rintro (⟨-, h⟩ | ⟨h, e⟩)
      · simp at h
      · simp only [List.cons.injEq, Prod.mk.injEq, and_true] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨rfl, rfl, (hself _).2 h⟩
  | p :: q :: c =>
    simp only [reduceCtorEq, and_false, List.cons.injEq, false_or, iff_false]
    rintro ⟨hlast, -, hmem, hpair⟩
    simp only [List.map_cons, List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp,
      List.pairwise_cons] at hmem hpair
    have hre : 0 ≤ (F.singularPoint σ₁ p.1 p.2).re := by
      rw [singularPoint_eq]
      exact div_nonneg (sub_nonneg.2 (hmax _)) (by positivity)
    have hq := re_pos_of_arg_lt hmem.1 hre hmem.2.1 hpair.1.1
    have hrest := im_action_getLast_le F c q.1 fun z hz =>
      re_pos_of_arg_lt hmem.1 hre (hmem.2.2 z hz) (hpair.1.2 z hz)
    simp only [List.map_cons, List.getLast_cons_cons] at hlast
    rw [hlast] at hrest
    rw [singularPoint_eq, div_pos_iff_of_pos_right (by positivity)] at hq
    linarith [hmax p.1]

/-- **The distinguished entry.**  If no exponent has a larger imaginary part than that of `σ₁`, the
entry `(σ₁, σ₁)` of the upper Stokes matrix is `1 + ∑ S_σ₁σ₁^(k) q̃^k`, the sum over `k > 0`. -/
theorem upperStokesMatrix_self {σ₁ : J} (hmax : ∀ σ, (F.action σ).im ≤ (F.action σ₁).im)
    (S : J → J → ℤ → ℂ) (d : ℤ) :
    F.upperStokesMatrix S σ₁ σ₁ d = if d = 0 then 1 else if 0 < d then S σ₁ σ₁ d else 0 := by
  rw [ExponentialFamily.upperStokesMatrix, ExponentialFamily.stokesMatrix]
  simp only [Set.mem_ofPred_eq, isChain_self_iff F hmax]
  split_ifs with h0 hd
  · subst h0
    simp [ExponentialFamily.chainProduct]
  · simp [h0, hd, ExponentialFamily.chainProduct]
  · simp [h0, hd]

theorem coe_circleExp_pi_div_two : (Circle.exp (π / 2) : ℂ) = I := by
  simp [Circle.coe_exp, Complex.exp_pi_div_two_mul_I]

/-- The points of the positive imaginary axis that are singular for `σ₁`, the index of the largest
imaginary part, are the `2 π i k` with `k > 0`. -/
theorem mem_onRay_self_iff {σ₁ : J} (hmax : ∀ σ ≠ σ₁, (F.action σ).im < (F.action σ₁).im)
    (p : J × ℤ) : p ∈ F.onRay σ₁ (π / 2) ↔ p.1 = σ₁ ∧ 0 < p.2 := by
  obtain ⟨σ, k⟩ := p
  simp only [ExponentialFamily.onRay, Set.mem_ofPred_eq, coe_circleExp_pi_div_two,
    singularPoint_eq, Complex.ext_iff]
  constructor
  · rintro ⟨t, ht, hre, him⟩
    have hσ : σ = σ₁ := by
      by_contra hne
      have h := div_pos (sub_pos.2 (hmax σ hne)) (by positivity : 0 < 2 * π)
      simp [hre] at h
    subst hσ
    have hk : 2 * π * (k : ℝ) = t := by simpa using him
    rw [← hk] at ht
    exact ⟨rfl, by exact_mod_cast pos_of_mul_pos_right ht (by positivity)⟩
  · rintro ⟨rfl, hk⟩
    exact ⟨2 * π * k, by positivity, by simp, by simp⟩

/-- **The ratio of the lateral sums.**  Let `S` be the Stokes constants and let the exponent of `σ₁`
have the largest imaginary part.  Near `0` on the positive imaginary axis, the upper lateral sum of
the series of `σ₁` is the lower one times `∑ S⁺_σ₁σ₁(d) q̃^d`. -/
theorem hasSum_upperStokesMatrix_self {σ₁ : J}
    (hmax : ∀ σ ≠ σ₁, (F.action σ).im < (F.action σ₁).im) {S : J → J → ℤ → ℂ}
    (hS : F.IsStokesData S) :
    ∃ r > (0 : ℝ), ∀ t ∈ Set.Ioo 0 r, ∃ upper lower : ℂ,
      (F.series σ₁).HasLateralLimit (t * I) (𝓝[>] 0) upper ∧
      (F.series σ₁).HasLateralLimit (t * I) (𝓝[<] 0) lower ∧
      HasSum (fun d : ℤ => F.upperStokesMatrix S σ₁ σ₁ d * exp (-2 * π * I / (t * I)) ^ d * lower)
        upper := by
  have hle : ∀ σ, (F.action σ).im ≤ (F.action σ₁).im := fun σ => by
    rcases eq_or_ne σ σ₁ with rfl | h
    exacts [le_rfl, (hmax σ h).le]
  obtain ⟨r, hr, h⟩ := hS.2.2 (π / 2)
  refine ⟨r, hr, fun t ht => ?_⟩
  obtain ⟨upper, lower, hlim, hsum⟩ := h t ht
  rw [coe_circleExp_pi_div_two] at hlim hsum
  refine ⟨upper σ₁, lower σ₁, (hlim σ₁).1, (hlim σ₁).2, ?_⟩
  let e : {d : ℤ | 0 < d} ≃ F.onRay σ₁ (π / 2) :=
    { toFun := fun d => ⟨(σ₁, d), (mem_onRay_self_iff F hmax _).2 ⟨rfl, d.2⟩⟩
      invFun := fun p => ⟨p.1.2, ((mem_onRay_self_iff F hmax _).1 p.2).2⟩
      left_inv := fun d => rfl
      right_inv := fun p =>
        Subtype.ext (Prod.ext ((mem_onRay_self_iff F hmax _).1 p.2).1.symm rfl) }
  rw [← sub_add_cancel (upper σ₁) (lower σ₁)]
  refine HasSum.add_compl (s := {d : ℤ | 0 < d}) ?_ ?_
  · convert e.hasSum_iff.2 (hsum σ₁) using 1
    ext d
    have hd : 0 < (d : ℤ) := d.2
    have hpoint : F.singularPoint σ₁ σ₁ d = 2 * π * I * (d : ℤ) := by
      simp [ExponentialFamily.singularPoint]
    simp only [Function.comp, upperStokesMatrix_self F hle, hd.ne', hd, if_true, if_false, e,
      Equiv.coe_fn_mk, hpoint, ← Complex.exp_int_mul]
    ring_nf
  · convert hasSum_single (⟨0, by simp⟩ : ({d : ℤ | 0 < d}ᶜ : Set ℤ)) ?_ using 1
    · simp [upperStokesMatrix_self F hle]
    · intro d hd
      have h0 : (d : ℤ) ≠ 0 := fun h => hd (Subtype.ext h)
      have hneg : ¬ 0 < (d : ℤ) := d.2
      simp [upperStokesMatrix_self F hle, h0, hneg]

end FurtherProofs.RotatedIndex
