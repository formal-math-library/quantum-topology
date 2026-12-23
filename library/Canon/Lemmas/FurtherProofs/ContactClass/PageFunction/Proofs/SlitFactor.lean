/-
The factor that makes a slit function from the book function.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.TurnedPage

/-!
# The slit factor of a function on the page

A function `μ` on the page of angle `π` of an open book is carried round by the turn of the pages
and changed near the page of angle `0` to a small multiple of the norm of the book function.  The
result, divided by that norm, is a smooth positive factor on the whole manifold.

## Main definitions

* `FurtherProofs.ContactClass.IsPageProfile`: the conditions on `μ`.
* `FurtherProofs.ContactClass.slitFactor`: the factor.

## Main results

* `FurtherProofs.ContactClass.IsPageProfile.contMDiff_slitFactor`: the factor is smooth.
* `FurtherProofs.ContactClass.IsPageProfile.slitFactor_mul_turn`: its product with the book
  function on the turned pages.
-/

noncomputable section

open Set Function Filter ContactClass
open scoped Manifold ContDiff Topology ComplexOrder

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {ι : X → M}
  {μ : X → ℝ} {ℓ : ℝ → ℝ}

/-- The function `μ` on the page of angle `π` is near the binding the norm of the book function and
everywhere at least its product with `ℓ`, a positive function of the square of the norm. -/
structure IsPageProfile (π : M → ℂ) (T : Knot.Tube L) (ι : X → M) (μ : X → ℝ) (ℓ : ℝ → ℝ) :
    Prop where
  /-- The function on the page is smooth. -/
  contMDiff : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ μ
  /-- The function of the norm is smooth. -/
  contDiff : ContDiff ℝ ∞ ℓ
  /-- It is positive. -/
  pos : ∀ u, 0 < ℓ u
  /-- Near the binding both are standard. -/
  exists_eq : ∃ ε > 0, (∀ u < ε, ℓ u = 1) ∧
    ∀ p, ι p ∈ openPage L π → ‖bookFunction π T (ι p)‖ ^ 2 < ε → μ p = ‖bookFunction π T (ι p)‖
  /-- The function on the page is not smaller. -/
  le : ∀ p, ι p ∈ openPage L π →
    ℓ (‖bookFunction π T (ι p)‖ ^ 2) * ‖bookFunction π T (ι p)‖ ≤ μ p

/-- The factor of a function on the page of angle `π`. -/
def slitFactor [Nonempty X] (π : M → ℂ) (T : Knot.Tube L) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (ι : X → M)
    (μ : X → ℝ) (ℓ : ℝ → ℝ) (x : M) : ℝ :=
  ℓ (‖bookFunction π T x‖ ^ 2) + fade (π x).re * ((μ (pageFoot π H ι x) -
    ℓ (‖bookFunction π T x‖ ^ 2) * ‖bookFunction π T x‖) / ‖bookFunction π T x‖)

/-- The turn keeps the norm of the book function. -/
theorem IsSmoothTurn.norm_bookFunction_turn (h : IsSmoothTurn π T H) (s : ℝ) (x : M) :
    ‖bookFunction π T (H s x)‖ = ‖bookFunction π T x‖ := by
  rw [h.bookFunction_turn, norm_mul, Circle.norm_coe, one_mul]

/-- Off the binding each point comes from the page of angle `π`. -/
theorem IsDoublePage.exists_turn [Nonempty X] (hι : IsDoublePage L π ι) (h : IsSmoothTurn π T H)
    {x : M} (hx : x ∉ ⋃ i, range (L i)) :
    ∃ p, ι p ∈ openPage L π ∧ ∃ s ∈ Ioc (-Real.pi) Real.pi, H s (ι p) = x := by
  obtain ⟨h1, h2⟩ := hι.apply_pageFoot h hx
  exact ⟨_, h1 ▸ h.turn_back hx, _, Complex.arg_mem_Ioc _, h2⟩

/-- On the page of angle `π` the book function is negative. -/
theorem IsSmoothTurn.bookFunction_page (h : IsSmoothTurn π T H) {x : M} (hx : x ∈ openPage L π) :
    bookFunction π T x = -(‖bookFunction π T x‖ : ℂ) ∧ 0 < ‖bookFunction π T x‖ := by
  obtain ⟨h1, h2⟩ := h.bookFunction_eq hx.2
  rw [hx.1, mul_neg_one] at h1
  exact ⟨h1, norm_pos_iff.2 h2⟩

section Turn

variable [Nonempty X] (hι : IsDoublePage L π ι) (h : IsSmoothTurn π T H)
include hι h

/-- The factor on the turned pages. -/
theorem slitFactor_turn {p : X} (hp : ι p ∈ openPage L π) {s : ℝ}
    (hs : s ∈ Ioc (-Real.pi) Real.pi ∨ Real.cos s ≤ -(1 / 2)) :
    slitFactor π T H ι μ ℓ (H s (ι p)) = ℓ (‖bookFunction π T (ι p)‖ ^ 2) +
      fade (-Real.cos s) * ((μ p - ℓ (‖bookFunction π T (ι p)‖ ^ 2) * ‖bookFunction π T (ι p)‖) /
        ‖bookFunction π T (ι p)‖) := by
  rw [slitFactor, h.norm_bookFunction_turn, h.angle_turn _ hp.2, hp.1, mul_neg_one, Complex.neg_re,
    Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rcases hs with hs | hs
  · rw [hι.pageFoot_turn h hp hs]
  · rw [fade_of_le (le_neg.2 hs), zero_mul, zero_mul]

/-- **The product of the factor and the book function on the turned pages.** -/
theorem slitFactor_mul_turn {p : X} (hp : ι p ∈ openPage L π) {s : ℝ}
    (hs : s ∈ Ioc (-Real.pi) Real.pi ∨ Real.cos s ≤ -(1 / 2)) :
    slitFactor π T H ι μ ℓ (H s (ι p)) * bookFunction π T (H s (ι p)) =
      -(((ℓ (‖bookFunction π T (ι p)‖ ^ 2) * ‖bookFunction π T (ι p)‖ + fade (-Real.cos s) *
        (μ p - ℓ (‖bookFunction π T (ι p)‖ ^ 2) * ‖bookFunction π T (ι p)‖) : ℝ) : ℂ) *
          Complex.exp (s * Complex.I)) := by
  obtain ⟨h1, h2⟩ := h.bookFunction_page hp
  rw [slitFactor_turn hι h hp hs, h.bookFunction_turn, Circle.coe_exp]
  generalize ‖bookFunction π T (ι p)‖ = r at *
  have h3 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2.ne'
  rw [h1]
  push_cast
  field_simp

end Turn

namespace IsPageProfile

variable [Nonempty X] (hP : IsPageProfile π T ι μ ℓ) (hι : IsDoublePage L π ι)
  (h : IsSmoothTurn π T H)
include hP hι h

/-- The factor is positive. -/
theorem slitFactor_pos (x : M) : 0 < slitFactor π T H ι μ ℓ x := by
  by_cases hx : x ∈ ⋃ i, range (L i)
  · rw [slitFactor, h.bookFunction_eq_zero_iff.2 hx]
    simpa using hP.pos 0
  · obtain ⟨p, hp, s, hs, rfl⟩ := hι.exists_turn h hx
    rw [slitFactor_turn hι h hp (.inl hs)]
    exact add_pos_of_pos_of_nonneg (hP.pos _) (mul_nonneg (fade_mem _).1
      (div_nonneg (sub_nonneg.2 (hP.le p hp)) (norm_nonneg _)))

/-- Near the binding the factor is `1`. -/
theorem eventually_slitFactor_eq [T2Space M] {x : M} (hx : x ∈ ⋃ i, range (L i)) :
    ∀ᶠ y in 𝓝 x, slitFactor π T H ι μ ℓ y = 1 := by
  obtain ⟨ε, hε, h1, h2⟩ := hP.exists_eq
  have hc : ContinuousAt (fun y => ‖bookFunction π T y‖ ^ 2) x :=
    (h.contMDiff_bookFunction.continuous.norm.pow 2).continuousAt
  filter_upwards [hc.eventually_lt_const (show ‖bookFunction π T x‖ ^ 2 < ε by
    simpa [h.bookFunction_eq_zero_iff.2 hx])] with y hy
  by_cases hyL : y ∈ ⋃ i, range (L i)
  · rw [slitFactor, h.bookFunction_eq_zero_iff.2 hyL]
    simpa using h1 0 hε
  · obtain ⟨p, hp, s, hs, rfl⟩ := hι.exists_turn h hyL
    rw [h.norm_bookFunction_turn] at hy
    rw [slitFactor_turn hι h hp (.inl hs), h1 _ hy, h2 p hp hy, one_mul, sub_self, zero_div,
      mul_zero, add_zero]

/-- **The factor is smooth.** -/
theorem contMDiff_slitFactor [T2Space M] :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (slitFactor π T H ι μ ℓ) := fun x => by
  by_cases hx : x ∈ ⋃ i, range (L i)
  · exact contMDiffAt_const.congr_of_eventuallyEq (hP.eventually_slitFactor_eq hι h hx)
  have hF := h.contMDiff_bookFunction x
  have hn : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => ‖bookFunction π T y‖) x :=
    (contDiffAt_norm ℝ (h.bookFunction_eq hx).2).contMDiffAt.comp x hF
  have hℓ : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => ℓ (‖bookFunction π T y‖ ^ 2)) x :=
    hP.contDiff.contMDiff.contMDiffAt.comp x (hn.pow 2)
  have hπ := (h.angle x hx).1
  have hre : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => (π y).re) x :=
    Complex.reCLM.contMDiff.contMDiffAt.comp x hπ
  by_cases hx1 : π x = 1
  · refine hℓ.congr_of_eventuallyEq ?_
    filter_upwards [hre.continuousAt.eventually_const_lt
      (show 1 / 2 < (π x).re by norm_num [hx1])] with y hy
    rw [slitFactor, fade_of_le hy.le, zero_mul, add_zero]
  · have hs : -π x ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff_not_le_zero.2 fun h0 => hx1 ?_
      exact (Complex.eq_coe_norm_of_nonneg (neg_nonpos.1 h0)).trans
        (by rw [(h.angle x hx).2.1, Complex.ofReal_one])
    refine hℓ.add ((contDiff_fade.contMDiff.contMDiffAt.comp x hre).mul ?_)
    exact (((hP.contMDiff _).comp x (hι.contMDiffAt_pageFoot h hx hs)).sub (hℓ.mul hn)).div₀ hn
      (norm_ne_zero_iff.2 (h.bookFunction_eq hx).2)

end IsPageProfile

end FurtherProofs.ContactClass
