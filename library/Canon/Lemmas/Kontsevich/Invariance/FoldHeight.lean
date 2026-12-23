/-
The height of a family of knots near a birth of a pair of critical points: a collar on which
the derivative of the height keeps its sign, a zigzag on one side of the time of the birth, no
critical point on the other side.
-/
import Canon.Lemmas.Kontsevich.Invariance.Window
import Canon.Lemmas.Reidemeister.Smooth.MovingCurve
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# The height near a birth of a pair of critical points

Let `F` be a smooth family of knots with a simple birth or death of a pair of critical points
of the height at the time `e` and the parameter `s₀`.  Write `g (w, s)` for the derivative of
the height of `F w` at the parameter `s`, `β` for the third derivative of the height of `F e`
at `s₀` and `α` for the speed at which `g (·, s₀)` passes through zero at the time `e`.  Then
`g (e, ·)` vanishes to second order at `s₀`, so near `s₀` it looks like `β (s - s₀) ^ 2 / 2`,
and `g (w, ·)` is this parabola moved up or down according to the sign of `(w - e) α`.

## Main results

* `Kontsevich.Invariance.quadratic_le_of_hasDerivAt`: a function that vanishes to second order
  at a point and whose second derivative is at least `m` near it is at least `m (x - a) ^ 2 / 2`.
* `Kontsevich.Invariance.mul_sub_pos_and_neg_of_mul_deriv_pos`: the sign of the change of a
  function whose derivative has a fixed sign.
* `Kontsevich.Invariance.exists_forall_abs_sub_lt`: a continuous function of two variables is
  uniformly close, on a compact interval of the second variable, to its values at a fixed value
  of the first.
* `Kontsevich.Invariance.exists_zigzag_of_deriv_deriv_pos`: a function with positive second
  derivative that is negative between two points where it is positive has exactly two zeros
  between them and is negative exactly between the zeros.
* `Kontsevich.Invariance.exists_fold_of_contDiff`: the fold of a jointly smooth function of two
  real variables.
* `Kontsevich.Invariance.exists_fold_height`: the height near a birth: the collar, the zigzag on
  one side of the time of the birth, no critical point on the other side, and the critical
  points of the window tend to `s₀`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Invariance

/-- A function that vanishes together with its derivative at the point `a`, and whose second
derivative is at least `m` at the points within `b` of `a`, is at least `m / 2 * (x - a) ^ 2`
at these points. -/
theorem quadratic_le_of_hasDerivAt {f f' f'' : ℝ → ℝ} {a b m : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (h0 : f a = 0) (h1 : f' a = 0) (h2 : ∀ x, |x - a| ≤ b → m ≤ f'' x) {x : ℝ}
    (hx : |x - a| ≤ b) : m / 2 * (x - a) ^ 2 ≤ f x := by
  have hb : 0 ≤ b := (abs_nonneg _).trans hx
  have hxI := abs_le.1 hx
  -- the first derivative minus its linear comparison function is monotone
  have hd : ∀ y, HasDerivAt (fun y => f' y - m * (y - a)) (f'' y - m) y := fun y => by
    have h := (hf' y).fun_sub (((hasDerivAt_id' y).sub_const a).const_mul m)
    rwa [mul_one] at h
  have hmono : MonotoneOn (fun y => f' y - m * (y - a)) (Icc (a - b) (a + b)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(hd y).deriv]
    have hy' := interior_subset hy
    have habs : |y - a| ≤ b := abs_le.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
    linarith [h2 y habs]
  have haI : a ∈ Icc (a - b) (a + b) := ⟨by linarith, by linarith⟩
  -- the function minus its quadratic comparison function
  have hψ : ∀ y, HasDerivAt (fun y => f y - m / 2 * (y - a) ^ 2) (f' y - m * (y - a)) y :=
    fun y => by
      have h := (hf y).fun_sub ((((hasDerivAt_id' y).sub_const a).fun_pow 2).const_mul (m / 2))
      have he : f' y - m / 2 * (((2 : ℕ) : ℝ) * (y - a) ^ (2 - 1) * 1) = f' y - m * (y - a) := by
        norm_num
        ring
      rwa [he] at h
  rcases le_total a x with hax | hxa
  · have hm : MonotoneOn (fun y => f y - m / 2 * (y - a) ^ 2) (Icc a (a + b)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun y _ => (hψ y).continuousAt.continuousWithinAt)
        (fun y _ => (hψ y).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [(hψ y).deriv]
      have hy' := interior_subset hy
      have h := hmono haI ⟨by linarith [hy'.1], hy'.2⟩ hy'.1
      simpa [h1] using h
    have h := hm ⟨le_rfl, by linarith⟩ ⟨hax, by linarith [hxI.2]⟩ hax
    simp only [h0, sub_self] at h
    nlinarith [h]
  · have hm : AntitoneOn (fun y => f y - m / 2 * (y - a) ^ 2) (Icc (a - b) a) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun y _ => (hψ y).continuousAt.continuousWithinAt)
        (fun y _ => (hψ y).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [(hψ y).deriv]
      have hy' := interior_subset hy
      have h := hmono ⟨hy'.1, by linarith [hy'.2]⟩ haI hy'.2
      simpa [h1] using h
    have h := hm ⟨by linarith [hxI.1], hxa⟩ ⟨by linarith, le_rfl⟩ hxa
    simp only [h0, sub_self] at h
    nlinarith [h]

/-- Let the derivative `k'` of `k` satisfy `0 < α * k' u` at the points `u` within `b` of `e`.
Then, for `w` within `b` of `e`, the number `β * (k w - k e)` has the sign of
`(w - e) * (α * β)`. -/
theorem mul_sub_pos_and_neg_of_mul_deriv_pos {k k' : ℝ → ℝ} {e b α : ℝ} (β : ℝ)
    (hk : ∀ u, HasDerivAt k (k' u) u) (hpos : ∀ u, |u - e| ≤ b → 0 < α * k' u) {w : ℝ}
    (hw : |w - e| ≤ b) :
    (0 < (w - e) * (α * β) → 0 < β * (k w - k e)) ∧
      ((w - e) * (α * β) < 0 → β * (k w - k e) < 0) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans hw
  have hwI := abs_le.1 hw
  have hα : α ≠ 0 := by
    rintro rfl
    have h := hpos e (by simpa using hb)
    simp at h
  have hmono : StrictMonoOn (fun u => α * k u) (Icc (e - b) (e + b)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun y _ => ((hk y).const_mul α).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [((hk y).const_mul α).deriv]
    have hy' := interior_subset hy
    exact hpos y (abs_le.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩)
  have heI : e ∈ Icc (e - b) (e + b) := ⟨by linarith, by linarith⟩
  have hwI' : w ∈ Icc (e - b) (e + b) := ⟨by linarith [hwI.1], by linarith [hwI.2]⟩
  -- the change of `α * k` has the sign of `w - e`
  have hD : w ≠ e → 0 < (w - e) * (α * k w - α * k e) := fun hne => by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mul_pos_of_neg_of_neg (sub_neg.2 hlt) (sub_neg.2 (hmono hwI' heI hlt))
    · exact mul_pos (sub_pos.2 hgt) (sub_pos.2 (hmono heI hwI' hgt))
  have hid : (w - e) * (α * k w - α * k e) * ((w - e) * (α * β)) =
      (w - e) ^ 2 * α ^ 2 * (β * (k w - k e)) := by ring
  have hsq : w ≠ e → 0 < (w - e) ^ 2 * α ^ 2 := fun hne =>
    mul_pos (sq_pos_iff.2 (sub_ne_zero.2 hne)) (sq_pos_iff.2 hα)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hne : w ≠ e := fun h' => by simp [h'] at h
    have hp := mul_pos (hD hne) h
    rw [hid] at hp
    exact (mul_pos_iff_of_pos_left (hsq hne)).1 hp
  · have hne : w ≠ e := fun h' => by simp [h'] at h
    have hp := mul_neg_of_pos_of_neg (hD hne) h
    rw [hid] at hp
    by_contra hcon
    exact absurd hp (not_lt.2 (mul_nonneg (hsq hne).le (not_lt.1 hcon)))

/-- A continuous function of two real variables is uniformly close, on a compact interval of the
second variable, to its values at a fixed value `e` of the first variable, when the first
variable is near `e`. -/
theorem exists_forall_abs_sub_lt {G : ℝ × ℝ → ℝ} (hG : Continuous G) (e s₀ R : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ > 0, ∀ w, |w - e| ≤ ρ → ∀ s, |s - s₀| ≤ R → |G (w, s) - G (e, s)| < ε := by
  have hev : ∀ᶠ w in 𝓝 e, ∀ s ∈ Icc (s₀ - R) (s₀ + R), |G (w, s) - G (e, s)| < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have hc : Continuous fun z : ℝ × ℝ => |G (z.1, z.2) - G (e, z.2)| := by fun_prop
    have h0 : |G (e, s) - G (e, s)| < ε := by simpa using hε
    exact hc.continuousAt.eventually (gt_mem_nhds h0)
  obtain ⟨ρ, hρ, Hρ⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ρ / 2, by positivity, fun w hw s hs => ?_⟩
  have hs' := abs_le.1 hs
  exact Hρ (by rw [Real.dist_eq]; linarith) s ⟨by linarith [hs'.1], by linarith [hs'.2]⟩

/-- A function with positive second derivative on `[A, B]` that is positive at `A` and at `B`
and negative at a point `m` between them has a zero `x₁` in `(A, m)` and a zero `x₂` in
`(m, B)`; it is positive on `[A, x₁)` and on `(x₂, B]` and negative on `(x₁, x₂)`. -/
theorem exists_zigzag_of_deriv_deriv_pos {φ φ' φ'' : ℝ → ℝ} {A m B : ℝ}
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hφ' : ∀ x, HasDerivAt φ' (φ'' x) x)
    (h2 : ∀ x ∈ Icc A B, 0 < φ'' x) (hAm : A < m) (hmB : m < B)
    (hA : 0 < φ A) (hm : φ m < 0) (hB : 0 < φ B) :
    ∃ x₁ x₂, A < x₁ ∧ x₁ < x₂ ∧ x₂ < B ∧ φ x₁ = 0 ∧ φ x₂ = 0 ∧
      (∀ s, A ≤ s → s < x₁ → 0 < φ s) ∧ (∀ s, x₁ < s → s < x₂ → φ s < 0) ∧
      ∀ s, x₂ < s → s ≤ B → 0 < φ s := by
  have hcont : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have hderiv : deriv φ = φ' := funext fun x => (hφ x).deriv
  have hconv : StrictConvexOn ℝ (Icc A B) φ := by
    refine strictConvexOn_of_deriv2_pos (convex_Icc A B) hcont.continuousOn fun x hx => ?_
    have he : deriv^[2] φ x = φ'' x := by
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hderiv, (hφ' x).deriv]
    rw [he]
    exact h2 x (interior_subset hx)
  obtain ⟨x₁, hx₁, hx₁0⟩ := intermediate_value_Ioo' hAm.le hcont.continuousOn
    (⟨hm, hA⟩ : (0 : ℝ) ∈ Ioo (φ m) (φ A))
  obtain ⟨x₂, hx₂, hx₂0⟩ := intermediate_value_Ioo hmB.le hcont.continuousOn
    (⟨hm, hB⟩ : (0 : ℝ) ∈ Ioo (φ m) (φ B))
  have hx₁I : x₁ ∈ Icc A B := ⟨hx₁.1.le, (hx₁.2.trans hmB).le⟩
  have hx₂I : x₂ ∈ Icc A B := ⟨(hAm.trans hx₂.1).le, hx₂.2.le⟩
  have h12 : x₁ < x₂ := hx₁.2.trans hx₂.1
  refine ⟨x₁, x₂, hx₁.1, h12, hx₂.2, hx₁0, hx₂0, fun s hs1 hs2 => ?_, fun s hs1 hs2 => ?_,
    fun s hs1 hs2 => ?_⟩
  · by_contra hcon
    have hsI : s ∈ Icc A B := ⟨hs1, (hs2.trans (hx₁.2.trans hmB)).le⟩
    have hseg : x₁ ∈ openSegment ℝ s x₂ := by
      rw [openSegment_eq_Ioo (hs2.trans h12)]
      exact ⟨hs2, h12⟩
    have h := hconv.lt_on_openSegment hsI hx₂I (hs2.trans h12).ne hseg
    rw [hx₁0, hx₂0] at h
    exact absurd h (not_lt.2 (max_le (not_lt.1 hcon) le_rfl))
  · have hseg : s ∈ openSegment ℝ x₁ x₂ := by
      rw [openSegment_eq_Ioo h12]
      exact ⟨hs1, hs2⟩
    have h := hconv.lt_on_openSegment hx₁I hx₂I h12.ne hseg
    rwa [hx₁0, hx₂0, max_self] at h
  · by_contra hcon
    have hsI : s ∈ Icc A B := ⟨hx₂I.1.trans hs1.le, hs2⟩
    have hseg : x₂ ∈ openSegment ℝ x₁ s := by
      rw [openSegment_eq_Ioo (h12.trans hs1)]
      exact ⟨h12, hs1⟩
    have h := hconv.lt_on_openSegment hx₁I hsI (h12.trans hs1).ne hseg
    rw [hx₁0, hx₂0] at h
    exact absurd h (not_lt.2 (max_le le_rfl (not_lt.1 hcon)))

/-- The fold of a jointly smooth function `g` of two real variables.  Let `g (e, ·)` vanish to
second order at `s₀`, with second derivative `β ≠ 0` there, and let `g (·, s₀)` pass through
zero at the time `e` at the speed `α ≠ 0`.  Then on every small window of radius `r` around
`s₀` and for the times `w` near `e`: the function `β * g (w, ·)` is bounded below by a positive
constant on the outer half of the window; for `(w - e) * (α * β) < 0` it has the pattern of a
zigzag, with two zeros in the window, negative between them and positive outside; for
`0 < (w - e) * (α * β)` it is positive on the window; and the zeros of `g (w, ·)` in the window
tend to `s₀` as `w` tends to `e`. -/
theorem exists_fold_of_contDiff {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 p.2) {e s₀ : ℝ} (h0 : g e s₀ = 0)
    (h1 : deriv (g e) s₀ = 0) (hβ : deriv (deriv (g e)) s₀ ≠ 0)
    (hα : deriv (fun u => g u s₀) e ≠ 0) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r ≤ r₀ → ∃ ρ c : ℝ, 0 < ρ ∧ 0 < c ∧
      (∀ w, |w - e| ≤ ρ → ∀ s, r / 2 ≤ |s - s₀| → |s - s₀| ≤ r →
        c ≤ deriv (deriv (g e)) s₀ * g w s) ∧
      (∀ w, |w - e| ≤ ρ →
        (w - e) * (deriv (fun u => g u s₀) e * deriv (deriv (g e)) s₀) < 0 →
        ∃ x₁ x₂, s₀ - r < x₁ ∧ x₁ < x₂ ∧ x₂ < s₀ + r ∧ g w x₁ = 0 ∧ g w x₂ = 0 ∧
          (∀ s, s₀ - r ≤ s → s < x₁ → 0 < deriv (deriv (g e)) s₀ * g w s) ∧
          (∀ s, x₁ < s → s < x₂ → deriv (deriv (g e)) s₀ * g w s < 0) ∧
          ∀ s, x₂ < s → s ≤ s₀ + r → 0 < deriv (deriv (g e)) s₀ * g w s) ∧
      (∀ w, |w - e| ≤ ρ →
        0 < (w - e) * (deriv (fun u => g u s₀) e * deriv (deriv (g e)) s₀) →
        ∀ s, |s - s₀| ≤ r → 0 < deriv (deriv (g e)) s₀ * g w s) ∧
      ∀ δ > 0, ∃ ρ' > 0, ∀ w, |w - e| ≤ ρ' → ∀ s, |s - s₀| ≤ r → g w s = 0 →
        |s - s₀| < δ := by
  obtain ⟨β, hβdef⟩ : ∃ β, β = deriv (deriv (g e)) s₀ := ⟨_, rfl⟩
  obtain ⟨α, hαdef⟩ : ∃ α, α = deriv (fun u => g u s₀) e := ⟨_, rfl⟩
  rw [← hβdef] at hβ
  rw [← hαdef] at hα
  simp only [← hβdef, ← hαdef]
  have hβ2 : 0 < β ^ 2 := sq_pos_iff.2 hβ
  have hα2 : 0 < α ^ 2 := sq_pos_iff.2 hα
  -- the partial derivatives are jointly smooth
  have hg2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (g p.1) p.2 :=
    Reidemeister.Smooth.contDiff_deriv_moving hg
  have hg3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (deriv (g p.1)) p.2 :=
    Reidemeister.Smooth.contDiff_deriv_moving (γ := fun w => deriv (g w)) hg2
  have hgw : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (fun u => g u p.2) p.1 :=
    Reidemeister.Smooth.contDiff_timeDeriv hg
  have hds : ∀ w s, HasDerivAt (g w) (deriv (g w) s) s := fun w s =>
    ((Reidemeister.Smooth.contDiff_moving_right hg w).differentiable (by simp) s).hasDerivAt
  have hds2 : ∀ w s, HasDerivAt (deriv (g w)) (deriv (deriv (g w)) s) s := fun w s =>
    ((Reidemeister.Smooth.contDiff_moving_right (γ := fun w => deriv (g w)) hg2
      w).differentiable (by simp) s).hasDerivAt
  have hdw : ∀ s w, HasDerivAt (fun u => g u s) (deriv (fun u => g u s) w) w := fun s w =>
    (((hg.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) w).hasDerivAt
  -- the box on which the second derivative in `s` and the derivative in `w` keep their signs
  have hc3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, s₀), β ^ 2 / 2 < β * deriv (deriv (g p.1)) p.2 := by
    have hcont : Continuous fun p : ℝ × ℝ => β * deriv (deriv (g p.1)) p.2 :=
      continuous_const.mul hg3.continuous
    have hlt : β ^ 2 / 2 < β * deriv (deriv (g (e, s₀).1)) (e, s₀).2 := by
      rw [← hβdef]
      nlinarith
    exact hcont.continuousAt.eventually (lt_mem_nhds hlt)
  have hcw : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, s₀), α ^ 2 / 2 < α * deriv (fun u => g u p.2) p.1 := by
    have hcont : Continuous fun p : ℝ × ℝ => α * deriv (fun u => g u p.2) p.1 :=
      continuous_const.mul hgw.continuous
    have hlt : α ^ 2 / 2 < α * deriv (fun u => g u (e, s₀).2) (e, s₀).1 := by
      rw [← hαdef]
      nlinarith
    exact hcont.continuousAt.eventually (lt_mem_nhds hlt)
  obtain ⟨ε, hε, Hε⟩ := Metric.eventually_nhds_iff.1 (hc3.and hcw)
  have hbox : ∀ w s, |w - e| ≤ ε / 2 → |s - s₀| ≤ ε / 2 →
      β ^ 2 / 2 < β * deriv (deriv (g w)) s ∧ α ^ 2 / 2 < α * deriv (fun u => g u s) w := by
    intro w s hw hs
    have hd : dist (w, s) (e, s₀) < ε := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (by linarith) (by linarith)
    exact Hε hd
  have hb : 0 < ε / 2 := by positivity
  -- at the time `e` the function is bounded below by a parabola
  have hquad : ∀ s, |s - s₀| ≤ ε / 2 → β ^ 2 / 4 * (s - s₀) ^ 2 ≤ β * g e s := by
    intro s hs
    have h := quadratic_le_of_hasDerivAt (f := fun x => β * g e x)
      (f' := fun x => β * deriv (g e) x) (f'' := fun x => β * deriv (deriv (g e)) x)
      (a := s₀) (b := ε / 2) (m := β ^ 2 / 2) (fun x => (hds e x).const_mul β)
      (fun x => (hds2 e x).const_mul β) (by simp [h0]) (by simp [h1])
      (fun x hx => (hbox e x (by simpa using hb.le) hx).1.le) hs
    linarith
  -- the change in time has the sign of `(w - e) * (α * β)`
  have hsign : ∀ w s, |w - e| ≤ ε / 2 → |s - s₀| ≤ ε / 2 →
      (0 < (w - e) * (α * β) → 0 < β * (g w s - g e s)) ∧
        ((w - e) * (α * β) < 0 → β * (g w s - g e s) < 0) := fun w s hw hs =>
    mul_sub_pos_and_neg_of_mul_deriv_pos (k := fun u => g u s) β (hdw s)
      (fun u hu => lt_trans (by positivity) (hbox u s hu hs).2) hw
  refine ⟨ε / 2, hb, fun r hr hrb => ?_⟩
  have hcontβg : Continuous fun p : ℝ × ℝ => β * g p.1 p.2 := continuous_const.mul hg.continuous
  obtain ⟨ρ₁, hρ₁, Hρ₁⟩ := exists_forall_abs_sub_lt hcontβg e s₀ r
    (ε := β ^ 2 * r ^ 2 / 32) (by positivity)
  have hcpos : 0 < β ^ 2 * r ^ 2 / 32 := by positivity
  -- the collar
  have hcollar : ∀ w, |w - e| ≤ min (ε / 2) ρ₁ → ∀ s, r / 2 ≤ |s - s₀| → |s - s₀| ≤ r →
      β ^ 2 * r ^ 2 / 32 ≤ β * g w s := by
    intro w hw s hs1 hs2
    have hq := hquad s (hs2.trans hrb)
    have hsq : (r / 2) ^ 2 ≤ (s - s₀) ^ 2 := by
      rw [← sq_abs (s - s₀)]
      exact pow_le_pow_left₀ (by positivity) hs1 2
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ β ^ 2 / 4)
    have hcl := abs_lt.1 (Hρ₁ w (hw.trans (min_le_right _ _)) s hs2)
    nlinarith [hcl.1]
  refine ⟨min (ε / 2) ρ₁, β ^ 2 * r ^ 2 / 32, lt_min hb hρ₁, hcpos, hcollar,
    fun w hw hneg => ?_, fun w hw hpos s hs => ?_, fun δ hδ => ?_⟩
  · -- the zigzag
    have hwb : |w - e| ≤ ε / 2 := hw.trans (min_le_left _ _)
    have hm : β * g w s₀ < 0 := by
      have h := (hsign w s₀ hwb (by simpa using hb.le)).2 hneg
      rwa [h0, sub_zero] at h
    have hA : 0 < β * g w (s₀ - r) :=
      lt_of_lt_of_le hcpos (hcollar w hw (s₀ - r) (by simp [abs_of_pos hr]; linarith)
        (by simp [abs_of_pos hr]))
    have hB : 0 < β * g w (s₀ + r) :=
      lt_of_lt_of_le hcpos (hcollar w hw (s₀ + r) (by simp [abs_of_pos hr]; linarith)
        (by simp [abs_of_pos hr]))
    obtain ⟨x₁, x₂, hx1, hx12, hx2, hz1, hz2, hs1, hs2, hs3⟩ :=
      exists_zigzag_of_deriv_deriv_pos (φ := fun x => β * g w x)
        (φ' := fun x => β * deriv (g w) x) (φ'' := fun x => β * deriv (deriv (g w)) x)
        (A := s₀ - r) (m := s₀) (B := s₀ + r) (fun x => (hds w x).const_mul β)
        (fun x => (hds2 w x).const_mul β)
        (fun x hx => lt_trans (by positivity) (hbox w x hwb
          ((abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans hrb)).1)
        (by linarith) (by linarith) hA hm hB
    exact ⟨x₁, x₂, hx1, hx12, hx2, (mul_eq_zero.1 hz1).resolve_left hβ,
      (mul_eq_zero.1 hz2).resolve_left hβ, hs1, hs2, hs3⟩
  · -- no critical point
    have hwb : |w - e| ≤ ε / 2 := hw.trans (min_le_left _ _)
    have h := (hsign w s hwb (hs.trans hrb)).1 hpos
    have hq := hquad s (hs.trans hrb)
    have hnn : 0 ≤ β ^ 2 / 4 * (s - s₀) ^ 2 := by positivity
    linarith [mul_sub β (g w s) (g e s)]
  · -- the critical points tend to `s₀`
    obtain ⟨ρ', hρ', Hρ'⟩ := exists_forall_abs_sub_lt hcontβg e s₀ r
      (ε := β ^ 2 * δ ^ 2 / 8) (by positivity)
    refine ⟨ρ', hρ', fun w hw s hs hz => ?_⟩
    by_contra hcon
    have hδs : δ ≤ |s - s₀| := not_lt.1 hcon
    have hq := hquad s (hs.trans hrb)
    have hsq : δ ^ 2 ≤ (s - s₀) ^ 2 := by
      rw [← sq_abs (s - s₀)]
      exact pow_le_pow_left₀ hδ.le hδs 2
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ β ^ 2 / 4)
    have hcl := abs_lt.1 (Hρ' w hw s hs)
    rw [hz, mul_zero] at hcl
    have hpos : 0 < β ^ 2 * δ ^ 2 := by positivity
    nlinarith [hcl.1]

/-- **The height near a birth.**  Let the smooth family `F` of knots have a simple birth or
death of a pair of critical points of the height at the time `e` and the parameter `s₀`, and
let `β` be the third derivative of the height of `F e` at `s₀`.  For every small window of
radius `r` around `s₀` and all times `w` near `e`: the derivative of the height of `F w`, times
`β`, is bounded below by a positive constant on the outer half of the window; for
`(w - e) * birthSign F e s₀ < 0` the height of `F w` has the pattern of a zigzag on the window;
for `0 < (w - e) * birthSign F e s₀` it has no critical point in the window; and the critical
points of the height of `F w` in the window tend to `s₀` as `w` tends to `e`. -/
theorem exists_fold_height {F : ℝ → Knot3} (hF : IsSmoothFamily F) {e s₀ : ℝ}
    (h : IsBirthDeathAt F e s₀) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r ≤ r₀ → ∃ ρ c : ℝ, 0 < ρ ∧ 0 < c ∧
      (∀ w, |w - e| ≤ ρ → ∀ s, r / 2 ≤ |s - s₀| → |s - s₀| ≤ r →
        c ≤ iteratedDeriv 3 ((F e).height 0) s₀ * deriv ((F w).height 0) s) ∧
      (∀ w, |w - e| ≤ ρ → (w - e) * birthSign F e s₀ < 0 →
        ∃ x₁ x₂, HasZigzagPattern (F w) s₀ r (iteratedDeriv 3 ((F e).height 0) s₀) x₁ x₂) ∧
      (∀ w, |w - e| ≤ ρ → 0 < (w - e) * birthSign F e s₀ → ∀ s, |s - s₀| ≤ r →
        0 < iteratedDeriv 3 ((F e).height 0) s₀ * deriv ((F w).height 0) s) ∧
      ∀ δ > 0, ∃ ρ' > 0, ∀ w, |w - e| ≤ ρ' → ∀ s, |s - s₀| ≤ r →
        deriv ((F w).height 0) s = 0 → |s - s₀| < δ := by
  have hH : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).height 0 p.2 :=
    (EuclideanSpace.proj (2 : Fin 3) : _ →L[ℝ] ℝ).contDiff.comp hF
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv ((F p.1).height 0) p.2 :=
    Reidemeister.Smooth.contDiff_deriv_moving (γ := fun w => (F w).height 0) hH
  have h3 : iteratedDeriv 3 ((F e).height 0) s₀ = deriv (deriv (deriv ((F e).height 0))) s₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  have h2 : deriv (deriv ((F e).height 0)) s₀ = 0 := by
    rw [← h.flat, iteratedDeriv_succ, iteratedDeriv_one]
  have hcubic : deriv (deriv (deriv ((F e).height 0))) s₀ ≠ 0 := h3 ▸ h.cubic
  simp only [h3, birthSign, HasZigzagPattern]
  exact exists_fold_of_contDiff (g := fun w s => deriv ((F w).height 0) s) hg h.crit h2 hcubic
    h.speed

end Invariance

end Kontsevich

end
