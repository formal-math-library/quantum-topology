/-
The band sum read off a chart runs along the two knots in the direction of their
parametrizations.
-/
import Canon.Lemmas.Kirby.BandSumChart
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Direction of the band sum along the two knots

For the knot `K = Kirby.bandSumKnot b K₁ K₂ c _ _ _ _` this file computes the velocity of `K` at
the parameters where `K` runs along `K₁` or along `K₂`, including the four corners where it enters
or leaves the band:

* `Kirby.mfderiv_bandSumKnot_left`: where `1 ≤ √2 cos α`, the velocity of `K` at `α` is
  `π cos α / √2` times the velocity of `K₁` at `π * stadiumY α`;
* `Kirby.mfderiv_bandSumKnot_right`: where `√2 cos α ≤ -1`, the velocity of `K` at `α` is
  `-π cos α / √2` times the velocity of `K₂` at `c - π * stadiumY α`.

Both factors are positive.  Consequently, at every common point of `K` and `K₁`, and of `K` and
`K₂`, the velocities are positively proportional
(`Kirby.bandSumKnot_codirected_left`, `Kirby.bandSumKnot_codirected_right`).
-/

open scoped Manifold ContDiff
open Real

namespace Kirby

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Chain rule for a curve after a change of parameter, evaluated on the unit tangent vector. -/
theorem mfderiv_comp_reparam_apply {f : ℝ → M} {g : ℝ → ℝ} {g' t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) I f (g t)) (hg : HasDerivAt g g' t) :
    mfderiv 𝓘(ℝ, ℝ) I (f ∘ g) t (1 : ℝ) = g' • mfderiv 𝓘(ℝ, ℝ) I f (g t) (1 : ℝ) := by
  have h1 : mfderiv 𝓘(ℝ, ℝ) I (f ∘ g) t =
      (mfderiv 𝓘(ℝ, ℝ) I f (g t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t) :=
    mfderiv_comp t hf hg.differentiableAt.mdifferentiableAt
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t = g' • ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
    ext
    simp
  rw [h1, h2]
  change (mfderiv 𝓘(ℝ, ℝ) I f (g t)) (g' • (1 : ℝ)) = _
  exact map_smul _ _ _

/-- Chain rule for a curve in the plane followed by a map of the plane, evaluated on the unit
tangent vector. -/
theorem mfderiv_comp_path_apply {b : ℝ × ℝ → M} {q : ℝ → ℝ × ℝ} {q' : ℝ × ℝ} {t : ℝ}
    (hb : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I b (q t)) (hq : HasDerivAt q q' t) :
    mfderiv 𝓘(ℝ, ℝ) I (b ∘ q) t (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ × ℝ) I b (q t) q' := by
  have h1 : mfderiv 𝓘(ℝ, ℝ) I (b ∘ q) t =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (q t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) q t) :=
    mfderiv_comp t hb hq.differentiableAt.mdifferentiableAt
  have h3 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) q t) (1 : ℝ) = q' := by
    have e : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) q t = fderiv ℝ q t := mfderiv_eq_fderiv
    exact ((congrArg (fun φ : ℝ →L[ℝ] ℝ × ℝ => φ (1 : ℝ)) e).trans
      fderiv_apply_one_eq_deriv).trans hq.deriv
  rw [h1]
  exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (q t)) h3

/-- The velocity of a periodic curve is the same at two parameters that differ by a multiple of
the period. -/
theorem mfderiv_periodic {f : ℝ → M} {T : ℝ} (hf : Function.Periodic f T)
    (hd : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I f t) (k : ℤ) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I f (t + k * T) (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ) I f t (1 : ℝ) := by
  have h1 : f ∘ (fun s => s + k * T) = f := by
    funext s
    have := (hf.int_mul k) s
    simpa using this
  have h2 : HasDerivAt (fun s : ℝ => s + k * T) 1 t := by
    simpa using (hasDerivAt_id t).add_const ((k : ℝ) * T)
  have h3 := mfderiv_comp_reparam_apply (I := I) (f := f) (hd _) h2
  rw [h1, one_smul] at h3
  exact h3.symm

/-- The derivative of a map of the plane on a multiple of a vector, at a base point given up to
an equality. -/
theorem mfderiv_apply_smul_of_eq {b : ℝ × ℝ → M} {p p' : ℝ × ℝ} (h : p = p') (r : ℝ)
    (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I b p (r • v) = r • mfderiv 𝓘(ℝ, ℝ × ℝ) I b p' v := by
  subst h
  exact map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ) I b p) r v

section Chart

variable {b : ℝ × ℝ → M} {K₁ K₂ : Knot.Link I M 1} {c : ℝ}

/-- Where the stadium curve lies on the line `x = 0`, its first coordinate has derivative zero. -/
theorem deriv_stadiumX_eq_zero_left {α : ℝ} (h : 1 ≤ √2 * cos α) : deriv stadiumX α = 0 := by
  have hx : stadiumX α = 0 := stadiumX_eq_zero_iff.2 h
  have hmin : IsLocalMin stadiumX α :=
    Filter.Eventually.of_forall fun β => by rw [hx]; exact stadiumX_nonneg β
  exact hmin.deriv_eq_zero

/-- Where the stadium curve lies on the line `x = 1`, its first coordinate has derivative zero. -/
theorem deriv_stadiumX_eq_zero_right {α : ℝ} (h : √2 * cos α ≤ -1) : deriv stadiumX α = 0 := by
  have hx : stadiumX α = 1 := stadiumX_eq_one_iff.2 h
  have hmax : IsLocalMax stadiumX α :=
    Filter.Eventually.of_forall fun β => by rw [hx]; exact stadiumX_le_one β
  exact hmax.deriv_eq_zero

/-- The velocity of the stadium curve moved down by a constant, on the two lines. -/
theorem deriv_stadium_sub_of_deriv_stadiumX {s α : ℝ} (h : deriv stadiumX α = 0) :
    deriv (fun β : ℝ => (stadiumX β, stadiumY β - s)) α = (cos α / √2) • ((0 : ℝ), (1 : ℝ)) := by
  have hX : HasDerivAt stadiumX (deriv stadiumX α) α :=
    (contDiff_stadiumX.differentiable (by simp) α).hasDerivAt
  have hY : HasDerivAt (fun β => stadiumY β - s) (cos α / √2) α :=
    (hasDerivAt_stadiumY α).sub_const s
  have hXY : HasDerivAt (fun β : ℝ => (stadiumX β, stadiumY β - s))
      (deriv stadiumX α, cos α / √2) α := HasDerivAt.prodMk hX hY
  rw [hXY.deriv, h]
  simp

/-- The velocity of the vertical line `y ↦ b (0, y)` of the chart, in terms of the first knot. -/
theorem mfderiv_chart_left (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y)) (y : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I b (0, y) ((0 : ℝ), (1 : ℝ)) =
      π • mfderiv 𝓘(ℝ, ℝ) I (K₁ 0) (π * y) (1 : ℝ) := by
  have h1 : (b ∘ fun y : ℝ => ((0 : ℝ), y)) = K₁ 0 ∘ fun y : ℝ => π * y := by
    funext y
    exact h₀ y
  have hq : HasDerivAt (fun y : ℝ => ((0 : ℝ), y)) ((0 : ℝ), (1 : ℝ)) y :=
    HasDerivAt.prodMk (hasDerivAt_const y (0 : ℝ)) (hasDerivAt_id y)
  have h2 := mfderiv_comp_path_apply (I := I) (b := b) (hb.mdifferentiableAt (by simp)) hq
  rw [h1] at h2
  have hg : HasDerivAt (fun y : ℝ => π * y) π y := by
    simpa using (hasDerivAt_id y).const_mul π
  rw [← h2]
  exact mfderiv_comp_reparam_apply ((K₁.contMDiff 0).mdifferentiableAt (by simp)) hg

/-- The velocity of the vertical line `y ↦ b (1, y)` of the chart, in terms of the second knot. -/
theorem mfderiv_chart_right (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) (y : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I b (1, y) ((0 : ℝ), (1 : ℝ)) =
      (-π) • mfderiv 𝓘(ℝ, ℝ) I (K₂ 0) (c - π * y) (1 : ℝ) := by
  have h1 : (b ∘ fun y : ℝ => ((1 : ℝ), y)) = K₂ 0 ∘ fun y : ℝ => c - π * y := by
    funext y
    exact h₁ y
  have hq : HasDerivAt (fun y : ℝ => ((1 : ℝ), y)) ((0 : ℝ), (1 : ℝ)) y :=
    HasDerivAt.prodMk (hasDerivAt_const y (1 : ℝ)) (hasDerivAt_id y)
  have h2 := mfderiv_comp_path_apply (I := I) (b := b) (hb.mdifferentiableAt (by simp)) hq
  rw [h1] at h2
  have hg : HasDerivAt (fun y : ℝ => c - π * y) (-π) y := by
    simpa using ((hasDerivAt_id y).const_mul π).const_sub c
  rw [← h2]
  exact mfderiv_comp_reparam_apply ((K₂.contMDiff 0).mdifferentiableAt (by simp)) hg

/-- The velocity of a knot does not change when the parameter is lowered by `π s` for `s = 0`
or `s = 2`. -/
theorem mfderiv_knot_sub_shift (K : Knot.Link I M 1) (u : ℝ) {s : ℝ} (hs : s = 0 ∨ s = 2) :
    mfderiv 𝓘(ℝ, ℝ) I (K 0) (u - π * s) (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ) I (K 0) u (1 : ℝ) := by
  have hd : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I (K 0) t := fun t =>
    (K.contMDiff 0).mdifferentiableAt (by simp)
  rcases hs with rfl | rfl
  · rw [mul_zero, sub_zero]
  · have h := mfderiv_periodic (K.periodic 0) hd (-1) u
    have e : u + ((-1 : ℤ) : ℝ) * (2 * π) = u - π * 2 := by
      push_cast
      ring
    rw [e] at h
    exact h

/-- The velocity of a knot does not change when the parameter is raised by `π s` for `s = 0`
or `s = 2`. -/
theorem mfderiv_knot_add_shift (K : Knot.Link I M 1) (u : ℝ) {s : ℝ} (hs : s = 0 ∨ s = 2) :
    mfderiv 𝓘(ℝ, ℝ) I (K 0) (u + π * s) (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ) I (K 0) u (1 : ℝ) := by
  have hd : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I (K 0) t := fun t =>
    (K.contMDiff 0).mdifferentiableAt (by simp)
  rcases hs with rfl | rfl
  · rw [mul_zero, add_zero]
  · have h := mfderiv_periodic (K.periodic 0) hd 1 u
    have e : u + ((1 : ℤ) : ℝ) * (2 * π) = u + π * 2 := by
      push_cast
      ring
    rw [e] at h
    exact h

/-- Near a parameter where the sine does not vanish, the lowered stadium curve is the stadium
curve moved down by a constant `s`, which is `0` or `2`. -/
theorem exists_stadiumPath_eventuallyEq {α : ℝ} (h : sin α ≠ 0) :
    ∃ s : ℝ, (s = 0 ∨ s = 2) ∧
      stadiumPath =ᶠ[nhds α] fun β => (stadiumX β, stadiumY β - s) := by
  rcases lt_or_gt_of_ne h with hs | hs
  · exact ⟨0, Or.inl rfl, stadiumPath_eventuallyEq_of_neg hs⟩
  · exact ⟨2, Or.inr rfl, stadiumPath_eventuallyEq_of_pos hs⟩

/-- Where the stadium curve lies on the line `x = 0`, the velocity of the chart composed with the
stadium curve is `π cos α / √2` times the velocity of the first knot. -/
theorem mfderiv_chart_stadiumPath_left (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y)) {α : ℝ} (h : 1 ≤ √2 * cos α) :
    mfderiv 𝓘(ℝ, ℝ) I (fun α => b (stadiumPath α)) α (1 : ℝ) =
      (π * (cos α / √2)) • mfderiv 𝓘(ℝ, ℝ) I (K₁ 0) (π * stadiumY α) (1 : ℝ) := by
  rcases eq_or_ne (sin α) 0 with hs | hs
  · rcases sqrt_two_mul_cos_of_sin_eq_zero hs with hc | hc
    · rw [(chart_stadiumPath_eventuallyEq_left h₀ hc).mfderiv_eq]
      exact mfderiv_comp_reparam_apply ((K₁.contMDiff 0).mdifferentiableAt (by simp))
        ((hasDerivAt_stadiumY α).const_mul π)
    · linarith
  · obtain ⟨s, hs2, hev⟩ := exists_stadiumPath_eventuallyEq hs
    have h2 : (fun β => b (stadiumPath β)) =ᶠ[nhds α]
        b ∘ fun β => (stadiumX β, stadiumY β - s) := by
      filter_upwards [hev] with β hβ
      simp only [Function.comp_apply]
      rw [hβ]
    have hq : HasDerivAt (fun β : ℝ => (stadiumX β, stadiumY β - s))
        ((cos α / √2) • ((0 : ℝ), (1 : ℝ))) α := by
      have h3 := ((contDiff_stadium_sub s).differentiable (by simp) α).hasDerivAt
      rw [deriv_stadium_sub_of_deriv_stadiumX (deriv_stadiumX_eq_zero_left h)] at h3
      exact h3
    have hx : stadiumX α = 0 := stadiumX_eq_zero_iff.2 h
    have e0 : mfderiv 𝓘(ℝ, ℝ) I (fun β => b (stadiumPath β)) α =
        mfderiv 𝓘(ℝ, ℝ) I (b ∘ fun β => (stadiumX β, stadiumY β - s)) α := h2.mfderiv_eq
    have e1 := DFunLike.congr_fun e0 (1 : ℝ)
    have e2 := mfderiv_comp_path_apply (I := I) (b := b) (hb.mdifferentiableAt (by simp)) hq
    have hp : (stadiumX α, stadiumY α - s) = ((0 : ℝ), stadiumY α - s) := Prod.ext hx rfl
    have e3 : mfderiv 𝓘(ℝ, ℝ × ℝ) I b (stadiumX α, stadiumY α - s)
          ((cos α / √2) • ((0 : ℝ), (1 : ℝ))) =
        (cos α / √2) • (π • mfderiv 𝓘(ℝ, ℝ) I (K₁ 0) (π * (stadiumY α - s)) (1 : ℝ)) :=
      (mfderiv_apply_smul_of_eq hp _ _).trans
        (congrArg (fun z => (cos α / √2) • z) (mfderiv_chart_left hb h₀ _))
    have e : π * (stadiumY α - s) = π * stadiumY α - π * s := by ring
    have e4 := mfderiv_knot_sub_shift (I := I) K₁ (π * stadiumY α) hs2
    rw [← e] at e4
    have e5 : (cos α / √2) • (π • mfderiv 𝓘(ℝ, ℝ) I (K₁ 0) (π * (stadiumY α - s)) (1 : ℝ)) =
        (π * (cos α / √2)) • mfderiv 𝓘(ℝ, ℝ) I (K₁ 0) (π * stadiumY α) (1 : ℝ) := by
      have e7 : cos α / √2 * π = π * (cos α / √2) := mul_comm _ _
      rw [e4, ← e7]
      exact smul_smul (cos α / √2) π (mfderiv 𝓘(ℝ, ℝ) I (K₁ 0) (π * stadiumY α) (1 : ℝ))
    exact e1.trans (e2.trans (e3.trans e5))

/-- Where the stadium curve lies on the line `x = 1`, the velocity of the chart composed with the
stadium curve is `-π cos α / √2` times the velocity of the second knot. -/
theorem mfderiv_chart_stadiumPath_right (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) {α : ℝ} (h : √2 * cos α ≤ -1) :
    mfderiv 𝓘(ℝ, ℝ) I (fun α => b (stadiumPath α)) α (1 : ℝ) =
      (-(π * (cos α / √2))) • mfderiv 𝓘(ℝ, ℝ) I (K₂ 0) (c - π * stadiumY α) (1 : ℝ) := by
  rcases eq_or_ne (sin α) 0 with hs | hs
  · rcases sqrt_two_mul_cos_of_sin_eq_zero hs with hc | hc
    · linarith
    · rw [(chart_stadiumPath_eventuallyEq_right h₁ hc).mfderiv_eq]
      exact mfderiv_comp_reparam_apply ((K₂.contMDiff 0).mdifferentiableAt (by simp))
        (((hasDerivAt_stadiumY α).const_mul π).const_sub c)
  · obtain ⟨s, hs2, hev⟩ := exists_stadiumPath_eventuallyEq hs
    have h2 : (fun β => b (stadiumPath β)) =ᶠ[nhds α]
        b ∘ fun β => (stadiumX β, stadiumY β - s) := by
      filter_upwards [hev] with β hβ
      simp only [Function.comp_apply]
      rw [hβ]
    have hq : HasDerivAt (fun β : ℝ => (stadiumX β, stadiumY β - s))
        ((cos α / √2) • ((0 : ℝ), (1 : ℝ))) α := by
      have h3 := ((contDiff_stadium_sub s).differentiable (by simp) α).hasDerivAt
      rw [deriv_stadium_sub_of_deriv_stadiumX (deriv_stadiumX_eq_zero_right h)] at h3
      exact h3
    have hx : stadiumX α = 1 := stadiumX_eq_one_iff.2 h
    have e0 : mfderiv 𝓘(ℝ, ℝ) I (fun β => b (stadiumPath β)) α =
        mfderiv 𝓘(ℝ, ℝ) I (b ∘ fun β => (stadiumX β, stadiumY β - s)) α := h2.mfderiv_eq
    have e1 := DFunLike.congr_fun e0 (1 : ℝ)
    have e2 := mfderiv_comp_path_apply (I := I) (b := b) (hb.mdifferentiableAt (by simp)) hq
    have hp : (stadiumX α, stadiumY α - s) = ((1 : ℝ), stadiumY α - s) := Prod.ext hx rfl
    have e3 : mfderiv 𝓘(ℝ, ℝ × ℝ) I b (stadiumX α, stadiumY α - s)
          ((cos α / √2) • ((0 : ℝ), (1 : ℝ))) =
        (cos α / √2) • ((-π) • mfderiv 𝓘(ℝ, ℝ) I (K₂ 0) (c - π * (stadiumY α - s)) (1 : ℝ)) :=
      (mfderiv_apply_smul_of_eq hp _ _).trans
        (congrArg (fun z => (cos α / √2) • z) (mfderiv_chart_right hb h₁ _))
    have e : c - π * (stadiumY α - s) = c - π * stadiumY α + π * s := by ring
    have e4 := mfderiv_knot_add_shift (I := I) K₂ (c - π * stadiumY α) hs2
    rw [← e] at e4
    have e5 : cos α / √2 * -π = -(π * (cos α / √2)) := by ring
    have e6 : (cos α / √2) •
          ((-π) • mfderiv 𝓘(ℝ, ℝ) I (K₂ 0) (c - π * (stadiumY α - s)) (1 : ℝ)) =
        (-(π * (cos α / √2))) • mfderiv 𝓘(ℝ, ℝ) I (K₂ 0) (c - π * stadiumY α) (1 : ℝ) := by
      rw [e4, ← e5]
      exact smul_smul (cos α / √2) (-π) (mfderiv 𝓘(ℝ, ℝ) I (K₂ 0) (c - π * stadiumY α) (1 : ℝ))
    exact e1.trans (e2.trans (e3.trans e6))

/-- On the left segment of the stadium curve the velocity of the band sum is `π cos α / √2` times
the velocity of the first knot. -/
theorem mfderiv_bandSumKnot_left (hb : IsBand b K₁ K₂) (hdisj : Disjoint K₁.carrier K₂.carrier)
    (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y)) (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) {α : ℝ}
    (h : 1 ≤ √2 * cos α) :
    mfderiv 𝓘(ℝ, ℝ) I (bandSumKnot b K₁ K₂ c hb hdisj h₀ h₁ 0) α (1 : ℝ) =
      (π * (cos α / √2)) • mfderiv 𝓘(ℝ, ℝ) I (K₁ 0) (π * stadiumY α) (1 : ℝ) :=
  mfderiv_chart_stadiumPath_left hb.1 h₀ h

/-- On the right segment of the stadium curve the velocity of the band sum is `-π cos α / √2`
times the velocity of the second knot. -/
theorem mfderiv_bandSumKnot_right (hb : IsBand b K₁ K₂) (hdisj : Disjoint K₁.carrier K₂.carrier)
    (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y)) (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) {α : ℝ}
    (h : √2 * cos α ≤ -1) :
    mfderiv 𝓘(ℝ, ℝ) I (bandSumKnot b K₁ K₂ c hb hdisj h₀ h₁ 0) α (1 : ℝ) =
      (-(π * (cos α / √2))) • mfderiv 𝓘(ℝ, ℝ) I (K₂ 0) (c - π * stadiumY α) (1 : ℝ) :=
  mfderiv_chart_stadiumPath_right hb.1 h₁ h

/-- At every common point of the band sum and the first knot their velocities are positively
proportional: the band sum runs along the first knot in the direction of its parametrization. -/
theorem bandSumKnot_codirected_left (hb : IsBand b K₁ K₂)
    (hdisj : Disjoint K₁.carrier K₂.carrier) (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y))
    (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) (s t : ℝ)
    (hst : bandSumKnot b K₁ K₂ c hb hdisj h₀ h₁ 0 s = K₁ 0 t) :
    ∃ r : ℝ, 0 < r ∧ mfderiv 𝓘(ℝ, ℝ) I (bandSumKnot b K₁ K₂ c hb hdisj h₀ h₁ 0) s (1 : ℝ) =
      r • mfderiv 𝓘(ℝ, ℝ) I (K₁ 0) t (1 : ℝ) := by
  have h0 := sqrt_two_pos
  have hpi := pi_pos
  have hst' : b (stadiumPath s) = K₁ 0 t := hst
  have hs : 1 ≤ √2 * cos s := by
    rcases stadium_cases s with h | h | h
    · exact h
    · exfalso
      exact Set.disjoint_left.1 hdisj (hst' ▸ knot_mem_carrier K₁ t)
        (chart_stadiumPath_mem_right h₁ h)
    · exfalso
      exact (chart_stadiumPath_notMem hb h).1 (hst' ▸ knot_mem_carrier K₁ t)
  rw [chart_stadiumPath_left h₀ hs] at hst'
  obtain ⟨k, hk⟩ := (K₁.injective hst').2
  have hcos : 0 < cos s := by
    by_contra hneg
    have : √2 * cos s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0.le (not_lt.1 hneg)
    linarith
  refine ⟨π * (cos s / √2), mul_pos hpi (div_pos hcos h0), ?_⟩
  have hd : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I (K₁ 0) t := fun t =>
    (K₁.contMDiff 0).mdifferentiableAt (by simp)
  have e : t + (k : ℝ) * (2 * π) = π * stadiumY s := by linarith
  have e5 := mfderiv_periodic (I := I) (K₁.periodic 0) hd k t
  rw [e] at e5
  have e6 := mfderiv_bandSumKnot_left hb hdisj h₀ h₁ hs
  rw [e5] at e6
  exact e6

/-- At every common point of the band sum and the second knot their velocities are positively
proportional: the band sum runs along the second knot in the direction of its
parametrization. -/
theorem bandSumKnot_codirected_right (hb : IsBand b K₁ K₂)
    (hdisj : Disjoint K₁.carrier K₂.carrier) (h₀ : ∀ y, b (0, y) = K₁ 0 (π * y))
    (h₁ : ∀ y, b (1, y) = K₂ 0 (c - π * y)) (s t : ℝ)
    (hst : bandSumKnot b K₁ K₂ c hb hdisj h₀ h₁ 0 s = K₂ 0 t) :
    ∃ r : ℝ, 0 < r ∧ mfderiv 𝓘(ℝ, ℝ) I (bandSumKnot b K₁ K₂ c hb hdisj h₀ h₁ 0) s (1 : ℝ) =
      r • mfderiv 𝓘(ℝ, ℝ) I (K₂ 0) t (1 : ℝ) := by
  have h0 := sqrt_two_pos
  have hpi := pi_pos
  have hst' : b (stadiumPath s) = K₂ 0 t := hst
  have hs : √2 * cos s ≤ -1 := by
    rcases stadium_cases s with h | h | h
    · exfalso
      exact Set.disjoint_left.1 hdisj (chart_stadiumPath_mem_left h₀ h)
        (hst' ▸ knot_mem_carrier K₂ t)
    · exact h
    · exfalso
      exact (chart_stadiumPath_notMem hb h).2 (hst' ▸ knot_mem_carrier K₂ t)
  rw [chart_stadiumPath_right h₁ hs] at hst'
  obtain ⟨k, hk⟩ := (K₂.injective hst').2
  have hcos : cos s < 0 := by
    by_contra hneg
    have : 0 ≤ √2 * cos s := mul_nonneg h0.le (not_lt.1 hneg)
    linarith
  refine ⟨-(π * (cos s / √2)), ?_, ?_⟩
  · have : π * (cos s / √2) < 0 := mul_neg_of_pos_of_neg hpi (div_neg_of_neg_of_pos hcos h0)
    linarith
  have hd : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I (K₂ 0) t := fun t =>
    (K₂.contMDiff 0).mdifferentiableAt (by simp)
  have e : t + (k : ℝ) * (2 * π) = c - π * stadiumY s := by linarith
  have e5 := mfderiv_periodic (I := I) (K₂.periodic 0) hd k t
  rw [e] at e5
  have e6 := mfderiv_bandSumKnot_right hb hdisj h₀ h₁ hs
  rw [e5] at e6
  exact e6

end Chart

end Kirby
