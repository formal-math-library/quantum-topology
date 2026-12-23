/-
Pushing a link out of the cylinder over and under the unit ball.
-/
import Canon.Lemmas.Khovanov.Mutation.TurnedPair
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.CarrierComponents
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Pushing a link out of the unit cylinder

Let a link of `ℝ³` lie in the plane `z = 0` near the unit sphere, on its outer side.  A small
horizontal shear at the heights `|z| > 1` takes it off the vertical axis outside the unit ball, and
then the horizontal push `(r, z) ↦ (√(r² + z²), z)` of the points outside the ball takes these out
of the unit cylinder.  Both moves fix the ball and the plane, so they carry two links that agree
outside the ball to two such links, each by an isotopy.

## Main definitions and results

* `Knot.Link.horizScale`: the scaling of the horizontal coordinates of a point.
* `Knot.Link.clearPush`: the shear followed by the push.
* `Knot.Link.exists_isotopicB_clearPush`: a link is isotopic to its image under the move.
* `Knot.Link.exists_clearing`: shears that clear given links exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Knot

namespace Link

variable {n : ℕ}

/-- Scale the horizontal coordinates of a point by `c`. -/
def horizScale (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[c * x 0, c * x 1, x 2]

/-- The square of the distance from the vertical axis. -/
def horizSq (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- The squared horizontal distance is non-negative. -/
theorem horizSq_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ horizSq x := by
  rw [horizSq]; positivity

/-- The squared norm of the vertical projection is the squared horizontal distance. -/
theorem norm_vertProj_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖Diagram.vertProj x‖ ^ 2 = horizSq x := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Diagram.vertProj, horizSq, sq_abs]

/-- The squared norm is the squared horizontal distance plus the squared height. -/
theorem norm_sq_eq_horizSq_add (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = horizSq x + x 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, horizSq, sq_abs]

/-- Horizontal scaling keeps the height. -/
@[simp] theorem horizScale_apply_two (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    horizScale c x 2 = x 2 := by simp [horizScale]

/-- Horizontal scaling multiplies the squared horizontal distance by the square of the factor. -/
theorem horizSq_horizScale (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    horizSq (horizScale c x) = c ^ 2 * horizSq x := by
  simp [horizSq, horizScale]; ring

/-- Two horizontal scalings compose to the scaling by the product. -/
theorem horizScale_horizScale (c d : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    horizScale c (horizScale d x) = horizScale (c * d) x := by
  ext j; fin_cases j <;> simp [horizScale, mul_assoc]

/-- Horizontal scaling by one is the identity. -/
@[simp] theorem horizScale_one (x : EuclideanSpace ℝ (Fin 3)) : horizScale 1 x = x := by
  ext j; fin_cases j <;> simp [horizScale]

/-- Horizontal scaling is smooth in factor and point together. -/
theorem contDiff_horizScale :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => horizScale p.1 p.2 := by
  rw [contDiff_euclidean]
  have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 j :=
    fun j => (contDiff_euclidean.1 contDiff_id j).comp contDiff_snd
  intro j
  fin_cases j
  · simpa [horizScale] using contDiff_fst.mul (hc 0)
  · simpa [horizScale] using contDiff_fst.mul (hc 1)
  · simpa [horizScale] using hc 2

/-- The push at time `u` of a point off the vertical axis: `r² ↦ r² + u z²`. -/
def push (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  horizScale (√(1 + u * (x 2 ^ 2 / horizSq x))) x

/-- The move undoing the push at time `u`. -/
def pull (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  horizScale (√(1 - u * (x 2 ^ 2 / horizSq x))) x

/-- The push fixes the plane of height zero. -/
theorem push_of_apply_two_eq_zero (u : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (h : x 2 = 0) :
    push u x = x := by simp [push, h]

/-- The push at time zero is the identity. -/
@[simp] theorem push_zero (x : EuclideanSpace ℝ (Fin 3)) : push 0 x = x := by simp [push]

/-- The push keeps the height. -/
theorem push_apply_two (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : push u x 2 = x 2 := by simp [push]

/-- Off the axis the push adds `u z²` to the squared horizontal distance. -/
theorem horizSq_push {u : ℝ} (hu : 0 ≤ u) {x : EuclideanSpace ℝ (Fin 3)} (hx : horizSq x ≠ 0) :
    horizSq (push u x) = horizSq x + u * x 2 ^ 2 := by
  have := horizSq_nonneg x
  rw [push, horizSq_horizScale, Real.sq_sqrt (by positivity)]
  field_simp

/-- Off the axis the pull undoes the push. -/
theorem pull_push {u : ℝ} (hu : 0 ≤ u) {x : EuclideanSpace ℝ (Fin 3)} (hx : horizSq x ≠ 0) :
    pull u (push u x) = x := by
  have hpos : 0 < horizSq x := lt_of_le_of_ne (horizSq_nonneg x) (Ne.symm hx)
  rw [pull, horizSq_push hu hx, push_apply_two, push, horizScale_horizScale]
  have hA : 0 < horizSq x + u * x 2 ^ 2 := by positivity
  have h1 : 1 - u * (x 2 ^ 2 / (horizSq x + u * x 2 ^ 2)) =
      horizSq x / (horizSq x + u * x 2 ^ 2) := by
    field_simp; ring
  have h2 : 1 + u * (x 2 ^ 2 / horizSq x) = (horizSq x + u * x 2 ^ 2) / horizSq x := by
    field_simp
  rw [h1, h2, ← Real.sqrt_mul (by positivity), div_mul_div_comm, mul_comm, div_self (by positivity),
    Real.sqrt_one, horizScale_one]

/-- The squared horizontal distance is smooth. -/
theorem contDiff_horizSq : ContDiff ℝ ∞ horizSq := by
  have h := fun j : Fin 3 => contDiff_euclidean.1 (contDiff_id (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin 3)) (n := ∞)) j
  exact ((h 0).pow 2).add ((h 1).pow 2)

/-- Off the axis the push is smooth for non-negative times. -/
theorem contDiffAt_push {p : ℝ × EuclideanSpace ℝ (Fin 3)} (hp : horizSq p.2 ≠ 0)
    (hu : 0 ≤ p.1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => push q.1 q.2) p := by
  have hz : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 2 :=
    (contDiff_euclidean.1 contDiff_id 2).comp contDiff_snd
  have hpos := horizSq_nonneg p.2
  exact contDiff_horizScale.contDiffAt.comp p
    (((contDiffAt_const.add (contDiffAt_fst.mul ((hz.contDiffAt.pow 2).div
      (contDiff_horizSq.comp contDiff_snd).contDiffAt hp))).sqrt
        (show (1 : ℝ) + p.1 * (p.2 2 ^ 2 / horizSq p.2) ≠ 0 by positivity)).prodMk contDiffAt_snd)

/-- The pull is differentiable at pushed points off the axis. -/
theorem differentiableAt_pull_push {u : ℝ} (hu : 0 ≤ u) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : horizSq x ≠ 0) : DifferentiableAt ℝ (pull u) (push u x) := by
  have hz : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    contDiff_euclidean.1 contDiff_id 2
  have hpos : 0 < horizSq x := lt_of_le_of_ne (horizSq_nonneg x) (Ne.symm hx)
  have hA : 0 < horizSq x + u * x 2 ^ 2 := by positivity
  have hne : (1 : ℝ) - u * (push u x 2 ^ 2 / horizSq (push u x)) ≠ 0 := by
    rw [horizSq_push hu hx, push_apply_two, mul_div, sub_ne_zero, ne_eq, eq_div_iff hA.ne']
    linarith
  exact (contDiff_horizScale.contDiffAt.comp (push u x)
    (((contDiffAt_const.sub (contDiffAt_const.mul ((hz.contDiffAt.pow 2).div
      contDiff_horizSq.contDiffAt (by rw [horizSq_push hu hx]; exact hA.ne')))).sqrt
        hne).prodMk contDiffAt_id)).differentiableAt (by simp)

/-- Off the vertical axis the push keeps velocities nonzero. -/
theorem deriv_push_comp_ne_zero {u : ℝ} (hu : 0 ≤ u) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hax : ∀ᶠ s in 𝓝 t, horizSq (γ s) ≠ 0) (hd : deriv γ t ≠ 0) :
    deriv (fun s => push u (γ s)) t ≠ 0 := by
  intro h0
  apply hd
  have hne := hax.self_of_nhds
  have hP : DifferentiableAt ℝ (fun s => push u (γ s)) t :=
    (ContDiffAt.comp t (f := fun s => (u, γ s))
      (g := fun q : ℝ × EuclideanSpace ℝ (Fin 3) => push q.1 q.2)
      (contDiffAt_push (p := (u, γ t)) hne hu)
      (contDiffAt_const.prodMk hγ.contDiffAt)).differentiableAt (by simp)
  have hid : γ =ᶠ[𝓝 t] fun s => pull u (push u (γ s)) := by
    filter_upwards [hax] with s hs
    rw [pull_push hu hs]
  have hc := HasFDerivAt.comp_hasDerivAt (l := pull u) (f := fun s => push u (γ s)) t
    (differentiableAt_pull_push hu hne).hasFDerivAt hP.hasDerivAt
  rw [hid.deriv_eq]
  simpa [h0, Function.comp_def] using hc.deriv

/-- The height profile of the shear: `0` for `|z| ≤ 1` and `1` for `|z| ≥ 1 + ε`. -/
def shearWeight (ε z : ℝ) : ℝ := Real.smoothTransition ((z ^ 2 - 1) / ((1 + ε) ^ 2 - 1))

/-- The weight of the shear vanishes at heights up to `1`. -/
theorem shearWeight_of_abs_le {ε z : ℝ} (hε : 0 < ε) (hz : |z| ≤ 1) : shearWeight ε z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by nlinarith))
  nlinarith [sq_abs z, abs_nonneg z]

/-- The weight of the shear is `1` from height `1 + ε` on. -/
theorem shearWeight_of_le_abs {ε z : ℝ} (hε : 0 < ε) (hz : 1 + ε ≤ |z|) :
    shearWeight ε z = 1 := by
  refine Real.smoothTransition.one_of_one_le ((one_le_div (by nlinarith)).2 ?_)
  nlinarith [sq_abs z, abs_nonneg z]

/-- The weight of the shear is smooth. -/
theorem contDiff_shearWeight (ε : ℝ) : ContDiff ℝ ∞ (shearWeight ε) :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)

/-- The shear by the vector `w` at the heights `|z| ≥ 1 + ε`, the identity for `|z| ≤ 1`. -/
def highShear (ε : ℝ) (w x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x + shearWeight ε (x 2) • w

/-- The shear followed by the push of the points outside the unit ball. -/
def clearPush (ε : ℝ) (w x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if ‖highShear ε w x‖ ≤ 1 then highShear ε w x else push 1 (highShear ε w x)

/-- The conditions under which the move is an isotopy of the link `L`: on its outer side near the
sphere the link lies in the plane `z = 0`, and the short horizontal vector `w` takes it off the
vertical axis at the heights where the shear is complete. -/
structure IsClearing (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (ε : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : Prop where
  pos : 0 < ε
  apply_two : w 2 = 0
  norm_lt : ‖w‖ < ε
  planar : ∀ x ∈ L.carrier, 1 ≤ ‖x‖ → ‖x‖ ≤ 1 + 2 * ε → x 2 = 0
  avoid : ∀ x ∈ L.carrier, 1 + ε ≤ |x 2| → horizSq (x + w) ≠ 0

variable {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {ε : ℝ}
  {w : EuclideanSpace ℝ (Fin 3)}

/-- The height is at most the norm in absolute value. -/
theorem abs_apply_two_le_norm (x : EuclideanSpace ℝ (Fin 3)) : |x 2| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le x 2

/-- The shear fixes the points of height at most `1`. -/
theorem IsClearing.shear_eq_self (h : IsClearing L ε w) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : |x 2| ≤ 1) : highShear ε w x = x := by
  simp [highShear, shearWeight_of_abs_le h.pos hx]

/-- A point far from the ball stays away from it. -/
theorem IsClearing.norm_shear_gt (h : IsClearing L ε w) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : 1 + 2 * ε < ‖x‖) : 1 + ε < ‖highShear ε w x‖ := by
  have h1 : ‖shearWeight ε (x 2) • w‖ ≤ ‖w‖ := by
    rw [norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg w) ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [Real.smoothTransition.nonneg ((x 2 ^ 2 - 1) / ((1 + ε) ^ 2 - 1)),
      show shearWeight ε (x 2) = Real.smoothTransition _ from rfl],
      Real.smoothTransition.le_one _⟩
  have h2 : ‖x‖ ≤ ‖highShear ε w x‖ + ‖shearWeight ε (x 2) • w‖ :=
    calc ‖x‖ = ‖highShear ε w x - shearWeight ε (x 2) • w‖ := by simp [highShear]
      _ ≤ _ := norm_sub_le _ _
  linarith [h.norm_lt]

/-- A point of the link is fixed by the shear or ends up far from the ball. -/
theorem IsClearing.shear_cases (h : IsClearing L ε w) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ L.carrier) : highShear ε w x = x ∧ (‖x‖ ≤ 1 ∨ x 2 = 0) ∧ ‖x‖ ≤ 1 + 2 * ε ∨
      1 + 2 * ε < ‖x‖ ∧ 1 + ε < ‖highShear ε w x‖ := by
  rcases le_or_gt ‖x‖ (1 + 2 * ε) with h1 | h1
  · left
    rcases le_or_gt ‖x‖ 1 with h2 | h2
    · exact ⟨h.shear_eq_self ((abs_apply_two_le_norm x).trans h2), Or.inl h2, h1⟩
    · have hz := h.planar x hx h2.le h1
      exact ⟨h.shear_eq_self (by simp [hz]), Or.inr hz, h1⟩
  · exact Or.inr ⟨h1, h.norm_shear_gt h1⟩

/-- Outside the open ball the sheared link is off the vertical axis. -/
theorem IsClearing.horizSq_shear_ne (h : IsClearing L ε w) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ L.carrier) (hn : 1 ≤ ‖highShear ε w x‖) : horizSq (highShear ε w x) ≠ 0 := by
  intro h0
  have hsq := norm_sq_eq_horizSq_add (highShear ε w x)
  have hz : highShear ε w x 2 = x 2 := by simp [highShear, h.apply_two]
  rw [h0, zero_add, hz] at hsq
  rcases h.shear_cases hx with ⟨he, hb, hle⟩ | ⟨-, hgt⟩
  · rw [he] at hn hsq h0
    rcases hb with hb | hb
    · have h1 : x 2 = 0 := h.planar x hx hn hle
      nlinarith
    · nlinarith
  · have h1 : 1 + ε ≤ |x 2| := by
      nlinarith [sq_abs (x 2), abs_nonneg (x 2), h.pos]
    apply h.avoid x hx h1
    rwa [highShear, shearWeight_of_le_abs h.pos h1, one_smul] at h0

/-- The link moved by the shear, and the isotopy to it. -/
theorem IsClearing.exists_isotopicB_shear (h : IsClearing L ε w) :
    ∃ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L₁ ∧ ∀ i t, L₁ i t = highShear ε w (L i t) := by
  let Γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun u i t =>
    L i t + (u * shearWeight ε (L i t 2)) • w
  have hz : ∀ i, ContDiff ℝ ∞ fun t => L i t 2 := fun i => contDiff_euclidean.1 (L.contDiff i) 2
  have hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2 := fun i =>
    ((L.contDiff i).comp contDiff_snd).add ((contDiff_fst.mul
      (((contDiff_shearWeight ε).comp (hz i)).comp contDiff_snd)).smul contDiff_const)
  have hper : ∀ u i, Function.Periodic (Γ u i) (2 * Real.pi) := fun u i t => by
    simp only [Γ, L.periodic i t]
  have hd : ∀ u i t, deriv (Γ u i) t ≠ 0 := by
    intro u i t h0
    have hz' : HasDerivAt (fun s => L i s 2) (deriv (L i) t 2) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
        ((L.contDiff i).differentiable (by simp) t).hasDerivAt
    have hg : HasDerivAt (fun s => u * shearWeight ε (L i s 2))
        (u * (deriv (shearWeight ε) (L i t 2) * deriv (L i) t 2)) t :=
      (((contDiff_shearWeight ε).differentiable (by simp) _).hasDerivAt.comp t hz').const_mul u
    have hsum : HasDerivAt (Γ u i) (deriv (L i) t +
        (u * (deriv (shearWeight ε) (L i t 2) * deriv (L i) t 2)) • w) t :=
      ((L.contDiff i).differentiable (by simp) t).hasDerivAt.add (hg.smul_const w)
    rw [hsum.deriv] at h0
    have h2 : deriv (L i) t 2 = 0 := by
      simpa [h.apply_two] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h0
    rw [h2, mul_zero, mul_zero, zero_smul, add_zero] at h0
    exact L.deriv_ne_zero i t h0
  have hinj : ∀ u i j s t, Γ u i s = Γ u j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u i j s t e
    have h2 : L i s 2 = L j t 2 := by
      simpa [Γ, h.apply_two] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    simp only [Γ, h2, add_left_inj] at e
    exact L.injective e
  refine ⟨ofContDiff (Γ 1) (fun i => (hΓ i).comp (contDiff_const.prodMk contDiff_id)) (hper 1)
    (hd 1) (hinj 1), ?_, fun i t => by simp [Γ, highShear]⟩
  exact isotopic_of_curveFamily _ _ Γ hΓ (fun u _ => hper u) (fun u _ => hd u)
    (fun u _ => hinj u) (fun i t => by simp [Γ]) fun i t => rfl

/-- A link whose points outside the open ball are off the vertical axis, and near the sphere in
the plane, is isotopic to the link with these points pushed. -/
theorem exists_isotopicB_push {M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hε : 0 < ε) (hax : ∀ x ∈ M.carrier, 1 ≤ ‖x‖ → horizSq x ≠ 0)
    (hpl : ∀ x ∈ M.carrier, 1 ≤ ‖x‖ → ‖x‖ ≤ 1 + ε → x 2 = 0) :
    ∃ M₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      M.IsotopicB M₁ ∧ ∀ i t, M₁ i t = if ‖M i t‖ ≤ 1 then M i t else push 1 (M i t) := by
  set τ : ℝ → ℝ := Real.smoothTransition with hτdef
  have hτ0 : ∀ u, 0 ≤ τ u := Real.smoothTransition.nonneg
  let Γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun u i t =>
    if ‖M i t‖ ≤ 1 then M i t else push (τ u) (M i t)
  -- near the sphere both rules give the point itself
  have hnear : ∀ i t, ‖M i t‖ < 1 + ε → ∀ᶠ s in 𝓝 t, ∀ u, Γ u i s = M i s := by
    intro i t ht
    filter_upwards [(M.contDiff i).continuous.norm.continuousAt.eventually_lt_const ht] with s hs u
    simp only [Γ]
    split_ifs with h1
    · rfl
    · exact push_of_apply_two_eq_zero _
        (hpl _ (apply_mem_carrier M i s) (le_of_not_ge h1) hs.le)
  have hfar : ∀ i t, 1 < ‖M i t‖ → ∀ᶠ s in 𝓝 t, ∀ u, Γ u i s = push (τ u) (M i s) := by
    intro i t ht
    filter_upwards [(M.contDiff i).continuous.norm.continuousAt.eventually_const_lt ht] with s hs u
    simp only [Γ, not_le.2 hs, if_false]
  have hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2 := by
    intro i
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    rcases lt_or_ge ‖M i p.2‖ (1 + ε) with h1 | h1
    · refine ((M.contDiff i).comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually (hnear i p.2 h1)] with q hq using hq _
    · have h2 : 1 < ‖M i p.2‖ := by linarith
      have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => push (τ q.1) (M i q.2)) p :=
        ContDiffAt.comp p (f := fun q : ℝ × ℝ => (τ q.1, M i q.2))
          (g := fun q : ℝ × EuclideanSpace ℝ (Fin 3) => push q.1 q.2)
          (contDiffAt_push (p := (τ p.1, M i p.2)) (hax _ (apply_mem_carrier M i _) h2.le) (hτ0 _))
          ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
            ((M.contDiff i).comp contDiff_snd)).contDiffAt
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually (hfar i p.2 h2)] with q hq using hq _
  have hper : ∀ u i, Function.Periodic (Γ u i) (2 * Real.pi) := fun u i t => by
    simp only [Γ, M.periodic i t]
  have hd : ∀ u i t, deriv (Γ u i) t ≠ 0 := by
    intro u i t
    rcases lt_or_ge ‖M i t‖ (1 + ε) with h1 | h1
    · rw [Filter.EventuallyEq.deriv_eq ((hnear i t h1).mono fun s hs => hs u)]
      exact M.deriv_ne_zero i t
    · have h2 : 1 < ‖M i t‖ := by linarith
      rw [Filter.EventuallyEq.deriv_eq ((hfar i t h2).mono fun s hs => hs u)]
      refine deriv_push_comp_ne_zero (hτ0 u) (M.contDiff i) ?_ (M.deriv_ne_zero i t)
      filter_upwards [(M.contDiff i).continuous.norm.continuousAt.eventually_const_lt h2] with s hs
      exact hax _ (apply_mem_carrier M i s) hs.le
  have hmixed : ∀ u, ∀ x ∈ M.carrier, ∀ y ∈ M.carrier, ‖x‖ ≤ 1 → 1 < ‖y‖ →
      x ≠ push (τ u) y := by
    intro u x _ y hy hx hy1 e
    have hne := hax y hy hy1.le
    have h2 : horizSq x = horizSq y + τ u * y 2 ^ 2 := by rw [e, horizSq_push (hτ0 u) hne]
    have h3 : x 2 = y 2 := by rw [e, push_apply_two]
    have hxn := norm_sq_eq_horizSq_add x
    have hyn := norm_sq_eq_horizSq_add y
    rw [h2, h3] at hxn
    nlinarith [mul_nonneg (hτ0 u) (sq_nonneg (y 2)), norm_nonneg x, norm_nonneg y]
  have hinj : ∀ u i j s t, Γ u i s = Γ u j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u i j s t e
    simp only [Γ] at e
    split_ifs at e with h1 h2 h2
    · exact M.injective e
    · exact absurd e (hmixed u _ (apply_mem_carrier M i s) _ (apply_mem_carrier M j t) h1
        (not_le.1 h2))
    · exact absurd e.symm (hmixed u _ (apply_mem_carrier M j t) _ (apply_mem_carrier M i s) h2
        (not_le.1 h1))
    · refine M.injective ?_
      rw [← pull_push (hτ0 u) (hax _ (apply_mem_carrier M i s) (le_of_not_ge h1)), e,
        pull_push (hτ0 u) (hax _ (apply_mem_carrier M j t) (le_of_not_ge h2))]
  have hc : ∀ i, ContDiff ℝ ∞ (Γ 1 i) := fun i => by
    have h := ContDiff.comp (f := fun t : ℝ => ((1 : ℝ), t)) (g := fun p : ℝ × ℝ => Γ p.1 i p.2)
      (hΓ i) (contDiff_const.prodMk contDiff_id)
    exact h
  refine ⟨ofContDiff (Γ 1) hc (hper 1) (hd 1) (hinj 1), ?_, fun i t => by simp [Γ, τ]⟩
  refine isotopic_of_curveFamily _ _ Γ hΓ (fun u _ => hper u) (fun u _ => hd u)
    (fun u _ => hinj u) (fun i t => ?_) fun i t => rfl
  simp [Γ, τ]

/-- A link is isotopic to its image under the shear followed by the push. -/
theorem IsClearing.exists_isotopicB_clearPush (h : IsClearing L ε w) :
    ∃ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L₁ ∧ ∀ i t, L₁ i t = clearPush ε w (L i t) := by
  obtain ⟨M, hLM, hM⟩ := h.exists_isotopicB_shear
  have hmem : ∀ y ∈ M.carrier, ∃ x ∈ L.carrier, y = highShear ε w x := by
    intro y hy
    simp only [carrier, Set.mem_iUnion, Set.mem_range] at hy
    obtain ⟨i, t, rfl⟩ := hy
    exact ⟨L i t, apply_mem_carrier L i t, hM i t⟩
  obtain ⟨M₁, hMM, hM₁⟩ := exists_isotopicB_push (M := M) h.pos
    (fun y hy hn => by
      obtain ⟨x, hx, rfl⟩ := hmem y hy
      exact h.horizSq_shear_ne hx hn)
    (fun y hy hn hle => by
      obtain ⟨x, hx, rfl⟩ := hmem y hy
      rcases h.shear_cases hx with ⟨he, -, hle'⟩ | ⟨-, hgt⟩
      · rw [he] at hn ⊢
        exact h.planar x hx hn hle'
      · linarith)
  exact ⟨M₁, hLM.trans hMM, fun i t => by rw [hM₁, hM]; rfl⟩

/-- The move fixes the points of the link near the ball and takes the others out of the cylinder
of radius `1 + ε`. -/
theorem IsClearing.clearPush_cases (h : IsClearing L ε w) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ L.carrier) : ‖x‖ ≤ 1 + 2 * ε ∧ clearPush ε w x = x ∨
      1 + 2 * ε < ‖x‖ ∧ 1 + ε < ‖Diagram.vertProj (clearPush ε w x)‖ := by
  rcases h.shear_cases hx with ⟨he, hb, hle⟩ | ⟨hgt, hgt'⟩
  · refine Or.inl ⟨hle, ?_⟩
    rw [clearPush, he]
    split_ifs with h1
    · rfl
    · exact push_of_apply_two_eq_zero _ (hb.resolve_left h1)
  · refine Or.inr ⟨hgt, ?_⟩
    have h1 : ¬ ‖highShear ε w x‖ ≤ 1 := by linarith [h.pos]
    rw [clearPush, if_neg h1]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [norm_vertProj_sq, horizSq_push zero_le_one (h.horizSq_shear_ne hx (le_of_not_ge h1)),
      one_mul, ← norm_sq_eq_horizSq_add]
    exact pow_lt_pow_left₀ hgt' (by linarith [h.pos]) two_ne_zero

/-- A short horizontal vector which clears the link exists. -/
theorem exists_clearing
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (hε : 0 < ε)
    (hpl : ∀ x ∈ L.carrier, 1 ≤ ‖x‖ → ‖x‖ ≤ 1 + 2 * ε → x 2 = 0) :
    ∃ w, IsClearing L ε w := by
  have hproj : ContDiff ℝ ∞ Diagram.vertProj := by
    rw [contDiff_euclidean]
    intro j
    fin_cases j
    · simpa [Diagram.vertProj] using contDiff_euclidean.1 contDiff_id (0 : Fin 3)
    · simpa [Diagram.vertProj] using contDiff_euclidean.1 contDiff_id (1 : Fin 3)
  have hc : ∀ i, ContDiff ℝ ∞ fun t => -Diagram.vertProj (L i t) := fun i =>
    (hproj.comp (L.contDiff i)).neg
  obtain ⟨v, hv, hv'⟩ := (dense_iInter_of_isOpen
    (f := fun i => (range fun t => -Diagram.vertProj (L i t))ᶜ)
    (fun i => by
      rw [isOpen_compl_iff, show (fun t => -Diagram.vertProj (L i t)) =
        (fun x => -Diagram.vertProj x) ∘ L i from rfl, range_comp]
      exact ((isCompact_range L i).image hproj.continuous.neg).isClosed)
    (fun i => ((hc i).of_le (by simp)).dense_compl_range_of_finrank_lt_finrank
      (by simp))).exists_mem_open Metric.isOpen_ball ⟨0, Metric.mem_ball_self hε⟩
  rw [mem_iInter] at hv
  refine ⟨!₂[v 0, v 1, 0], hε, by simp, ?_, hpl, fun x hx _ h0 => ?_⟩
  · have : ‖(!₂[v 0, v 1, 0] : EuclideanSpace ℝ (Fin 3))‖ = ‖v‖ := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    rw [this]
    exact mem_ball_zero_iff.1 hv'
  · simp only [carrier, Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨i, t, rfl⟩ := hx
    have e0 : L i t 0 + v 0 = 0 := by
      simp [horizSq] at h0
      nlinarith [sq_nonneg (L i t 0 + v 0), sq_nonneg (L i t 1 + v 1)]
    have e1 : L i t 1 + v 1 = 0 := by
      simp [horizSq] at h0
      nlinarith [sq_nonneg (L i t 0 + v 0), sq_nonneg (L i t 1 + v 1)]
    apply hv i
    refine ⟨t, ?_⟩
    ext j
    fin_cases j <;> simp [Diagram.vertProj] <;> linarith

end Link

end Knot
