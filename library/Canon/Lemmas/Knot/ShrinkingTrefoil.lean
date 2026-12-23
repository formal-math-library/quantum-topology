/-
The trefoil shrunk to a point: a continuous family of smooth knots from the trefoil to the circle.
-/
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Order.ProjIcc

/-!
# A continuous family of smooth knots that is not a smooth isotopy

Every member of a family of knots can be a smooth embedding while the family, continuous jointly
in the parameter and the point of the circle, changes the knot type: a knotted part shrinks to a
point.  The file builds such a family from the trefoil to the plane circle.

The trefoil is translated so that it passes through the origin `0` and lies in the half space
`x 0 ≤ 0`, and is carried by the special conformal transformations `Knot.ShrinkingTrefoil.sct`,
whose poles lie on the other side.  The knot is then magnified by `1 / ε` about the origin before
the transformation, with the parameter of the circle slowed down there by
`Knot.ShrinkingTrefoil.slowDown`.  As `ε` tends to `0` the curves converge uniformly to a circle.

## Main results

* `Knot.exists_continuous_family_trefoilCurve_unknotCurve`: smooth embedded closed curves,
  depending continuously on a parameter, that join the trefoil curve to the plane circle.
-/

open Set Filter Function
open scoped ContDiff Topology Real

noncomputable section

namespace Knot.ShrinkingTrefoil

/-- A smooth, regular, simple curve of period `2π`. -/
def IsEmbeddedLoop (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContDiff ℝ ∞ γ ∧ Periodic γ (2 * π) ∧ (∀ t, deriv γ t ≠ 0) ∧
    ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * π)

/-- A family of loops, jointly continuous over `[0, 1]`, joins two loops. -/
def Joined (γ₀ γ₁ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
    ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsEmbeddedLoop (f u)) ∧ f 0 = γ₀ ∧ f 1 = γ₁

theorem Joined.symm {γ₀ γ₁ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : Joined γ₀ γ₁) :
    Joined γ₁ γ₀ := by
  obtain ⟨f, hf, hl, h0, h1⟩ := h
  refine ⟨fun u => f (1 - u), ?_, fun u hu => hl _ ⟨by linarith [hu.2], by linarith [hu.1]⟩,
    by simpa using h1, by simpa using h0⟩
  exact hf.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
    fun p hp => ⟨⟨show 0 ≤ 1 - p.1 by linarith [hp.1.2], show 1 - p.1 ≤ 1 by linarith [hp.1.1]⟩,
      mem_univ _⟩

theorem Joined.trans {γ₀ γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : Joined γ₀ γ₁)
    (h' : Joined γ₁ γ₂) : Joined γ₀ γ₂ := by
  obtain ⟨f, hf, hl, hf0, hf1⟩ := h
  obtain ⟨g, hg, hl', hg0, hg1⟩ := h'
  let c : ℝ → ℝ := fun u => projIcc (0 : ℝ) 1 zero_le_one u
  have hc : ∀ u, c u ∈ Icc (0 : ℝ) 1 := fun u => (projIcc (0 : ℝ) 1 zero_le_one u).2
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  refine ⟨fun u => if u ≤ 1 / 2 then f (c (2 * u)) else g (c (2 * u - 1)), ?_, ?_, ?_, ?_⟩
  · have e : (fun p : ℝ × ℝ => (if p.1 ≤ 1 / 2 then f (c (2 * p.1)) else g (c (2 * p.1 - 1))) p.2)
        = fun p => if p.1 ≤ 1 / 2 then f (c (2 * p.1)) p.2 else g (c (2 * p.1 - 1)) p.2 := by
      funext p
      split_ifs <;> rfl
    rw [e]
    refine (Continuous.if_le ?_ ?_ continuous_fst continuous_const ?_).continuousOn
    · exact hf.comp_continuous
        ((hcc.comp (continuous_const.mul continuous_fst)).prodMk continuous_snd)
        fun p => ⟨hc _, mem_univ _⟩
    · exact hg.comp_continuous
        ((hcc.comp ((continuous_const.mul continuous_fst).sub continuous_const)).prodMk
          continuous_snd) fun p => ⟨hc _, mem_univ _⟩
    · intro p hp
      have h1 : c (2 * p.1) = 1 := by simp [c, hp, projIcc_right]
      have h2 : c (2 * p.1 - 1) = 0 := by simp [c, hp, projIcc_left]
      rw [h1, h2, hf1, hg0]
  · intro u _
    dsimp only
    split_ifs
    exacts [hl _ (hc _), hl' _ (hc _)]
  · simp [c, projIcc_left, hf0]
  · norm_num [c, projIcc_right, hg1]

/-- A loop composed with an increasing change of parameter that adds `2π` over a period. -/
theorem IsEmbeddedLoop.comp {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsEmbeddedLoop γ)
    {ψ ψ' : ℝ → ℝ} (hs : ContDiff ℝ ∞ ψ) (hd : ∀ t, HasDerivAt ψ (ψ' t) t)
    (hpos : ∀ t, 0 < ψ' t) (hp : ∀ t, ψ (t + 2 * π) = ψ t + 2 * π) :
    IsEmbeddedLoop (γ ∘ ψ) := by
  obtain ⟨hγ, hper, hne, hinj⟩ := h
  refine ⟨hγ.comp hs, fun t => by simp only [comp_apply, hp, hper (ψ t)], fun t => ?_,
    fun s t e => ?_⟩
  · rw [((hγ.differentiable (by simp)) (ψ t)).hasDerivAt.scomp t (hd t) |>.deriv]
    exact smul_ne_zero (hpos t).ne' (hne _)
  · obtain ⟨k, hk⟩ := hinj _ _ e
    have hmono : StrictMono ψ := strictMono_of_deriv_pos fun t => (hd t).deriv ▸ hpos t
    have hq : Periodic (fun u => ψ u - u) (2 * π) := fun u => by
      simp only [hp u]
      ring
    have hq' : ψ (t + k * (2 * π)) - (t + k * (2 * π)) = ψ t - t := hq.int_mul k t
    exact ⟨k, by linarith [hmono.injective (show ψ s = ψ (t + k * (2 * π)) by linarith)]⟩

theorem IsEmbeddedLoop.const_smul {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsEmbeddedLoop γ)
    {c : ℝ} (hc : c ≠ 0) : IsEmbeddedLoop fun t => c • γ t := by
  obtain ⟨hγ, hper, hne, hinj⟩ := h
  refine ⟨hγ.const_smul c, fun t => by simp only [hper t], fun t => ?_,
    fun s t e => hinj s t (smul_right_injective _ hc e)⟩
  rw [deriv_fun_const_smul c (hγ.differentiable (by simp) t)]
  exact smul_ne_zero hc (hne t)

theorem IsEmbeddedLoop.sub_const {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsEmbeddedLoop γ)
    (v : EuclideanSpace ℝ (Fin 3)) : IsEmbeddedLoop fun t => γ t - v := by
  obtain ⟨hγ, hper, hne, hinj⟩ := h
  refine ⟨hγ.sub contDiff_const, fun t => by simp only [hper t], fun t => ?_,
    fun s t e => hinj s t (sub_left_inj.1 e)⟩
  rw [deriv_sub_const]
  exact hne t

/-! ### The conformal transformations -/

/-- The squared length in coordinates. -/
def nsq (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

/-- The denominator of the special conformal transformation. -/
def den (l : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 - 2 * l * x 0 + l ^ 2 * nsq x

/-- The special conformal transformation of `ℝ³` along the first axis: inversion, translation by
`-l` along the axis, inversion. -/
def sct (l : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(x 0 - l * nsq x) / den l x, x 1 / den l x, x 2 / den l x]

theorem contDiff_nsq : ContDiff ℝ ∞ nsq := by
  unfold nsq
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i :=
    contDiff_euclidean.1 contDiff_id
  exact (((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)

theorem continuous_nsq : Continuous nsq := contDiff_nsq.continuous

theorem continuous_den :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) => den p.1 p.2 := by
  unfold den
  exact (continuous_const.sub ((continuous_const.mul continuous_fst).mul
    ((PiLp.continuous_apply 2 _ 0).comp continuous_snd))).add
      ((continuous_fst.pow 2).mul (continuous_nsq.comp continuous_snd))

theorem continuousAt_sct {p : ℝ × EuclideanSpace ℝ (Fin 3)} (h : den p.1 p.2 ≠ 0) :
    ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => sct q.1 q.2) p := by
  have hx : ∀ i : Fin 3, ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 i) p := fun i =>
    ((PiLp.continuous_apply 2 _ i).comp continuous_snd).continuousAt
  have hn : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => nsq q.2) p :=
    (continuous_nsq.comp continuous_snd).continuousAt
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.comp'
    (continuousAt_pi.2 fun i => ?_)
  fin_cases i
  · exact ((hx 0).sub (continuous_fst.continuousAt.mul hn)).div continuous_den.continuousAt h
  · exact (hx 1).div continuous_den.continuousAt h
  · exact (hx 2).div continuous_den.continuousAt h

theorem contDiffAt_sct {l : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (h : den l x ≠ 0) :
    ContDiffAt ℝ ∞ (sct l) x := by
  have hx : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => y i) x := fun i =>
    (contDiff_euclidean.1 contDiff_id i).contDiffAt
  have hd : ContDiffAt ℝ ∞ (den l) x := by
    unfold den
    exact (contDiffAt_const.sub (contDiffAt_const.mul (hx 0))).add
      (contDiffAt_const.mul contDiff_nsq.contDiffAt)
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact ((hx 0).sub (contDiffAt_const.mul contDiff_nsq.contDiffAt)).div hd h
  · exact (hx 1).div hd h
  · exact (hx 2).div hd h

theorem nsq_sct {l : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (h : den l x ≠ 0) :
    nsq (sct l x) = nsq x / den l x := by
  simp [nsq, sct]
  field_simp
  simp only [den, nsq]
  ring

theorem den_sct {l : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (h : den l x ≠ 0) :
    den (-l) (sct l x) = 1 / den l x := by
  rw [den, nsq_sct h]
  simp only [sct, PiLp.toLp_apply, Matrix.cons_val_zero]
  field_simp
  simp only [den]
  ring

theorem sct_neg_sct {l : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (h : den l x ≠ 0) :
    sct (-l) (sct l x) = x := by
  ext i
  fin_cases i <;> simp [sct] <;> rw [show !₂[(x 0 - l * nsq x) / den l x, x 1 / den l x,
    x 2 / den l x] = sct l x from rfl, den_sct h]
  · rw [nsq_sct h]
    field_simp
    ring
  all_goals field_simp

/-- A loop that misses the pole of a special conformal transformation stays one. -/
theorem IsEmbeddedLoop.sct {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsEmbeddedLoop γ) {l : ℝ}
    (hl : ∀ t, den l (γ t) ≠ 0) : IsEmbeddedLoop fun t => ShrinkingTrefoil.sct l (γ t) := by
  obtain ⟨hγ, hper, hne, hinj⟩ := h
  have hsm : ContDiff ℝ ∞ fun t => ShrinkingTrefoil.sct l (γ t) :=
    contDiff_iff_contDiffAt.2 fun t => (contDiffAt_sct (hl t)).comp t hγ.contDiffAt
  refine ⟨hsm, fun t => by simp only [hper t], fun t h0 => hne t ?_, fun s t e => hinj s t ?_⟩
  · have hd : DifferentiableAt ℝ (ShrinkingTrefoil.sct (-l)) (ShrinkingTrefoil.sct l (γ t)) :=
      (contDiffAt_sct (by rw [den_sct (hl t)]; exact one_div_ne_zero (hl t))).differentiableAt
        (by simp)
    have h1 := hd.hasFDerivAt.comp_hasDerivAt t ((hsm.differentiable (by simp)) t).hasDerivAt
    rw [h0, map_zero] at h1
    have e : γ = ShrinkingTrefoil.sct (-l) ∘ fun u => ShrinkingTrefoil.sct l (γ u) :=
      funext fun u => (sct_neg_sct (hl u)).symm
    rw [e]
    exact h1.deriv
  · simp only at e
    rw [← sct_neg_sct (hl s), e, sct_neg_sct (hl t)]

/-! ### The trefoil through the origin -/

/-- The trefoil translated so that it passes through the origin at the parameter `0`. -/
def movedTrefoil (t : ℝ) : EuclideanSpace ℝ (Fin 3) := trefoilCurve t - trefoilCurve 0

theorem isEmbeddedLoop_trefoilCurve : IsEmbeddedLoop trefoilCurve :=
  ⟨contDiff_trefoilCurve, periodic_trefoilCurve, deriv_trefoilCurve_ne_zero,
    fun _ _ h => trefoilCurve_injective h⟩

theorem isEmbeddedLoop_movedTrefoil : IsEmbeddedLoop movedTrefoil :=
  isEmbeddedLoop_trefoilCurve.sub_const _

theorem movedTrefoil_apply (t : ℝ) :
    movedTrefoil t 0 = (2 + Real.cos (3 * t)) * Real.cos (2 * t) - 3 ∧
      movedTrefoil t 1 = (2 + Real.cos (3 * t)) * Real.sin (2 * t) ∧
      movedTrefoil t 2 = Real.sin (3 * t) := by
  simp [movedTrefoil, trefoilCurve]
  norm_num

theorem movedTrefoil_zero_nonpos (t : ℝ) : movedTrefoil t 0 ≤ 0 := by
  rw [(movedTrefoil_apply t).1]
  nlinarith [Real.cos_le_one (3 * t), Real.neg_one_le_cos (3 * t), Real.cos_le_one (2 * t)]

theorem one_le_den {l : ℝ} (hl : 0 ≤ l) {x : EuclideanSpace ℝ (Fin 3)} (hx : x 0 ≤ 0) :
    1 ≤ den l x := by
  have h1 : 0 ≤ nsq x := by unfold nsq; positivity
  have h2 := mul_nonneg (sq_nonneg l) h1
  have h3 := mul_nonneg hl (neg_nonneg.2 hx)
  unfold den
  linarith

/-! ### Slowing the parameter down near the base point -/

/-- The change of parameter that multiplies the tangent of the half angle by `κ`. -/
def slowDown (κ t : ℝ) : ℝ :=
  t + 2 * Real.arctan ((κ - 1) * (Real.cos (t / 2) * Real.sin (t / 2)) /
    (Real.cos (t / 2) ^ 2 + κ * Real.sin (t / 2) ^ 2))

/-- The length of `(cos (t/2), κ sin (t/2))`. -/
def halfRadius (κ t : ℝ) : ℝ :=
  Real.sqrt (Real.cos (t / 2) ^ 2 + κ ^ 2 * Real.sin (t / 2) ^ 2)

theorem slowDown_den_pos {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    0 < Real.cos (t / 2) ^ 2 + κ * Real.sin (t / 2) ^ 2 := by
  rcases eq_or_ne (Real.sin (t / 2)) 0 with h | h
  · nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  · positivity

theorem halfRadius_pos {κ : ℝ} (hκ : 0 < κ) (t : ℝ) : 0 < halfRadius κ t := by
  refine Real.sqrt_pos.2 ?_
  rcases eq_or_ne (Real.sin (t / 2)) 0 with h | h
  · nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  · positivity

theorem continuousAt_slowDown {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ => slowDown q.1 q.2) p := by
  unfold slowDown
  refine continuous_snd.continuousAt.add (continuousAt_const.mul
    (Real.continuous_arctan.continuousAt.comp ?_))
  exact ((by fun_prop : Continuous fun q : ℝ × ℝ =>
      (q.1 - 1) * (Real.cos (q.2 / 2) * Real.sin (q.2 / 2))).continuousAt).div
    (by fun_prop : Continuous fun q : ℝ × ℝ =>
      Real.cos (q.2 / 2) ^ 2 + q.1 * Real.sin (q.2 / 2) ^ 2).continuousAt
    (slowDown_den_pos hp p.2).ne'

theorem contDiff_slowDown {κ : ℝ} (hκ : 0 < κ) : ContDiff ℝ ∞ (slowDown κ) := by
  unfold slowDown
  exact contDiff_id.add (contDiff_const.mul (Real.contDiff_arctan.comp
    ((by fun_prop : ContDiff ℝ ∞ fun t : ℝ =>
        (κ - 1) * (Real.cos (t / 2) * Real.sin (t / 2))).div
      (by fun_prop : ContDiff ℝ ∞ fun t : ℝ =>
        Real.cos (t / 2) ^ 2 + κ * Real.sin (t / 2) ^ 2)
      fun t => (slowDown_den_pos hκ t).ne')))

theorem slowDown_add_two_pi (κ t : ℝ) : slowDown κ (t + 2 * π) = slowDown κ t + 2 * π := by
  simp only [slowDown, show (t + 2 * π) / 2 = t / 2 + π by ring, Real.cos_add_pi,
    Real.sin_add_pi, neg_mul_neg, neg_sq]
  ring

theorem one_add_sq {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    1 + ((κ - 1) * (Real.cos (t / 2) * Real.sin (t / 2)) /
        (Real.cos (t / 2) ^ 2 + κ * Real.sin (t / 2) ^ 2)) ^ 2 =
      (halfRadius κ t / (Real.cos (t / 2) ^ 2 + κ * Real.sin (t / 2) ^ 2)) ^ 2 := by
  have hd := (slowDown_den_pos hκ t).ne'
  rw [div_pow (halfRadius κ t), halfRadius, Real.sq_sqrt (by positivity)]
  field_simp
  linear_combination (Real.cos (t / 2) ^ 2 + κ ^ 2 * Real.sin (t / 2) ^ 2) *
    Real.sin_sq_add_cos_sq (t / 2)

/-- The half angle of `slowDown κ t` is that of `(cos (t/2), κ sin (t/2))`. -/
theorem slowDown_half {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    Real.cos (slowDown κ t / 2) = Real.cos (t / 2) / halfRadius κ t ∧
      Real.sin (slowDown κ t / 2) = κ * Real.sin (t / 2) / halfRadius κ t := by
  have hd := slowDown_den_pos hκ t
  have hr := halfRadius_pos hκ t
  simp only [slowDown, add_div, mul_div_assoc, Real.cos_add, Real.sin_add,
    mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), Real.cos_arctan, Real.sin_arctan]
  simp only [← mul_div_assoc, one_add_sq hκ t, Real.sqrt_sq (div_pos hr hd).le]
  refine ⟨?_, ?_⟩
  · field_simp
    linear_combination Real.cos (t / 2) * Real.sin_sq_add_cos_sq (t / 2)
  · field_simp
    rw [div_eq_iff (fun h => hd.ne' (by linarith))]
    linear_combination κ * Real.sin (t / 2) *
      (Real.cos (t / 2) ^ 2 + κ * Real.sin (t / 2) ^ 2) * Real.sin_sq_add_cos_sq (t / 2)

theorem hasDerivAt_slowDown {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    HasDerivAt (slowDown κ) (κ / halfRadius κ t ^ 2) t := by
  have hd := (slowDown_den_pos hκ t).ne'
  have h2 : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have ha := (Real.hasDerivAt_cos (t / 2)).comp t h2
  have hb := (Real.hasDerivAt_sin (t / 2)).comp t h2
  have hq := ((ha.mul hb).const_mul (κ - 1)).div ((ha.pow 2).add ((hb.pow 2).const_mul κ)) hd
  have h := (hasDerivAt_id t).add (((Real.hasDerivAt_arctan _).comp t hq).const_mul 2)
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply, comp_apply, Pi.add_apply, Pi.div_apply]
  rw [one_add_sq hκ t, div_pow]
  have hr := (halfRadius_pos hκ t).ne'
  rw [show halfRadius κ t ^ 2 = Real.cos (t / 2) ^ 2 + κ ^ 2 * Real.sin (t / 2) ^ 2 from
    Real.sq_sqrt (by positivity)]
  have hR : Real.cos (t / 2) ^ 2 + κ ^ 2 * Real.sin (t / 2) ^ 2 ≠ 0 := by
    rw [← Real.sq_sqrt (show 0 ≤ Real.cos (t / 2) ^ 2 + κ ^ 2 * Real.sin (t / 2) ^ 2 by positivity)]
    exact pow_ne_zero 2 hr
  field_simp
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  linear_combination (κ + (κ - 1) * (Real.cos (t / 2) ^ 2 - κ * Real.sin (t / 2) ^ 2)) *
    Real.sin_sq_add_cos_sq (t / 2)

theorem slowDown_one (t : ℝ) : slowDown 1 t = t := by simp [slowDown]

/-- A loop run through `slowDown κ` is a loop. -/
theorem IsEmbeddedLoop.slowDown {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsEmbeddedLoop γ)
    {κ : ℝ} (hκ : 0 < κ) : IsEmbeddedLoop (γ ∘ ShrinkingTrefoil.slowDown κ) :=
  h.comp (contDiff_slowDown hκ) (hasDerivAt_slowDown hκ)
    (fun t => div_pos hκ (pow_pos (halfRadius_pos hκ t) 2)) (slowDown_add_two_pi κ)

/-! ### Magnifying about the origin -/

/-- The moved trefoil at `2h`, divided by `sin h`, as a polynomial in `(cos h, sin h)`. -/
def chord (c s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[s * (-(24 * c ^ 2) - 2 * (3 - 4 * s ^ 2) ^ 2 + 16 * s ^ 2 * c ^ 2 * (3 - 4 * s ^ 2) ^ 2),
    4 * c * (3 - 2 * s ^ 2 * (3 - 4 * s ^ 2) ^ 2) * (c ^ 2 - s ^ 2),
    2 * c * (3 - 4 * s ^ 2) * (4 * c ^ 2 - 3)]

theorem continuous_chord : Continuous fun σ : ℝ × ℝ => chord σ.1 σ.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem movedTrefoil_two_mul (h : ℝ) :
    movedTrefoil (2 * h) = Real.sin h • chord (Real.cos h) (Real.sin h) := by
  obtain ⟨e0, e1, e2⟩ := movedTrefoil_apply (2 * h)
  have c6 : Real.cos (3 * (2 * h)) = 1 - 2 * Real.sin (3 * h) ^ 2 := by
    rw [show 3 * (2 * h) = 2 * (3 * h) by ring, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (3 * h)
  have c4 : Real.cos (2 * (2 * h)) = 1 - 2 * Real.sin (2 * h) ^ 2 := by
    rw [Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (2 * h)
  have s4 : Real.sin (2 * (2 * h)) = 2 * Real.sin (2 * h) * Real.cos (2 * h) := Real.sin_two_mul _
  have s6 : Real.sin (3 * (2 * h)) = 2 * Real.sin (3 * h) * Real.cos (3 * h) := by
    rw [show 3 * (2 * h) = 2 * (3 * h) by ring, Real.sin_two_mul]
  ext i
  fin_cases i
  · simp [e0, c6, c4, chord, Real.sin_three_mul, Real.sin_two_mul]
    ring
  · simp [e1, c6, s4, chord, Real.sin_three_mul, Real.sin_two_mul, Real.cos_two_mul']
    ring
  · simp [e2, s6, chord, Real.sin_three_mul, Real.cos_three_mul]
    ring

theorem nsq_chord_pos {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : 0 < nsq (chord c s) := by
  by_contra hn
  have h0 : ∀ i : Fin 3, chord c s i = 0 := by
    have := not_lt.1 hn
    unfold nsq at this
    intro i
    refine sq_eq_zero_iff.1 ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      nlinarith [sq_nonneg (chord c s 0), sq_nonneg (chord c s 1), sq_nonneg (chord c s 2)]
  have e0 := h0 0
  have e1 := h0 1
  have e2 := h0 2
  simp [chord] at e0 e1 e2
  have hs : s ^ 2 = 1 - c ^ 2 := by linarith
  rcases e2 with (e | e) | e
  · subst e
    rcases e0 with e0 | e0
    · subst e0; norm_num at h
    · have : s ^ 2 = 1 := by linarith
      rw [this] at e0; norm_num at e0
  · have hs' : s ^ 2 = 3 / 4 := by linarith
    have hc' : c ^ 2 = 1 / 4 := by linarith
    rw [hs', hc'] at e1
    rcases e1 with (e1 | e1) | e1
    · subst e1; norm_num at hc'
    · norm_num at e1
    · norm_num at e1
  · have hc' : c ^ 2 = 3 / 4 := by linarith
    have hs' : s ^ 2 = 1 / 4 := by linarith
    rw [hs', hc'] at e1
    rcases e1 with (e1 | e1) | e1
    · subst e1; norm_num at hc'
    · norm_num at e1
    · norm_num at e1

/-- The transformed magnified trefoil in the variables `r = halfRadius ε t`, `b = sin (t/2)` and
the value `w` of the chord: it stays continuous where `r = 0`. -/
def blowUp (r b : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(r * b * w 0 - b ^ 2 * nsq w) / (r ^ 2 - 2 * r * b * w 0 + b ^ 2 * nsq w),
    r * b * w 1 / (r ^ 2 - 2 * r * b * w 0 + b ^ 2 * nsq w),
    r * b * w 2 / (r ^ 2 - 2 * r * b * w 0 + b ^ 2 * nsq w)]

theorem blowUp_zero {b : ℝ} {w : EuclideanSpace ℝ (Fin 3)} (hb : b ≠ 0) (hw : nsq w ≠ 0) :
    blowUp 0 b w = !₂[-1, 0, 0] := by
  ext i
  fin_cases i <;> simp [blowUp]
  field_simp

theorem continuousAt_blowUp {α : Type*} [TopologicalSpace α] {r b : α → ℝ}
    {w : α → EuclideanSpace ℝ (Fin 3)} {a : α} (hr : ContinuousAt r a) (hb : ContinuousAt b a)
    (hw : ContinuousAt w a)
    (h : r a ^ 2 - 2 * r a * b a * w a 0 + b a ^ 2 * nsq (w a) ≠ 0) :
    ContinuousAt (fun x => blowUp (r x) (b x) (w x)) a := by
  have hwi : ∀ i : Fin 3, ContinuousAt (fun x => w x i) a := fun i =>
    (PiLp.continuous_apply 2 _ i).continuousAt.comp hw
  have hn : ContinuousAt (fun x => nsq (w x)) a := continuous_nsq.continuousAt.comp hw
  have hd : ContinuousAt
      (fun x => r x ^ 2 - 2 * r x * b x * w x 0 + b x ^ 2 * nsq (w x)) a :=
    ((hr.pow 2).sub (((continuousAt_const.mul hr).mul hb).mul (hwi 0))).add ((hb.pow 2).mul hn)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.comp'
    (continuousAt_pi.2 fun i => ?_)
  fin_cases i
  · exact (((hr.mul hb).mul (hwi 0)).sub ((hb.pow 2).mul hn)).div hd h
  · exact ((hr.mul hb).mul (hwi 1)).div hd h
  · exact ((hr.mul hb).mul (hwi 2)).div hd h

open Classical in
/-- The direction of `(cos (t/2), ε sin (t/2))`, arbitrary when this is zero. -/
def direction (ε t : ℝ) : ℝ × ℝ :=
  if halfRadius ε t = 0 then (1, 0)
  else (Real.cos (t / 2) / halfRadius ε t, ε * Real.sin (t / 2) / halfRadius ε t)

theorem direction_sq (ε t : ℝ) : (direction ε t).1 ^ 2 + (direction ε t).2 ^ 2 = 1 := by
  unfold direction
  split_ifs with h
  · norm_num
  · simp only [div_pow]
    rw [← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h)]
    rw [halfRadius, Real.sq_sqrt (by positivity)]
    ring

/-- The family that shrinks the knotted part: for `ε > 0` the trefoil magnified by `1/ε` and
transformed, for `ε = 0` the limit circle. -/
def collapse (ε t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  blowUp (halfRadius ε t) (Real.sin (t / 2)) (chord (direction ε t).1 (direction ε t).2)

theorem collapse_of_pos {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    collapse ε t = sct 1 (ε⁻¹ • movedTrefoil (slowDown ε t)) := by
  obtain ⟨hc, hs⟩ := slowDown_half hε t
  have hr := (halfRadius_pos hε t).ne'
  rw [show slowDown ε t = 2 * (slowDown ε t / 2) by ring, movedTrefoil_two_mul, hc, hs, smul_smul,
    show ε⁻¹ * (ε * Real.sin (t / 2) / halfRadius ε t) =
      Real.sin (t / 2) / halfRadius ε t by field_simp]
  rw [collapse, direction, if_neg hr]
  generalize chord _ _ = w
  have hd : den 1 ((Real.sin (t / 2) / halfRadius ε t) • w) =
      (halfRadius ε t ^ 2 - 2 * halfRadius ε t * Real.sin (t / 2) * w 0 +
        Real.sin (t / 2) ^ 2 * nsq w) / halfRadius ε t ^ 2 := by
    simp [den, nsq]
    field_simp
  ext i
  fin_cases i <;> simp [blowUp, sct, hd] <;> simp [nsq] <;> field_simp

/-- The denominator of the family is positive over `[0, 1]`. -/
theorem collapse_den_pos {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    0 < halfRadius ε t ^ 2 -
      2 * halfRadius ε t * Real.sin (t / 2) *
        chord (direction ε t).1 (direction ε t).2 0 +
      Real.sin (t / 2) ^ 2 * nsq (chord (direction ε t).1 (direction ε t).2) := by
  have hn := nsq_chord_pos (direction_sq ε t)
  rcases eq_or_ne (halfRadius ε t) 0 with h | h
  · have : Real.sin (t / 2) ^ 2 = 1 := by
      have h1 := (Real.sqrt_eq_zero (by positivity)).1 h
      nlinarith [Real.sin_sq_add_cos_sq (t / 2), mul_nonneg (sq_nonneg ε)
        (sq_nonneg (Real.sin (t / 2)))]
    rw [h, this]
    linarith
  · have hw : Real.sin (t / 2) * chord (direction ε t).1 (direction ε t).2 0 ≤ 0 := by
      rcases hε.eq_or_lt with rfl | hpos
      · simp [direction, h, chord]
      · have h0 := movedTrefoil_zero_nonpos (slowDown ε t)
        obtain ⟨hc, hs⟩ := slowDown_half hpos t
        rw [show slowDown ε t = 2 * (slowDown ε t / 2) by ring, movedTrefoil_two_mul, hc, hs] at h0
        simp only [direction, if_neg h]
        simp only [PiLp.smul_apply, smul_eq_mul] at h0
        rw [div_mul_eq_mul_div, div_le_iff₀ (halfRadius_pos hpos t), zero_mul, mul_assoc] at h0
        exact nonpos_of_mul_nonpos_right h0 hpos
    have hr : 0 ≤ halfRadius ε t := Real.sqrt_nonneg _
    have h2 : 0 < halfRadius ε t ^ 2 := by positivity
    nlinarith [mul_nonneg hr (neg_nonneg.2 hw),
      mul_nonneg (sq_nonneg (Real.sin (t / 2))) hn.le]

theorem continuous_halfRadius : Continuous fun p : ℝ × ℝ => halfRadius p.1 p.2 := by
  unfold halfRadius
  fun_prop

/-- The family is continuous down to `ε = 0`: where the direction is lost the value does not
depend on it. -/
theorem continuousOn_collapse :
    ContinuousOn (fun p : ℝ × ℝ => collapse p.1 p.2) (Icc 0 1 ×ˢ univ) := by
  rintro ⟨ε, t⟩ ⟨hε, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hb : Continuous fun p : ℝ × ℝ => Real.sin (p.2 / 2) := by fun_prop
  rcases eq_or_ne (halfRadius ε t) 0 with h | h
  · have h1 : Real.sin (t / 2) ≠ 0 := by
      intro h1
      have h2 := (Real.sqrt_eq_zero (by positivity)).1 h
      nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
    let K : Set (ℝ × ℝ) := {σ | σ.1 ^ 2 + σ.2 ^ 2 = 1}
    have hK : IsCompact K := by
      refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        (isClosed_eq (by fun_prop) continuous_const)
        (fun σ hσ => (?_ : σ ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
      simp only [K, mem_ofPred_eq] at hσ
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    intro U hU
    have hval : collapse ε t = !₂[-1, 0, 0] := by
      rw [collapse, h, blowUp_zero h1 (nsq_chord_pos (direction_sq ε t)).ne']
    change U ∈ 𝓝 (collapse ε t) at hU
    rw [hval] at hU
    have key : ∀ σ ∈ K, ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((ε, t), σ),
        blowUp (halfRadius z.1.1 z.1.2) (Real.sin (z.1.2 / 2)) (chord z.2.1 z.2.2) ∈ U := by
      intro σ hσ
      have hn := nsq_chord_pos (show σ.1 ^ 2 + σ.2 ^ 2 = 1 from hσ)
      refine (continuousAt_blowUp (continuous_halfRadius.comp continuous_fst).continuousAt
        (hb.comp continuous_fst).continuousAt
        (continuous_chord.comp continuous_snd).continuousAt ?_).preimage_mem_nhds ?_
      · simp only [comp_apply, h]
        simpa using mul_ne_zero (pow_ne_zero 2 h1) hn.ne'
      · simpa [h, blowUp_zero h1 hn.ne'] using hU
    let P : ℝ × ℝ → ℝ × ℝ → Prop := fun p σ =>
      blowUp (halfRadius p.1 p.2) (Real.sin (p.2 / 2)) (chord σ.1 σ.2) ∈ U
    have key' : ∀ᶠ p in 𝓝 (ε, t), ∀ σ ∈ K, P p σ :=
      hK.eventually_forall_of_forall_eventually (P := P) key
    rw [Filter.mem_map]
    refine mem_of_superset key' fun p hp => ?_
    exact hp (direction p.1 p.2) (direction_sq p.1 p.2)
  · have hd : ContinuousAt (fun p : ℝ × ℝ => direction p.1 p.2) (ε, t) := by
      refine ContinuousAt.congr (f := fun p : ℝ × ℝ =>
        (Real.cos (p.2 / 2) / halfRadius p.1 p.2,
          p.1 * Real.sin (p.2 / 2) / halfRadius p.1 p.2)) ?_ ?_
      · have hc : Continuous fun p : ℝ × ℝ => Real.cos (p.2 / 2) := by fun_prop
        have hs : Continuous fun p : ℝ × ℝ => p.1 * Real.sin (p.2 / 2) := continuous_fst.mul hb
        have hr : ContinuousAt (fun p : ℝ × ℝ => halfRadius p.1 p.2) (ε, t) :=
          continuous_halfRadius.continuousAt
        exact (hc.continuousAt.div hr h).prodMk (hs.continuousAt.div hr h)
      · filter_upwards [continuous_halfRadius.continuousAt.eventually_ne h] with p hp
        simp [direction, hp]
    have hw : ContinuousAt (fun p : ℝ × ℝ => chord (direction p.1 p.2).1 (direction p.1 p.2).2)
        (ε, t) :=
      ContinuousAt.comp' (g := fun σ : ℝ × ℝ => chord σ.1 σ.2)
        continuous_chord.continuousAt hd
    exact continuousAt_blowUp (r := fun p : ℝ × ℝ => halfRadius p.1 p.2)
      (b := fun p : ℝ × ℝ => Real.sin (p.2 / 2))
      (w := fun p : ℝ × ℝ => chord (direction p.1 p.2).1 (direction p.1 p.2).2)
      continuous_halfRadius.continuousAt hb.continuousAt hw (collapse_den_pos hε.1 t).ne'

/-! ### The limit circle -/

/-- The circle with centre `(c, 0, 0)` and axes `(u, 0, 0)` and `(0, v, w)`. -/
def ellipse (c u v w : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[c + u * Real.cos t, v * Real.sin t, w * Real.sin t]

theorem isEmbeddedLoop_ellipse {c u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    IsEmbeddedLoop (ellipse c u v w) := by
  have hd : ∀ t, HasDerivAt (ellipse c u v w)
      (!₂[u * -Real.sin t, v * Real.cos t, w * Real.cos t] : EuclideanSpace ℝ (Fin 3)) t := by
    intro t
    rw [hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact ((Real.hasDerivAt_cos t).const_mul u).const_add c
    · exact (Real.hasDerivAt_sin t).const_mul v
    · exact (Real.hasDerivAt_sin t).const_mul w
  refine ⟨?_, fun t => by simp [ellipse], fun t h => ?_, fun s t h => ?_⟩
  · rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_const.add (contDiff_const.mul Real.contDiff_cos)
    · exact contDiff_const.mul Real.contDiff_sin
    · exact contDiff_const.mul Real.contDiff_sin
  · rw [(hd t).deriv] at h
    have h0 : u * -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : v * Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 1
    simp [hu, hv] at h0 h1
    have := Real.sin_sq_add_cos_sq t
    simp [h0, h1] at this
  · have h0 : c + u * Real.cos s = c + u * Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : v * Real.sin s = v * Real.sin t := congrFun (congrArg WithLp.ofLp h) 1
    exact exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ hu (add_left_cancel h0))
      (mul_left_cancel₀ hv h1)

/-- The slope of the limit circle. -/
def κ₀ : ℝ := Real.sqrt 180

theorem κ₀_pos : 0 < κ₀ := Real.sqrt_pos.2 (by norm_num)

theorem collapse_zero :
    collapse 0 = ellipse (-1 / 2) (1 / 2) (6 / κ₀) (3 / κ₀) ∘ slowDown κ₀ := by
  funext t
  obtain ⟨hc, hs⟩ := slowDown_half κ₀_pos t
  have hR := halfRadius_pos κ₀_pos t
  have hκ : κ₀ ^ 2 = 180 := Real.sq_sqrt (by norm_num)
  have hR2 : halfRadius κ₀ t ^ 2 = Real.cos (t / 2) ^ 2 + 180 * Real.sin (t / 2) ^ 2 := by
    rw [halfRadius, Real.sq_sqrt (by positivity), hκ]
  have hRne : Real.cos (t / 2) ^ 2 + 180 * Real.sin (t / 2) ^ 2 ≠ 0 := by
    rw [← hR2]
    positivity
  have hr0 : halfRadius 0 t = |Real.cos (t / 2)| := by simp [halfRadius, Real.sqrt_sq_eq_abs]
  have e1 : Real.cos (slowDown κ₀ t) =
      (Real.cos (t / 2) ^ 2 - 180 * Real.sin (t / 2) ^ 2) /
        (Real.cos (t / 2) ^ 2 + 180 * Real.sin (t / 2) ^ 2) := by
    rw [show slowDown κ₀ t = 2 * (slowDown κ₀ t / 2) by ring, Real.cos_two_mul', hc, hs, div_pow,
      div_pow, ← sub_div, mul_pow, hκ, hR2]
  have e2 : Real.sin (slowDown κ₀ t) = κ₀ * (2 * Real.sin (t / 2) * Real.cos (t / 2)) /
      (Real.cos (t / 2) ^ 2 + 180 * Real.sin (t / 2) ^ 2) := by
    rw [show slowDown κ₀ t = 2 * (slowDown κ₀ t / 2) by ring, Real.sin_two_mul, hc, hs, ← hR2]
    field_simp
  have hκne := κ₀_pos.ne'
  rcases eq_or_ne (Real.cos (t / 2)) 0 with h | h
  · have hb : Real.sin (t / 2) ≠ 0 := fun hb => by
      simpa [h, hb] using Real.sin_sq_add_cos_sq (t / 2)
    rw [collapse, hr0, h, abs_zero, blowUp_zero hb (nsq_chord_pos (direction_sq 0 t)).ne']
    ext i
    fin_cases i <;> simp [ellipse, e1, e2, h, hb]
    field_simp
    norm_num
  · have hdir : direction 0 t = (Real.cos (t / 2) / |Real.cos (t / 2)|, 0) := by
      simp [direction, hr0, h]
    rw [collapse, hdir, hr0]
    ext i
    rcases abs_cases (Real.cos (t / 2)) with ⟨ha, -⟩ | ⟨ha, -⟩ <;>
      fin_cases i <;> simp [blowUp, chord, nsq, ellipse, e1, e2, ha, h] <;> norm_num <;>
      field_simp <;> ring

/-! ### The family -/

theorem joined_translate : Joined trefoilCurve movedTrefoil := by
  refine ⟨fun u t => trefoilCurve t - u • trefoilCurve 0, ?_,
    fun u _ => isEmbeddedLoop_trefoilCurve.sub_const _, by simp, by funext t; simp [movedTrefoil]⟩
  exact ((contDiff_trefoilCurve.continuous.comp continuous_snd).sub
    (continuous_fst.smul continuous_const)).continuousOn

theorem joined_sct : Joined movedTrefoil fun t => sct 1 (movedTrefoil t) := by
  refine ⟨fun u t => sct u (movedTrefoil t), ?_, fun u hu => isEmbeddedLoop_movedTrefoil.sct
    fun t => (zero_lt_one.trans_le (one_le_den hu.1 (movedTrefoil_zero_nonpos t))).ne', ?_, rfl⟩
  · intro p hp
    exact (ContinuousAt.comp (g := fun q : ℝ × EuclideanSpace ℝ (Fin 3) => sct q.1 q.2)
      (f := fun q : ℝ × ℝ => (q.1, movedTrefoil q.2))
      (continuousAt_sct (p := (p.1, movedTrefoil p.2))
        (zero_lt_one.trans_le (one_le_den hp.1.1 (movedTrefoil_zero_nonpos p.2))).ne')
      (continuous_fst.prodMk
        (isEmbeddedLoop_movedTrefoil.1.continuous.comp continuous_snd)).continuousAt
      ).continuousWithinAt
  · funext t
    ext i
    fin_cases i <;> simp [sct, den]

theorem joined_collapse : Joined (collapse 0) fun t => sct 1 (movedTrefoil t) := by
  refine ⟨collapse, continuousOn_collapse, fun ε hε => ?_, rfl,
    funext fun t => by simp [collapse_of_pos one_pos, slowDown_one]⟩
  rcases hε.1.eq_or_lt with rfl | hpos
  · rw [collapse_zero]
    exact (isEmbeddedLoop_ellipse (by norm_num)
      (div_ne_zero (by norm_num) κ₀_pos.ne')).slowDown κ₀_pos
  · rw [show collapse ε = fun t => sct 1 (ε⁻¹ • movedTrefoil (slowDown ε t)) from
      funext (collapse_of_pos hpos)]
    refine ((isEmbeddedLoop_movedTrefoil.slowDown hpos).const_smul (inv_ne_zero hpos.ne')).sct
      fun t => (zero_lt_one.trans_le (one_le_den zero_le_one ?_)).ne'
    simpa using mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hpos.le)
      (movedTrefoil_zero_nonpos (slowDown ε t))

theorem joined_circle : Joined (collapse 0) unknotCurve := by
  have hk : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - u) * κ₀ + u := fun u hu => by
    rcases hu.1.eq_or_lt with rfl | h
    · simpa using κ₀_pos
    · have := mul_nonneg (show 0 ≤ 1 - u by linarith [hu.2]) κ₀_pos.le
      linarith
  refine ⟨fun u t => ellipse ((1 - u) * (-1 / 2)) ((1 - u) * (1 / 2) + u)
    ((1 - u) * (6 / κ₀) + u) ((1 - u) * (3 / κ₀)) (slowDown ((1 - u) * κ₀ + u) t),
    ?_, fun u hu => ?_, ?_, ?_⟩
  · intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    have hψ : ContinuousAt (fun q : ℝ × ℝ => slowDown ((1 - q.1) * κ₀ + q.1) q.2) p :=
      ContinuousAt.comp' (g := fun q : ℝ × ℝ => slowDown q.1 q.2)
        (f := fun q : ℝ × ℝ => ((1 - q.1) * κ₀ + q.1, q.2))
        (continuousAt_slowDown (p := ((1 - p.1) * κ₀ + p.1, p.2)) (hk p.1 hp.1))
        (Continuous.continuousAt (by fun_prop))
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.comp'
      (continuousAt_pi.2 fun i => ?_)
    fin_cases i
    · exact (Continuous.continuousAt (by fun_prop)).add
        ((Continuous.continuousAt (by fun_prop)).mul (Real.continuous_cos.continuousAt.comp hψ))
    · exact (Continuous.continuousAt (by fun_prop)).mul
        (Real.continuous_sin.continuousAt.comp hψ)
    · exact (Continuous.continuousAt (by fun_prop)).mul
        (Real.continuous_sin.continuousAt.comp hψ)
  · refine (isEmbeddedLoop_ellipse ?_ ?_).slowDown (hk u hu)
    · linarith [hu.1, hu.2]
    · rcases hu.1.eq_or_lt with rfl | h
      · simpa using κ₀_pos.ne'
      · have := mul_nonneg (show 0 ≤ 1 - u by linarith [hu.2])
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 6) κ₀_pos.le)
        linarith
  · funext t
    simp [collapse_zero, neg_div]
  · funext t
    simp [slowDown_one, ellipse, unknotCurve]

end ShrinkingTrefoil

open ShrinkingTrefoil

/-- Smooth embedded closed curves, jointly continuous in the parameter and the point, can join
the trefoil curve to the plane circle. -/
theorem exists_continuous_family_trefoilCurve_unknotCurve :
    ∃ f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3), Continuous (fun p : ℝ × ℝ => f p.1 p.2) ∧
      (∀ u, ContDiff ℝ ∞ (f u) ∧ Function.Periodic (f u) (2 * π) ∧ (∀ t, deriv (f u) t ≠ 0) ∧
        ∀ s t, f u s = f u t → ∃ k : ℤ, s - t = k * (2 * π)) ∧
      f 0 = trefoilCurve ∧ f 1 = unknotCurve := by
  obtain ⟨f, hf, hl, h0, h1⟩ :=
    ((joined_translate.trans joined_sct).trans joined_collapse.symm).trans joined_circle
  refine ⟨fun u => f (projIcc (0 : ℝ) 1 zero_le_one u), ?_,
    fun u => hl _ (projIcc (0 : ℝ) 1 zero_le_one u).2, by simpa [projIcc_left] using h0,
    by simpa [projIcc_right] using h1⟩
  exact hf.comp_continuous (f := fun p : ℝ × ℝ => ((projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ), p.2))
    (((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk continuous_snd)
    fun p => ⟨(projIcc (0 : ℝ) 1 zero_le_one p.1).2, mem_univ _⟩

end Knot

end
