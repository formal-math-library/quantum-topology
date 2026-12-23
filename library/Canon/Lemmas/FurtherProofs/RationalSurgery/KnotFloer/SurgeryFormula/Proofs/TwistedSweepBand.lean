/-
The band that sweeps from one window to the next along the first curve.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandLens
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TorusCharts
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSmallProfile
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSweep

/-!
# The sweep band

The translates of the first curve, taken at the angles of the sweep, are points of the surface:
over a window they are in the band of the meridian and between the windows, where the sweep is
pushed, in the gap about the longitude.  If the angle of the band has positive derivative in the
level they form a band of their own, positive along its core.

## Main definitions

* `KnotFloer.SurgeryFormula.sweepPoint`: the coordinates.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.sweepPoint_cases`: over a window or in the gap.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_sweepBand`: the band.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand IsPositiveAt bandDeriv signedArea_map)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The translate by `p.1` of the first curve at the angle of the sweep from the window `v`. -/
def sweepPoint (a₀ δ₀ : ℝ) (σ : ℝ × ℝ → ℝ) (q : ℕ) (n : ℤ) (ε b : ℝ) (v : ℤ) (c e : ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  (sweepAngle δ₀ (a₀ + v * (2 * π)) c e p,
    turnLoop a₀ δ₀ σ q n ε (b + p.1) (sweepAngle δ₀ (a₀ + v * (2 * π)) c e p))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

/-- The angle of a level depends smoothly on the level and the height. -/
theorem contDiff_transitionAngle (W : IsTubeFrame T φT ι F a₀ δ₀ σ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => transitionAngle σ p.1 p.2 := by
  have hw := (contDiff_heightCutoff (13 / 16) (7 / 8)).comp
    (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => clampedHeight p.2 :=
    contDiff_snd.mul ((contDiff_heightCutoff (7 / 8) (15 / 16)).comp contDiff_snd)
  exact (hw.mul (W.contDiff_angle.comp (contDiff_fst.prodMk hc))).add
    ((contDiff_const.sub hw).mul contDiff_fst)

/-- The angle of a level has positive derivative in the level if that of the band has. -/
theorem exists_hasDerivAt_transitionAngle (W : IsTubeFrame T φT ι F a₀ δ₀ σ)
    (hσ : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < fderiv ℝ σ p (1, 0)) (s θ : ℝ) :
    ∃ d > 0, HasDerivAt (fun x => transitionAngle σ x θ) d s := by
  set z : ℝ × ℝ := (s, clampedHeight θ)
  have hp := hσ z (abs_clampedHeight_lt θ)
  obtain ⟨hw0, hw1⟩ := heightCutoff_mem (13 / 16) (7 / 8) θ
  set w := heightCutoff (13 / 16) (7 / 8) θ
  refine ⟨w * fderiv ℝ σ z (1, 0) + (1 - w) * 1, ?_, ?_⟩
  · rcases hw0.eq_or_lt with e | e
    · simp [← e]
    · nlinarith [mul_pos e hp]
  · have h := ((W.contDiff_angle.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt s
      (f := fun x => (x, clampedHeight θ)) ((hasDerivAt_id s).prodMk (hasDerivAt_const s _)))
    exact (h.const_mul w).add ((hasDerivAt_id s).const_mul (1 - w))

/-- The angle of a level one period higher is one period higher. -/
theorem transitionAngle_add_int_mul (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (s θ : ℝ) (l : ℤ) :
    transitionAngle σ (s + l * (2 * π)) θ = transitionAngle σ s θ + l * (2 * π) := by
  simp only [transitionAngle, angleStrands, angle_add_int_mul W]
  ring

/-- The slope function at an angle is the angle of the strand of its window. -/
theorem turnLoop_eq (a₀ δ₀ : ℝ) (σ : ℝ × ℝ → ℝ) (q : ℕ) (n : ℤ) (ε b x : ℝ) :
    turnLoop a₀ δ₀ σ q n ε b x =
      transitionAngle σ
        (b + turnLevel q n ε (n * windowIndex a₀ x)
          (-(x - a₀ - windowIndex a₀ x * (2 * π)) / δ₀))
        (-(x - a₀ - windowIndex a₀ x * (2 * π)) / δ₀) :=
  rfl

/-- Slots one period higher give the slope function one period higher. -/
theorem turnLoop_add_int_mul (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (b x : ℝ) (l : ℤ) :
    turnLoop a₀ δ₀ σ q n ε (b + l * (2 * π)) x =
      turnLoop a₀ δ₀ σ q n ε b x + l * (2 * π) := by
  rw [turnLoop_eq, turnLoop_eq, add_right_comm b, transitionAngle_add_int_mul W]

/-- Between the windows the slope function is the slot. -/
theorem turnLoop_between (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (b : ℝ) {v : ℤ} {x : ℝ}
    (h₁ : a₀ + v * (2 * π) + δ₀ * (7 / 8) ≤ x)
    (h₂ : x ≤ a₀ + v * (2 * π) + 2 * π - δ₀ * (7 / 8)) :
    turnLoop a₀ δ₀ σ q n ε b x = b + slotLevel q ε (n * v) := by
  have hπ := Real.pi_gt_three
  have hδ := W.pos
  rcases lt_or_ge (x - a₀ - v * (2 * π)) π with h | h
  · rw [turnLoop_eq, windowIndex_eq_iff.2 ⟨by nlinarith, h⟩]
    have hθ : -(x - a₀ - v * (2 * π)) / δ₀ ≤ -(7 / 8) := (div_le_iff₀ hδ).2 (by linarith)
    rw [transitionAngle_of_le σ _ (le_abs.2 (Or.inr (by linarith))),
      turnLevel_of_le (by linarith)]
  · rw [turnLoop_eq, (windowIndex_eq_iff (i := v + 1)).2
      ⟨by push_cast; linarith, by push_cast; nlinarith⟩]
    have hθ : 7 / 8 ≤ -(x - a₀ - ((v + 1 : ℤ) : ℝ) * (2 * π)) / δ₀ :=
      (le_div_iff₀ hδ).2 (by push_cast; linarith)
    rw [transitionAngle_of_le σ _ (le_abs.2 (Or.inl hθ)), turnLevel_of_ge (by linarith),
      show n * (v + 1) - n = n * v by ring]

/-- The slope function depends smoothly on the slots and the angle. -/
theorem contDiff_turnLoop (W : IsTubeFrame T φT ι F a₀ δ₀ σ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => turnLoop a₀ δ₀ σ q n ε p.1 p.2 := by
  have hπ := Real.pi_gt_three
  have hδ := W.pos
  have hδ1 := W.le_one
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  set i := windowIndex a₀ p.2
  have hI := windowIndex_eq_iff.1 (rfl : windowIndex a₀ p.2 = i)
  set f : ℝ × ℝ → ℝ := fun z => transitionAngle σ
    (z.1 + turnLevel q n ε (n * i) (-(z.2 - a₀ - i * (2 * π)) / δ₀))
    (-(z.2 - a₀ - i * (2 * π)) / δ₀)
  have hθ : ContDiff ℝ ∞ fun z : ℝ × ℝ => -(z.2 - a₀ - i * (2 * π)) / δ₀ := by fun_prop
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_transitionAngle W).comp ((contDiff_fst.add (contDiff_turnLevel.comp hθ)).prodMk hθ)
  refine hf.contDiffAt.congr_of_eventuallyEq ?_
  have hnear : {z : ℝ × ℝ | z.2 - a₀ - i * (2 * π) ∈ Ioo (-π - 1) π} ∈ 𝓝 p :=
    (isOpen_Ioo.preimage (by fun_prop)).mem_nhds
      (show p.2 - a₀ - i * (2 * π) ∈ Ioo (-π - 1) π from ⟨by linarith [hI.1], hI.2⟩)
  filter_upwards [hnear] with z hz
  rcases le_or_gt (-π) (z.2 - a₀ - i * (2 * π)) with h | h
  · rw [turnLoop_eq, windowIndex_eq_iff.2 ⟨h, hz.2⟩]
  · have e := turnLoop_between (q := q) (n := n) (ε := ε) W z.1 (v := i - 1) (x := z.2)
      (by push_cast; nlinarith [hz.1]) (by push_cast; nlinarith)
    have hθ : 7 / 8 ≤ -(z.2 - a₀ - i * (2 * π)) / δ₀ := (le_div_iff₀ hδ).2 (by nlinarith)
    rw [e]
    simp only [f, transitionAngle_of_le σ _ (le_abs.2 (Or.inl hθ))]
    rw [turnLevel_of_ge (by linarith), show n * i - n = n * (i - 1) by ring]

/-- The slope function increases with the slots, with positive derivative if the band's has. -/
theorem exists_hasDerivAt_turnLoop (W : IsTubeFrame T φT ι F a₀ δ₀ σ)
    (hσ : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < fderiv ℝ σ p (1, 0)) (b x : ℝ) :
    ∃ d > 0, HasDerivAt (fun b' => turnLoop a₀ δ₀ σ q n ε b' x) d b := by
  set θ := -(x - a₀ - windowIndex a₀ x * (2 * π)) / δ₀
  set o := turnLevel q n ε (n * windowIndex a₀ x) θ
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_transitionAngle W hσ (b + o) θ
  exact ⟨d, hd, h.comp_add_const b o⟩

/-- The coordinates of the band of the meridian have the derivative of its angle and its height. -/
theorem hasFDerivAt_meridian (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (z : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ => (a₀ - δ₀ * w.2, σ w))
      (((-δ₀) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ σ z)) z := by
  refine HasFDerivAt.prodMk ?_ (W.contDiff_angle.differentiable (by simp) z).hasFDerivAt
  exact (((hasFDerivAt_snd (p := z)).const_mul δ₀).const_sub a₀).congr_fderiv
    (by ext <;> simp)

/-- The band of the meridian reads through its angle and its height. -/
theorem isCoordinatesAt_meridian (W : IsTubeFrame T φT ι F a₀ δ₀ σ)
    (hσ : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < fderiv ℝ σ p (1, 0)) {s θ : ℝ} (hθ : |θ| < 1) (k l : ℤ)
    {x : ℝ × ℝ} (hx : x = (a₀ - δ₀ * θ, σ (s, θ)) + ((k : ℝ) * (2 * π), (l : ℝ) * (2 * π))) :
    IsCoordinatesAt T ι (F.band F.μ) (fun w : ℝ × ℝ => (a₀ - δ₀ * w.2, σ w)) (s, θ) x := by
  refine ⟨F.isBand F.μ, hθ, (contDiff_const.sub (contDiff_const.mul contDiff_snd)).prodMk
    W.contDiff_angle, fun x y hxy => ?_, fun w hw => W.level_band w hw, k, l, hx⟩
  rw [(hasFDerivAt_meridian W _).fderiv] at hxy
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
  have h1' : -δ₀ * x.2 = -δ₀ * y.2 := h1
  have e2 : x.2 = y.2 := mul_left_cancel₀ (neg_ne_zero.2 W.pos.ne') h1'
  have h3 : fderiv ℝ σ (s, θ) (x - y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact h2
  rw [show x - y = (x.1 - y.1) • ((1 : ℝ), (0 : ℝ)) by ext <;> simp [e2], map_smul,
    smul_eq_mul, mul_eq_zero] at h3
  exact Prod.ext (sub_eq_zero.1 (h3.resolve_right (hσ _ hθ).ne')) e2

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) {e : ℝ} {v : ℤ}
  (he : 0 < e) (hce : -c / 2 + e < π)

include D he hce

/-- The coordinates of the sweep are smooth. -/
theorem contDiff_sweepPoint : ContDiff ℝ ∞ (sweepPoint a₀ δ₀ σ q n ε b v c e) := by
  have W := D.first.frame
  have hXs := (sweepAngle_spec (x₁ := a₀ + v * (2 * π)) W.pos W.le_one D.neg.le he hce).1
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (b + p.1, sweepAngle δ₀ (a₀ + v * (2 * π)) c e p) :=
    (contDiff_const.add contDiff_fst).prodMk hXs
  have h2 := (contDiff_turnLoop (q := q) (n := n) (ε := ε) W).comp h1
  unfold sweepPoint
  exact hXs.prodMk h2

variable (he' : b + ε * q + e ≤ F.s₀ + η)

include he'

/-- **The points of the sweep** are over the band or in the gap about the longitude. -/
theorem sweepPoint_cases (p : ℝ × ℝ) :
    (∃ (i : ℤ) (θ : ℝ), |θ| ≤ 7 / 8 ∧
        (sweepPoint a₀ δ₀ σ q n ε b v c e p).1 = a₀ + i * (2 * π) - δ₀ * θ) ∨
      ∃ (l : ℤ) (c' : ℝ), |c' - F.s₀| < η ∧
        (sweepPoint a₀ δ₀ σ q n ε b v c e p).2 = c' + l * (2 * π) := by
  have W := D.first.frame
  have hδ := W.pos
  have hδ1 := W.le_one
  have hπ := Real.pi_gt_three
  set x₁ := a₀ + v * (2 * π) with hx₁
  set X := sweepAngle δ₀ x₁ c e p
  have hX : X ∈ Ioo (x₁ - 3 / 16 * δ₀) (x₁ + 2 * π - 3 / 16 * δ₀) :=
    sweepAngle_mem hδ hδ1 D.neg.le he hce p
  rcases lt_or_ge X (x₁ + δ₀ * (7 / 8)) with h₁ | h₁
  · refine Or.inl ⟨v, -(X - x₁) / δ₀, ?_, ?_⟩
    · rw [abs_div, abs_neg, abs_of_pos hδ, div_le_iff₀ hδ, abs_le]
      constructor <;> linarith [hX.1]
    · show X = _
      rw [mul_div_cancel₀ _ hδ.ne', hx₁]
      ring
  rcases lt_or_ge (x₁ + 2 * π - δ₀ * (7 / 8)) X with h₂ | h₂
  · refine Or.inl ⟨v + 1, -(X - x₁ - 2 * π) / δ₀, ?_, ?_⟩
    · rw [abs_div, abs_neg, abs_of_pos hδ, div_le_iff₀ hδ, abs_le]
      constructor <;> linarith [hX.2]
    · show X = _
      rw [mul_div_cancel₀ _ hδ.ne', hx₁]
      push_cast
      ring
  refine Or.inr ?_
  have hY : (sweepPoint a₀ δ₀ σ q n ε b v c e p).2 = b + p.1 + slotLevel q ε (n * v) :=
    turnLoop_between W _ h₁ h₂
  obtain ⟨k, hk⟩ : ∃ k : ℤ, p.1 - k * (2 * π) ∈ Ioo (c - e) e := by
    refine (sweepBump_spec D.neg.le he hce).2.2.2.2 p.1 fun h0 => ?_
    have hs := (sweepSquash_spec.2.2.1 p.2).1
    have hXe : X = x₁ - δ₀ * sweepSquash p.2 := by simp [X, sweepAngle, h0]
    rw [hXe] at h₁
    nlinarith
  obtain ⟨m₁, m₂⟩ := slotLevel_mem D.first.strands.pos D.width_pos (n * v)
  refine ⟨n * v / q + k, b + (p.1 - k * (2 * π)) +
    (slotLevel q ε (n * v) - ((n * v / q : ℤ) : ℝ) * (2 * π)), abs_lt.2 ⟨?_, ?_⟩, ?_⟩
  · linarith [hk.1, D.radius_lt, mul_nonneg D.width_pos.le (Nat.cast_nonneg (α := ℝ) q), D.neg]
  · linarith [hk.2]
  · rw [hY]
    push_cast
    ring

variable (hσ : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < fderiv ℝ σ p (1, 0))

include hσ

omit he' in
/-- The coordinates of the sweep have invertible derivative. -/
theorem injective_fderiv_sweepPoint (z : ℝ × ℝ) :
    Injective (fderiv ℝ (sweepPoint a₀ δ₀ σ q n ε b v c e) z) := by
  have W := D.first.frame
  obtain ⟨hXs, -, hXt, -⟩ :=
    sweepAngle_spec (x₁ := a₀ + v * (2 * π)) W.pos W.le_one D.neg.le he hce
  set X := sweepAngle δ₀ (a₀ + v * (2 * π)) c e
  set f : ℝ × ℝ → ℝ := fun z => turnLoop a₀ δ₀ σ q n ε (b + z.1) z.2
  have hfs : ContDiff ℝ ∞ f :=
    (contDiff_turnLoop W).comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
  set LX := fderiv ℝ X z
  set Lf := fderiv ℝ f (z.1, X z)
  have hX := (hXs.differentiable (by simp) z).hasFDerivAt
  have hH : HasFDerivAt (fun w => (X w, f (w.1, X w)))
      (LX.prod (Lf.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod LX))) z :=
    hX.prodMk (HasFDerivAt.comp (g := f) z (hfs.differentiable (by simp) _).hasFDerivAt
      (hasFDerivAt_fst.prodMk hX))
  obtain ⟨d, hd, hdf⟩ :=
    exists_hasDerivAt_turnLoop (q := q) (n := n) (ε := ε) W hσ (b + z.1) (X z)
  have h10 : Lf (1, 0) = d := ((hfs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z.1
    (f := fun u => (u, X z)) ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).unique
      (hdf.comp_const_add b z.1)
  obtain ⟨d', hd', hdX⟩ := hXt z.1 z.2
  have h01 : LX (0, 1) = d' := (hX.comp_hasDerivAt z.2
    (f := fun τ => (z.1, τ)) ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).unique hdX
  intro x y hxy
  rw [show sweepPoint a₀ δ₀ σ q n ε b v c e = fun w => (X w, f (w.1, X w)) from rfl,
    hH.fderiv] at hxy
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
  have h1' : LX x = LX y := h1
  have h2' : Lf (x.1, LX x) = Lf (y.1, LX y) := h2
  have h3 : Lf ((x.1 - y.1) • ((1 : ℝ), (0 : ℝ))) = 0 := by
    rw [show (x.1 - y.1) • ((1 : ℝ), (0 : ℝ)) = (x.1, LX x) - (y.1, LX y) by
      ext <;> simp [h1'], map_sub, h2', sub_self]
  rw [map_smul, h10, smul_eq_mul, mul_eq_zero] at h3
  have e1 : x.1 = y.1 := sub_eq_zero.1 (h3.resolve_right hd.ne')
  have h4 : LX ((x.2 - y.2) • ((0 : ℝ), (1 : ℝ))) = 0 := by
    rw [show (x.2 - y.2) • ((0 : ℝ), (1 : ℝ)) = x - y by ext <;> simp [e1], map_sub, h1',
      sub_self]
  rw [map_smul, h01, smul_eq_mul, mul_eq_zero] at h4
  exact Prod.ext e1 (sub_eq_zero.1 (h4.resolve_right hd'.ne))

/-- Bands cover the points of the sweep. -/
theorem exists_sweepCover (z : ℝ × ℝ) :
    ∃ B R q₀, IsCoordinatesAt T ι B R q₀ (sweepPoint a₀ δ₀ σ q n ε b v c e z) := by
  have W := D.first.frame
  rcases D.sweepPoint_cases he hce he' (v := v) z with ⟨i, θ, hθ, hi⟩ | ⟨l, c', hc', hl⟩
  · obtain ⟨s, hs⟩ := exists_angle_eq W θ (sweepPoint a₀ δ₀ σ q n ε b v c e z).2
    refine ⟨_, _, (s, θ), isCoordinatesAt_meridian W hσ (hθ.trans_lt (by norm_num)) i 0
      (Prod.ext ?_ ?_)⟩
    · rw [hi]
      simp only [Prod.fst_add]
      ring
    · simp [hs]
  obtain ⟨η', P, hle, hP⟩ := D.first.gap.exists_band
  have hη' : 0 < η' := hP.pos
  set RB : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, F.s₀ + η' * z.2)
  set H := sweepPoint a₀ δ₀ σ q n ε b v c e z
  refine ⟨P, RB, (H.1, (c' - F.s₀) / η'), hP.isBand, ?_,
    contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd)),
    fun x y hxy => ?_, fun w hw => hP.level_parallel w hw, 0, l, Prod.ext ?_ ?_⟩
  · rw [abs_div, abs_of_pos hη', div_lt_one hη']
    exact hc'.trans_le hle
  · have hd : HasFDerivAt RB ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (η' • ContinuousLinearMap.snd ℝ ℝ ℝ)) (H.1, (c' - F.s₀) / η') :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul η').const_add F.s₀)
    rw [hd.fderiv] at hxy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
    exact Prod.ext h1 (mul_left_cancel₀ hη'.ne' h2)
  · simp [RB]
  · simp only [RB, Prod.snd_add]
    rw [mul_div_cancel₀ _ hη'.ne', hl]
    ring

omit he' in
/-- A band of the points of the sweep is positive on its core. -/
theorem isPositiveAt_sweepBand [RiemannSurface S] {G : ℝ × ℝ → S}
    (hG : ∀ p, ι (G p) = torusPoint T (sweepPoint a₀ δ₀ σ q n ε b v c e p).1
      (sweepPoint a₀ δ₀ σ q n ε b v c e p).2) : IsPositiveAt G 0 := by
  have W := D.first.frame
  have hδ := W.pos
  set x₁ := a₀ + v * (2 * π) with hx₁
  set X := sweepAngle δ₀ x₁ c e with hXd
  set H := sweepPoint a₀ δ₀ σ q n ε b v c e with hH
  obtain ⟨-, -, hXt, -⟩ := sweepAngle_spec (x₁ := x₁) hδ W.le_one D.neg.le he hce
  have hX0 : ∀ u, X (u, 0) = x₁ := fun u => by
    simp [hXd, sweepAngle, sweepSquash_spec.2.2.2.1,
      (sweepPush_spec W.le_one).2.2.2.1 0 (by norm_num)]
  set s₁ := b + slotLevel q ε (n * v) with hs₁
  have hH0 : H 0 = (a₀ - δ₀ * (0 : ℝ), σ (s₁, 0)) +
      (((v : ℤ) : ℝ) * (2 * π), ((0 : ℤ) : ℝ) * (2 * π)) := by
    have hw : windowIndex a₀ x₁ = v :=
      windowIndex_eq_iff.2 (by simp [hx₁, Real.pi_pos, Real.pi_pos.le])
    show (X (0, 0), turnLoop a₀ δ₀ σ q n ε (b + 0) (X (0, 0))) = _
    rw [hX0, turnLoop_eq, hw, hx₁]
    simp [transitionAngle, angleStrands_middle (show |(0 : ℝ)| ≤ 3 / 4 by norm_num),
      turnLevel_of_le (show (0 : ℝ) ≤ 5 / 8 by norm_num), W.angle_zero, s₁]
  have hHs : ContDiff ℝ ∞ H := D.contDiff_sweepPoint he hce
  obtain ⟨r, hr, hr0, hGr, hd⟩ := exists_factor_coordinates D.first.injective hHs hG
    (isCoordinatesAt_meridian W hσ (s := s₁) (θ := 0) (by simp) v 0 hH0)
  set L := fderiv ℝ r 0
  have hHd0 := (hHs.differentiable (by simp) 0).hasFDerivAt
  have hcol : HasDerivAt (fun u : ℝ => H (u, 0)) (fderiv ℝ H 0 (1, 0)) 0 :=
    hHd0.comp_hasDerivAt (f := fun u : ℝ => (u, (0 : ℝ))) 0
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have hX10 : (fderiv ℝ H 0 (1, 0)).1 = 0 :=
    ((hasFDerivAt_fst (p := H (0, 0))).comp_hasDerivAt (f := fun u : ℝ => H (u, 0)) (0 : ℝ)
      hcol).unique ((hasDerivAt_const (0 : ℝ) x₁).congr_of_eventuallyEq
        (Eventually.of_forall fun u => hX0 u))
  obtain ⟨du, hdu, hu⟩ :=
    exists_hasDerivAt_turnLoop (q := q) (n := n) (ε := ε) W hσ (b + 0) x₁
  have hY10 : (fderiv ℝ H 0 (1, 0)).2 = du :=
    ((hasFDerivAt_snd (p := H (0, 0))).comp_hasDerivAt (f := fun u : ℝ => H (u, 0)) (0 : ℝ)
      hcol).unique ((hu.comp_const_add b 0).congr_of_eventuallyEq (Eventually.of_forall fun u => by
        show turnLoop a₀ δ₀ σ q n ε (b + u) (X (u, 0)) = _
        rw [hX0]))
  obtain ⟨dt, hdt, ht⟩ := hXt 0 0
  have hX01 : (fderiv ℝ H 0 (0, 1)).1 = dt :=
    ((hasFDerivAt_fst (p := H (0, 0))).comp_hasDerivAt (f := fun τ : ℝ => H (0, τ)) (0 : ℝ)
      (hHd0.comp_hasDerivAt (f := fun τ : ℝ => ((0 : ℝ), τ)) 0
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))).unique ht
  have ev : ∀ w, fderiv ℝ H 0 w = (-δ₀ * (L w).2, fderiv ℝ σ (s₁, 0) (L w)) := fun w => by
    rw [← hd, (hasFDerivAt_meridian W (s₁, 0)).fderiv]
    rfl
  rw [ev] at hX10 hY10 hX01
  have e10 : (L (1, 0)).2 = 0 := by simpa [hδ.ne'] using hX10
  have p10 : 0 < (L (1, 0)).1 := by
    have h : fderiv ℝ σ (s₁, 0) (L (1, 0)) = du := hY10
    rw [show L (1, 0) = (L (1, 0)).1 • ((1 : ℝ), (0 : ℝ)) by ext <;> simp [e10], map_smul,
      smul_eq_mul] at h
    have := hσ (s₁, 0) (by simp)
    nlinarith
  have p01 : 0 < (L (0, 1)).2 := by
    have h : -δ₀ * (L (0, 1)).2 = dt := hX01
    nlinarith
  have hB : G (0, 0) = F.band F.μ (s₁, 0) :=
    hGr.self_of_nhds.trans (by rw [comp_apply, hr0])
  rw [IsPositiveAt, HS.bandArea, hB]
  have hcomp : fderiv ℝ (fun w => chartAt ℂ (F.band F.μ (s₁, 0)) (G w)) (0, 0) =
      (bandDeriv (F.band F.μ) (s₁, 0)).comp L := by
    refine HasFDerivAt.fderiv ((HasFDerivAt.comp (g := chartAt ℂ (F.band F.μ (s₁, 0)) ∘ F.band F.μ)
      (0 : ℝ × ℝ) (by rw [hr0]; exact (F.isBand F.μ).hasFDerivAt_bandDeriv (s₁, 0))
      (hr.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq ?_)
    filter_upwards [hGr] with w hw
    rw [hw]
    rfl
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, signedArea_map, e10]
  refine mul_pos ?_ (F.band_pos F.μ (s₁, 0) (by simp))
  nlinarith

/-- **The sweep band.**  The points of the sweep are on the surface, where they form a band that
is positive on its core. -/
theorem exists_sweepBand [RiemannSurface S] :
    ∃ G : ℝ × ℝ → S, IsBand G ∧ IsPositiveAt G 0 ∧
      ∀ p, ι (G p) = torusPoint T (sweepPoint a₀ δ₀ σ q n ε b v c e p).1
        (sweepPoint a₀ δ₀ σ q n ε b v c e p).2 := by
  have W := D.first.frame
  have hι := D.first.injective
  have hδ := W.pos
  have hδ1 := W.le_one
  set x₁ := a₀ + v * (2 * π) with hx₁
  set X := sweepAngle δ₀ x₁ c e with hXd
  set H := sweepPoint a₀ δ₀ σ q n ε b v c e with hH
  obtain ⟨hXs, hXp, hXt, -⟩ := sweepAngle_spec (x₁ := x₁) hδ hδ1 D.neg.le he hce
  have hHs : ContDiff ℝ ∞ H := D.contDiff_sweepPoint he hce
  choose B R Q hQ using D.exists_sweepCover (v := v) he hce he' hσ
  have hex : ∀ z, ∃ y, ι y = torusPoint T (H z).1 (H z).2 := fun z => by
    obtain ⟨k, l, hkl⟩ := (hQ z).period
    refine ⟨B z (Q z), ((hQ z).read _ (hQ z).mem).trans ?_⟩
    rw [hH, hkl]
    exact (torusPoint_eq_iff.2 ⟨⟨k, rfl⟩, l, rfl⟩).symm
  choose G hG using hex
  have hband : IsBand G := by
    refine isBand_of_coordinates hι hHs hG (fun s u => ⟨0, 1, ?_⟩) ?_
      (fun z _ => D.injective_fderiv_sweepPoint he hce hσ z) fun z => ⟨_, _, _, hQ z⟩
    · refine Prod.ext ?_ ?_
      · simpa [hH, sweepPoint] using hXp s u
      · have := turnLoop_add_int_mul (q := q) (n := n) (ε := ε) W (b + s) (X (s, u)) 1
        simpa [hH, sweepPoint, hXp, add_assoc, ← hx₁, ← hXd] using this
    · intro z z' _ _ k l hkl
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hkl
      have h1' : X z = X z' + k * (2 * π) := h1
      have r₁ : X z ∈ _ := sweepAngle_mem hδ hδ1 D.neg.le he hce z
      have r₂ : X z' ∈ _ := sweepAngle_mem hδ hδ1 D.neg.le he hce z'
      have k1 : (k : ℝ) < 1 := by nlinarith [r₁.2, r₂.1, Real.two_pi_pos]
      have k2 : (-1 : ℝ) < k := by nlinarith [r₁.1, r₂.2, Real.two_pi_pos]
      have hk : k = 0 := by
        have k1' : k < 1 := by exact_mod_cast k1
        have k2' : -1 < k := by exact_mod_cast k2
        omega
      rw [hk, Int.cast_zero, zero_mul, add_zero] at h1'
      have h2' : turnLoop a₀ δ₀ σ q n ε (b + z.1) (X z) =
          turnLoop a₀ δ₀ σ q n ε (b + z'.1) (X z') + l * (2 * π) := h2
      rw [h1', ← turnLoop_add_int_mul W, turnLoop_eq, turnLoop_eq] at h2'
      have e1 : z.1 = z'.1 + l * (2 * π) := by
        linarith [(strictMono_transitionAngle W hι _).injective h2']
      refine ⟨?_, l, by linarith⟩
      have hanti : StrictAnti fun τ => X (z'.1, τ) := strictAnti_of_deriv_neg fun τ => by
        obtain ⟨d, hd, h⟩ := hXt z'.1 τ
        rwa [h.deriv]
      have hper : Periodic (fun u => X (u, z.2)) (2 * π) := fun u => hXp u z.2
      have hz : X z = X (z'.1, z.2) := by
        conv_lhs => rw [show z = (z'.1 + l * (2 * π), z.2) from Prod.ext e1 rfl]
        exact hper.int_mul l z'.1
      exact hanti.injective (hz.symm.trans h1')
  exact ⟨G, hband, D.isPositiveAt_sweepBand he hce hσ hG, hG⟩

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
