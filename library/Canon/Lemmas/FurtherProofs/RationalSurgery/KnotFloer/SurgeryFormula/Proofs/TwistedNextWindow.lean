/-
The factor at the meridian between the corners of neighbouring windows.
-/
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepProfileBand
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedNextLevel
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSweepBand

/-!
# The factor at the meridian of neighbouring windows

When the residue `k` is that of the window `v`, the sweep band from the window `v` carries the
triangle between the first curve, the second one and the core: it starts at the first corner of
the window `v + 1`, follows the longitude between the two windows and ends in the window `v` on
the core.  It meets the radius of the longitude below the core `a + 1` times and never above it,
so it is a factor at the meridian from `v + 1` to `v`.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_meridianFactor_next`: the factor.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (IsBand cutTriangle bandDeriv)
open FurtherProofs.RationalSurgery.FloerAnalysis.Isotopy (cutPeriods IsCutSides)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {e : ℕ} {cs : Fin e → Circle → S} {Qs K' C₁ : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {Rf : Set ℝ}

/-- A curve that runs in a band as a path does near a point of a set has there the direction of
the path. -/
theorem exists_velocity_along {G : ℝ × ℝ → S} (hG : IsBand G) {f : Circle → S}
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun x : ℝ => f (Circle.exp x)) {k : ℝ → ℝ}
    {path : ℝ → ℝ × ℝ} {J : Set ℝ} {τ d : ℝ} {w : ℝ × ℝ} (hJ : UniqueDiffWithinAt ℝ J τ)
    (hτ : τ ∈ J) (hk : HasDerivAt k d τ) (hd : d ≠ 0) (hp : HasDerivAt path w τ)
    (he : ∀ s ∈ J, f (Circle.exp (k s)) = G (path s)) :
    ∃ (x : Circle) (r : ℝ), r ≠ 0 ∧ f x = G (path τ) ∧
      velocity f x = r * bandDeriv G (path τ) w := by
  refine ⟨Circle.exp (k τ), d⁻¹, inv_ne_zero hd, he τ hτ, ?_⟩
  have h1 := (hasDerivAt_velocity hf (k τ)).scomp τ hk
  rw [he τ hτ] at h1
  have h2 := ((hG.hasFDerivAt_bandDeriv (path τ)).comp_hasDerivAt τ hp).hasDerivWithinAt
    (s := J)
  have h3 := hJ.eq_deriv (s := J) (h1.hasDerivWithinAt) (h2.congr (fun s hs => by
    simp only [comp_apply]
    rw [he s hs]) (by simp only [comp_apply]; rw [he τ hτ]))
  rw [← h3, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hd,
    Complex.ofReal_one, one_mul]

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) {e' : ℝ} {v : ℤ}
  {Gs : ℝ × ℝ → S} (he : 0 < e') (hce : -c / 2 + e' < π)
  (he' : b + ε * q + e' ≤ F.s₀ + η)
  (hG : ∀ r, ι (Gs r) = torusPoint T (sweepPoint a₀ δ₀ σ q n ε b v c e' r).1
    (sweepPoint a₀ δ₀ σ q n ε b v c e' r).2)

include D hG

omit [RiemannSurface S] in
/-- Over a window the sweep band is the band of the meridian at the levels of the strands. -/
theorem sweep_eq_band {r : ℝ × ℝ} {i : ℤ} {θ : ℝ} (hθ : |θ| ≤ 3 / 4)
    (hX : sweepAngle δ₀ (a₀ + v * (2 * π)) c e' r = a₀ + i * (2 * π) - δ₀ * θ) :
    Gs r = F.band F.μ (b + r.1 + turnLevel q n ε (n * i) θ, θ) := by
  have W := D.first.frame
  have hθ1 : |θ| < 1 := hθ.trans_lt (by norm_num)
  refine D.first.injective ((hG r).trans (Eq.trans ?_ (W.level_band _ hθ1).symm))
  simp only [sweepPoint, hX, turnLoop, IsAngleStrands.stackedLevel_band W.pos W.le_one i hθ1.le,
    angleStrands_middle hθ]
  exact torusPoint_eq_iff.2 ⟨⟨i, by ring⟩, 0, by simp⟩

include he hce he'

omit [RiemannSurface S] in
/-- The sweep band misses the middle three quarters of the other bands. -/
theorem sweep_ne_band (r : ℝ × ℝ) {j : Fin (t + 1)} (hj : j ≠ F.μ) {r' : ℝ × ℝ}
    (hr' : |r'.2| ≤ 3 / 4) : Gs r ≠ F.band j r' := by
  intro e
  rcases D.sweepPoint_cases he hce he' (v := v) r with ⟨i, θ, hθ, hX⟩ | ⟨l, c', hc', hY⟩
  · obtain ⟨s, -, hs⟩ := exists_band_eq D.first.frame D.first.injective
      (hθ.trans_lt (by norm_num)) hX (hG r)
    exact hj (F.band_disjoint j F.μ r' (s, θ) (hr'.trans_lt (by norm_num))
      (hθ.trans_lt (by norm_num)) (e.symm.trans hs))
  · refine D.first.gap.band j hj r' (sweepPoint a₀ δ₀ σ q n ε b v c e' r).1 c' hr' hc'
      ((congrArg ι e).symm.trans ((hG r).trans ?_))
    rw [hY]
    exact torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, l, rfl⟩

omit [RiemannSurface S] in
/-- The sweep band misses the basepoint. -/
theorem sweep_ne_base (Pf : IsFarPicture F cs Qs K' C₁ circ lo hi ch qf z p Rf)
    (Gf : IsFarGap T φT ι F σ (K' ∪ C₁) Rf η) (r : ℝ × ℝ) : Gs r ≠ p := by
  intro e
  have hp : p ∈ K' ∪ C₁ := Or.inl (Pf.far.subset Pf.base_mem)
  rcases D.sweepPoint_cases he hce he' (v := v) r with ⟨i, θ, hθ, hX⟩ | ⟨l, c', hc', hY⟩
  · obtain ⟨s, -, hs⟩ := exists_band_eq D.first.frame D.first.injective
      (hθ.trans_lt (by norm_num)) hX (hG r)
    exact Pf.strip F.μ (s, θ) hθ (hs ▸ e.symm ▸ hp)
  · refine Gf.avoid (sweepPoint a₀ δ₀ σ q n ε b v c e' r).1 c' hc' p hp
      ((congrArg ι e).symm.trans ((hG r).trans ?_))
    rw [hY]
    exact torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, l, rfl⟩

omit he'

variable {τc : ℝ}
  (hτc : τc ∈ Ioo (-1 : ℝ) 0)
  (hrange : ∀ τ ∈ Icc τc 0, nextLevel δ₀ (a₀ + v * (2 * π)) m a c τ ≤ 0 ∧
    (τ < -(1 / 2) → c ≤ nextLevel δ₀ (a₀ + v * (2 * π)) m a c τ))

include hτc hrange

omit [RiemannSurface S] hG in
/-- In the periods of the triangle the angle of the sweep is the line. -/
theorem sweep_angle_eq {r : ℝ × ℝ}
    (hr : r ∈ cutPeriods (nextLevel δ₀ (a₀ + v * (2 * π)) m a c) 0 τc) :
    r.2 ∈ Icc τc 0 ∧
      sweepAngle δ₀ (a₀ + v * (2 * π)) c e' r = sweepLine δ₀ (a₀ + v * (2 * π)) r.2 ∧
      (r.2 < -(1 / 2) → ∃ k : ℤ, r.1 - k * (2 * π) ∈
        Icc (nextLevel δ₀ (a₀ + v * (2 * π)) m a c r.2) 0) := by
  obtain ⟨k, hk2, hk1⟩ := hr
  simp only at hk1 hk2
  rw [uIcc_of_ge hτc.2.le] at hk2
  rw [uIcc_of_ge (hrange _ hk2).1] at hk1
  refine ⟨hk2, (sweepAngle_spec D.first.frame.pos D.first.frame.le_one D.neg.le he hce).2.2.2
    r.1 r.2 ?_, fun _ => ⟨-k, by push_cast; simpa using hk1⟩⟩
  rcases lt_or_ge r.2 (-(1 / 2)) with h | h
  · exact Or.inl ⟨-k, by push_cast; constructor <;> linarith [hk1.1, hk1.2, (hrange _ hk2).2 h]⟩
  · exact Or.inr h

omit [RiemannSurface S] in
include he' in
/-- **The sides of the sweep**: on the periods of the triangle the first family keeps the first
variable and the second one the difference to its side up to shifts of slots, and the cores lie on
the axis. -/
theorem sweep_sides {r : ℝ × ℝ}
    (hr : r ∈ cutPeriods (nextLevel δ₀ (a₀ + v * (2 * π)) m a c) 0 τc) :
    (Gs r ∈ circleSet (shiftedFamily F φ γ) → r.1 ∈ slotShifts q ε) ∧
      (Gs r ∈ circleSet (fractionalFamily F δ) →
        r.1 - nextLevel δ₀ (a₀ + v * (2 * π)) m a c r.2 ∈ slotShifts q ε) ∧
      (Gs r ∈ circleSet F.core → r.2 = 0) := by
  have W := D.first.frame
  have hq := D.first.strands.pos
  have hι := D.first.injective
  set x₁ := a₀ + v * (2 * π) with hx₁
  obtain ⟨hτ, hX, hsmall⟩ := D.sweep_angle_eq he hce hτc hrange hr
  obtain ⟨i, z', θ, hi, hθ, hC, hC58⟩ := D.nextLevel_window v hτ.2
  set X := sweepLine δ₀ x₁ r.2
  have hzone : 5 / 8 < θ → θ < 3 / 4 →
      ∃ k : ℤ, r.1 - k * (2 * π) ∈ Icc c 0 ∧ nextLevel δ₀ x₁ m a c r.2 = c := by
    intro h _
    have hlt : r.2 < -(1 / 2) := by
      by_contra hge
      have e := hC58 h
      rw [D.nextLevel_of_le x₁ (not_lt.1 hge)] at e
      -- the angle of a turn zone is beyond the middle of the sweep
      obtain ⟨-, hanti, -, hl0, -, -, -⟩ := sweepLine_spec (x₁ := x₁) W.pos W.le_one
      have h1 : X ≤ x₁ + δ₀ * (9 / 16) := by
        simp only [X, sweepLine, (sweepPush_spec W.le_one).2.2.2.1 _ (not_lt.1 hge)]
        nlinarith [(sweepSquash_spec.2.2.1 r.2).1, W.pos]
      have h2 : x₁ ≤ X := hl0.symm.trans_le (hanti.antitone hτ.2)
      have hiv : i = v := by
        rw [← hi]
        exact windowIndex_eq_iff.2 ⟨by linarith [Real.pi_pos],
          by linarith [W.le_one, Real.pi_gt_three]⟩
      rw [← hθ, hiv, lt_div_iff₀ W.pos] at h
      linarith [W.pos]
    obtain ⟨k, hk⟩ := hsmall hlt
    rw [hC58 h] at hk
    exact ⟨k, hk, hC58 h⟩
  have hGr := hG r
  simp only [sweepPoint, hX] at hGr
  change ι (Gs r) = torusPoint T X (turnLoop a₀ δ₀ σ q n ε (b + r.1) X) at hGr
  rw [turnLoop_eq, hi, hθ] at hGr
  -- a point on a loop
  have key : ∀ {f : Circle → S} {Λ : ℝ → ℝ},
      (∀ x, ι (f (Circle.exp (x / q))) = torusPoint T x (Λ x)) → Gs r ∈ range f →
      ∃ k l : ℤ, transitionAngle σ (b + r.1 + turnLevel q n ε (n * i) θ) θ =
        Λ (X + k * (2 * π)) + l * (2 * π) := by
    rintro f Λ hΛ ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := Circle.exp_surjective x
    rw [show y = (q : ℝ) * y / q by field_simp] at hx
    obtain ⟨⟨k, hk⟩, l, hl⟩ :=
      torusPoint_eq_iff.1 (hGr.symm.trans ((congrArg ι hx).symm.trans (hΛ _)))
    refine ⟨-k, l, hl.trans ?_⟩
    congr 2
    push_cast
    linarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> obtain ⟨j, u, hju⟩ := mem_iUnion.1 h
  · rcases eq_or_ne j F.μ with rfl | hj
    · rw [shiftedFamily_self] at hju
      obtain ⟨k, l, hl⟩ := key (fun x => D.first.apply_exp x) ⟨u, hju⟩
      change _ = turnLoop a₀ δ₀ σ q n ε b (X + k * (2 * π)) + _ at hl
      rw [turnLoop_eq, windowIndex_add_int_mul, hi, show -(X + k * (2 * π) - a₀ -
        ((i + k : ℤ) : ℝ) * (2 * π)) / δ₀ = θ by rw [← hθ]; push_cast; ring,
        ← transitionAngle_add_int_mul W] at hl
      refine mem_slotShifts hq D.width_pos D.width_le (n := n) (θ := θ) (i := n * i)
        (j := n * (i + k)) (l := l) (by linarith [(strictMono_transitionAngle W hι _).injective hl])
        fun h1 h2 => ?_
      obtain ⟨k', hk', -⟩ := hzone h1 h2
      exact ⟨k', abs_lt.2 ⟨by linarith [hk'.1, D.neg_lt], by linarith [hk'.2, D.width_pos]⟩⟩
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [shiftedFamily_exp φ γ hj] at hju
      exact absurd hju.symm (D.sweep_ne_band he hce he' hG r hj
        (((shiftHeight_spec φ).2.2 s).trans (by norm_num)))
  · rcases eq_or_ne j F.μ with rfl | hj
    · rw [fractionalFamily_self] at hju
      obtain ⟨k, l, hl⟩ := key (fun x => D.second.apply_exp x) ⟨u, hju⟩
      simp only [stackedLevel, windowIndex_add_int_mul, hi] at hl
      rw [show -(X + k * (2 * π) - a₀ - ((i + k : ℤ) : ℝ) * (2 * π)) / δ₀ = θ by
        rw [← hθ]; push_cast; ring, angleStrands_eq_transitionAngle,
        ← transitionAngle_add_int_mul W] at hl
      have hl' := (strictMono_transitionAngle W hι _).injective hl
      rw [twistLevel] at hl'
      refine mem_slotShifts hq D.width_pos D.width_le (n := n) (θ := θ) (i := n * i)
        (j := (n + q * m) * (i + k)) (l := l - z') (by push_cast; linarith) fun h1 h2 => ?_
      obtain ⟨k', hk', hCc⟩ := hzone h1 h2
      refine ⟨k', abs_lt.2 ⟨?_, ?_⟩⟩ <;> rw [hCc] <;>
        linarith [hk'.1, hk'.2, D.neg_lt, D.width_pos, D.neg]
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [fractionalFamily_exp δ hj] at hju
      exact absurd hju.symm (D.sweep_ne_band he hce he' hG r hj
        ((translateHeight_spec.2.2 s).trans (by norm_num)))
  · obtain ⟨s, -, hs⟩ := F.exists_core_eq j u
    rcases eq_or_ne j F.μ with rfl | hj
    · have e := congrArg ι (hs.symm.trans hju)
      rw [W.level_band _ (by simp), hGr] at e
      obtain ⟨⟨k, hk⟩, -⟩ := torusPoint_eq_iff.1 e
      obtain ⟨-, hanti, -, hl0, -, hran, -⟩ := sweepLine_spec (x₁ := x₁) W.pos W.le_one
      obtain ⟨r1, r2⟩ := hran r.2
      change x₁ - 3 / 16 * δ₀ < X at r1
      change X < _ at r2
      have k1 : (((v + k : ℤ)) : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast; nlinarith [W.le_one, W.pos, Real.pi_gt_three]
      have k2 : ((-1 : ℤ) : ℝ) < ((v + k : ℤ) : ℝ) := by
        push_cast; nlinarith [W.le_one, W.pos, Real.pi_gt_three]
      have hk0 : k = -v := by
        have := Int.cast_lt.1 k1
        have := Int.cast_lt.1 k2
        omega
      refine hanti.injective (hl0.symm ▸ ?_)
      show X = x₁
      rw [hk0] at hk
      push_cast at hk
      linarith
    · exact absurd (hs.symm.trans hju).symm (D.sweep_ne_band he hce he' hG r hj
        (r' := (s, (0 : ℝ))) (by norm_num))

omit [RiemannSurface S] in
include he hce hτc hrange in
/-- The angle of the sweep at a point of the triangle over the band. -/
theorem sweep_line_eq {r : ℝ × ℝ}
    (hr : r ∈ cutPeriods (nextLevel δ₀ (a₀ + v * (2 * π)) m a c) 0 τc) {θ : ℝ} (hθ : |θ| < 1)
    (e : Gs r = F.band F.μ (F.s₀, θ)) :
    ∃ i : ℤ, sweepLine δ₀ (a₀ + v * (2 * π)) r.2 = a₀ + i * (2 * π) - δ₀ * θ := by
  have e' := congrArg ι e
  rw [hG, D.first.frame.level_band _ hθ] at e'
  obtain ⟨⟨i, hi⟩, -⟩ := torusPoint_eq_iff.1 e'
  simp only [sweepPoint, (D.sweep_angle_eq he hce hτc hrange hr).2.1] at hi
  exact ⟨i, by rw [hi]; ring⟩

/-- **The curves along the sides of the sweep.** -/
theorem sweep_runs (hband : IsBand Gs) :
    (∀ u ∈ uIcc 0 τc, ∃ (x : Circle) (r : ℝ), r ≠ 0 ∧ γ x = Gs (0, u) ∧
        velocity γ x = r * bandDeriv Gs (0, u) (0, 1)) ∧
      (∀ u ∈ uIcc 0 τc, ∃ (x : Circle) (r : ℝ), r ≠ 0 ∧
        δ x = Gs (nextLevel δ₀ (a₀ + v * (2 * π)) m a c u, u) ∧
        velocity δ x = r * bandDeriv Gs (nextLevel δ₀ (a₀ + v * (2 * π)) m a c u, u)
          (deriv (nextLevel δ₀ (a₀ + v * (2 * π)) m a c) u, 1)) ∧
      ∀ s : ℝ, ∃ (x : Circle) (r : ℝ), r ≠ 0 ∧ F.core F.μ x = Gs (s, 0) ∧
        velocity (F.core F.μ) x = r * bandDeriv Gs (s, 0) (1, 0) := by
  have W := D.first.frame
  have hι := D.first.injective
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.first.strands.pos.ne'
  set x₁ := a₀ + v * (2 * π) with hx₁
  set C := nextLevel δ₀ x₁ m a c with hCdef
  obtain ⟨hls, -, hld, hl0, -, -, -⟩ := sweepLine_spec (x₁ := x₁) W.pos W.le_one
  obtain ⟨-, -, -, hline⟩ := sweepAngle_spec (x₁ := x₁) W.pos W.le_one D.neg.le he hce
  have hγm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun x : ℝ => γ (Circle.exp x) := by
    simpa only [shiftedFamily_self] using D.isCurveFamily_first.contMDiff F.μ
  have hδm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun x : ℝ => δ (Circle.exp x) := by
    simpa only [fractionalFamily_self] using
      (show IsCurveFamily (fractionalFamily F δ) from D.isCurveFamily 2).contMDiff F.μ
  have hJ : ∀ u ∈ Icc τc 0, UniqueDiffWithinAt ℝ (Icc τc 0) u :=
    uniqueDiffOn_Icc hτc.2
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun s => ?_⟩
  · rw [uIcc_of_ge hτc.2.le] at hu
    obtain ⟨d, hd, hdl⟩ := hld u
    refine exists_velocity_along hband hγm (k := fun τ => sweepLine δ₀ x₁ τ / q)
      (path := fun τ => ((0 : ℝ), τ)) (hJ u hu) hu (hdl.div_const q)
      (div_ne_zero hd.ne hq) ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
      fun s hs => hι ?_
    rw [D.first.apply_exp, hG, sweepPoint, ← hx₁,
      hline 0 s (Or.inl ⟨0, by simp [D.neg.le]⟩), add_zero]
    rfl
  · rw [uIcc_of_ge hτc.2.le] at hu
    obtain ⟨d, hd, hdl⟩ := hld u
    refine exists_velocity_along hband hδm (k := fun τ => sweepLine δ₀ x₁ τ / q)
      (path := fun τ => (C τ, τ)) (hJ u hu) hu (hdl.div_const q)
      (div_ne_zero hd.ne hq)
      ((((D.nextLevel_contDiff_antitone x₁).1.differentiable (by simp) u).hasDerivAt).prodMk
        (hasDerivAt_id _))
      fun s hs => hι ?_
    obtain ⟨i, z', θ, hi, hθ, hC, -⟩ := D.nextLevel_window v hs.2
    have hs' : sweepAngle δ₀ x₁ c e' (C s, s) = sweepLine δ₀ x₁ s := by
      refine hline _ _ ?_
      rcases lt_or_ge s (-(1 / 2)) with h | h
      · exact Or.inl ⟨0, by simpa using ⟨(hrange s hs).2 h, (hrange s hs).1⟩⟩
      · exact Or.inr h
    rw [D.second.apply_exp, hG, sweepPoint, ← hx₁, hs']
    refine torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, m * i - z', ?_⟩
    rw [stackedLevel, turnLoop_eq, hi, hθ, angleStrands_eq_transitionAngle,
      ← transitionAngle_add_int_mul W]
    congr 1
    rw [twistLevel, hCdef, hC, show (n + q * m) * i = n * i + (m * i) * q by ring,
      turnLevel_add_mul D.first.strands.pos]
    push_cast
    ring
  · refine exists_velocity_along hband (F.isCurveFamily_core.contMDiff F.μ)
      (k := fun u => b + u + turnLevel q n ε (n * v) 0) (path := fun u => (u, (0 : ℝ)))
      uniqueDiffWithinAt_univ (mem_univ s) (((hasDerivAt_id s).const_add b).add_const _)
      one_ne_zero ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)) fun u _ => ?_
    rw [F.core_exp, D.sweep_eq_band hG (r := (u, 0)) (i := v) (θ := 0) (by norm_num)
      (by rw [hline u 0 (Or.inr (by norm_num)), hl0]; simp [hx₁])]

omit [RiemannSurface S] in
include he hce hτc hrange in
/-- **The radius of the longitude below the core**: the triangle of the sweep takes its point at
the height `-1 / 4` as often as the descent has made turns, and once more. -/
theorem sweep_value_below (hlinec : sweepLine δ₀ (a₀ + v * (2 * π)) τc =
      a₀ + v * (2 * π) + 2 * π - δ₀ * cornerHeight m a c)
    {k : Fin q} {l : ℤ} (hl : slotLevel q ε (n * v) = ε * (k : ℕ) + l * (2 * π)) {Ψ : ℂ → ℝ × ℝ}
    (hΨ : Isotopy.IsLiftedTriangle Gs (cutTriangle (nextLevel δ₀ (a₀ + v * (2 * π)) m a c) 0 τc)
      {r | r.1 = 0} {r | r.1 = nextLevel δ₀ (a₀ + v * (2 * π)) m a c r.2} {r | r.2 = 0} Ψ (0, τc)
      (nextLevel δ₀ (a₀ + v * (2 * π)) m a c 0, 0) (0, 0)) :
    ∃ s : Finset ℂ,
      (∀ z, z ∈ s ↔ z ∈ closedBall (0 : ℂ) 1 ∧ (Gs ∘ Ψ) z = F.band F.μ (F.s₀, -(1 / 4))) ∧
      (∀ z ∈ s,
        deriv (fun z => chartAt ℂ (F.band F.μ (F.s₀, -(1 / 4))) ((Gs ∘ Ψ) z)) z ≠ 0) ∧
      (s.card : ℤ) = (cornerValues m a (v + 1) v).1 := by
  classical
  have W := D.first.frame
  have hπ := Real.pi_gt_three
  set x₁ := a₀ + v * (2 * π) with hx₁
  set C := nextLevel δ₀ x₁ m a c with hCdef
  obtain ⟨-, hlanti, -, -, -, hran, τs, hτs, hlines⟩ :=
    sweepLine_spec (x₁ := x₁) W.pos W.le_one
  obtain ⟨-, -, -, hline⟩ := sweepAngle_spec (x₁ := x₁) W.pos W.le_one D.neg.le he hce
  obtain ⟨hh, -⟩ : cornerHeight m a c ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧ _ := D.cornerHeight_spec
  have hT : ∀ {z₀ : ℂ}, z₀ ∈ closedBall (0 : ℂ) 1 → Ψ z₀ ∈ cutPeriods C 0 τc := fun hz =>
    ⟨0, by simpa using hΨ.bijOn.mapsTo hz⟩
  set u₀ := F.s₀ - b - ε * (k : ℕ)
  have hk' : ε * (k : ℕ) + ε ≤ ε * q := by
    have : ((k : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast k.2
    nlinarith [D.width_pos]
  have hk0 : 0 ≤ ε * (k : ℕ) := mul_nonneg D.width_pos.le (Nat.cast_nonneg _)
  have hτs' : τs ∈ Icc τc 0 := by
    refine ⟨le_of_lt (hlanti.lt_iff_gt.1 ?_), hτs.2.le⟩
    rw [hlinec, hlines]
    nlinarith [hh.2, W.pos, W.le_one]
  have hCs : C τs = c - π * (2 * a + 1) := by
    rw [hCdef, D.nextLevel_of_le x₁ hτs.1.le, sweepHeight, hlines]
    rw [show -(x₁ + δ₀ / 4 - x₁) / δ₀ = -(1 / 4) by field_simp [W.pos.ne']; ring,
      twistDescent_middle ⟨le_rfl, by norm_num⟩]
  have hat : ∀ u, Gs (u, τs) = F.band F.μ (b + u + ε * (k : ℕ), -(1 / 4)) := fun u => by
    rw [D.sweep_eq_band hG (i := v) (θ := -(1 / 4)) (by norm_num)
      (by rw [hline u τs (Or.inr hτs.1.le), hlines, hx₁]; ring),
      turnLevel_of_le (by norm_num), hl, ← add_assoc, (F.isBand F.μ).periodic_int]
  have hbound : c - π < u₀ ∧ u₀ < c := by
    constructor <;> simp only [u₀] <;>
      linarith [D.lt_half, D.radius_lt, D.neg, D.width_pos]
  have hiff : ∀ P : ℤ, ((u₀ + P * (2 * π), τs) : ℝ × ℝ) ∈ cutTriangle C 0 τc ↔
      P ∈ Finset.Icc (-(a : ℤ)) 0 := fun P => by
    have hCn : C τs ≤ 0 := (hrange τs hτs').1
    simp only [cutTriangle, mem_ofPred_eq, uIcc_of_ge hτc.2.le, uIcc_of_ge hCn, mem_Icc,
      Finset.mem_Icc]
    rw [hCs]
    constructor
    · rintro ⟨-, h1, h2⟩
      have h3 : ((-(a : ℤ) - 1 : ℤ) : ℝ) < P := by push_cast; nlinarith [hbound.2]
      have h4 : (P : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast
        nlinarith [hbound.1, D.spread, hk0, D.width_pos, Real.pi_pos]
      exact ⟨by have := Int.cast_lt.1 h3; omega, by have := Int.cast_lt.1 h4; omega⟩
    · rintro ⟨h1, h2⟩
      have h3 : -(a : ℝ) ≤ P := by exact_mod_cast h1
      have h4 : (P : ℝ) ≤ 0 := by exact_mod_cast h2
      exact ⟨hτs', by nlinarith [hbound.1], by nlinarith [hbound.2, D.neg]⟩
  set g : ℤ → ℂ := fun P => invFunOn Ψ (closedBall 0 1) (u₀ + P * (2 * π), τs)
  have hg : ∀ P ∈ Finset.Icc (-(a : ℤ)) 0, g P ∈ closedBall (0 : ℂ) 1 ∧
      Ψ (g P) = (u₀ + P * (2 * π), τs) := fun P hP =>
    have hs := hΨ.bijOn.surjOn ((hiff P).2 hP)
    ⟨invFunOn_mem hs, invFunOn_eq hs⟩
  have hginj : InjOn g (Finset.Icc (-(a : ℤ)) 0 : Set ℤ) := fun P hP P' hP' h => by
    have := congrArg Prod.fst ((hg P hP).2.symm.trans ((congrArg Ψ h).trans (hg P' hP').2))
    simpa [Real.pi_ne_zero] using this
  have hGg : ∀ P ∈ Finset.Icc (-(a : ℤ)) 0,
      Gs (Ψ (g P)) = F.band F.μ (F.s₀, -(1 / 4)) := fun P hP => by
    rw [(hg P hP).2, hat, show b + (u₀ + P * (2 * π)) + ε * (k : ℕ) = F.s₀ + P * (2 * π) by
      simp only [u₀]; ring, (F.isBand F.μ).periodic_int]
  refine ⟨(Finset.Icc (-(a : ℤ)) 0).image g, fun x => ⟨?_, ?_⟩, fun x hx => ?_, ?_⟩
  · intro hx
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨(hg P hP).1, hGg P hP⟩
  · rintro ⟨hx, he₀⟩
    obtain ⟨i, hi⟩ := D.sweep_line_eq he hce hG hτc hrange (hT hx) (by norm_num) he₀
    have hi0 : i = v := by
      obtain ⟨r1, r2⟩ := hran (Ψ x).2
      have k1 : ((i - v : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [W.pos, W.le_one]
      have k2 : ((-1 : ℤ) : ℝ) < ((i - v : ℤ) : ℝ) := by push_cast; nlinarith [W.pos, W.le_one]
      have := Int.cast_lt.1 k1
      have := Int.cast_lt.1 k2
      omega
    have hτ : (Ψ x).2 = τs := hlanti.injective (by rw [hi, hi0, hlines, hx₁]; ring)
    rw [comp_apply, show Ψ x = ((Ψ x).1, τs) from Prod.ext rfl hτ, hat] at he₀
    obtain ⟨-, i', hi'⟩ := (F.isBand F.μ).injective _ _ (by norm_num) (by norm_num) he₀
    have he'' : Ψ x = (u₀ + i' * (2 * π), τs) :=
      Prod.ext (by simp only at hi'; simp only [u₀]; linarith) hτ
    have hP := (hiff _).1 (he'' ▸ hΨ.bijOn.mapsTo hx)
    exact Finset.mem_image.2
      ⟨_, hP, hΨ.bijOn.injOn (hg _ hP).1 hx ((hg _ hP).2.trans he''.symm)⟩
  · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hz, hgP⟩ := hg P hP
    have hP' := Finset.mem_Icc.1 hP
    have h3 : -(a : ℝ) ≤ P := by exact_mod_cast hP'.1
    have h4 : (P : ℝ) ≤ 0 := by exact_mod_cast hP'.2
    have hball : g P ∈ ball (0 : ℂ) 1 := by
      refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun hn => ?_)
      rcases le_total 0 (g P).re with hre | hre
      · have := hΨ.mem_a _ hn hre
        rw [mem_ofPred_eq, hgP] at this
        nlinarith [hbound.2, D.neg]
      rcases le_total (g P).im 0 with him | him
      · have := hΨ.mem_b _ hn hre him
        rw [mem_ofPred_eq, hgP] at this
        simp only [hCs] at this
        nlinarith [hbound.1]
      · have := hΨ.mem_c _ hn hre him
        rw [mem_ofPred_eq, hgP] at this
        linarith [hτs.2]
    have := hΨ.deriv_ne_zero _ hball
    rw [hGg P hP] at this
    exact this
  · rw [Finset.card_image_of_injOn hginj, Int.card_Icc]
    simp [cornerValues]
    omega

end IsTwistedSystem

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (Pf : IsFarPicture F cs Qs K' C₁ circ lo hi ch qf z p Rf)
  (Gf : IsFarGap T φT ι F σ (K' ∪ C₁) Rf η)

include D

include Pf Gf

/-- **The factor at the meridian of neighbouring windows**: when the residue `k` is that of the
window `v`, there is a factor at the meridian from `v + 1` to `v`, if the angle of the band
increases in the level with positive derivative. -/
theorem exists_meridianFactor_next (hσ : ∀ r : ℝ × ℝ, |r.2| < 1 → 0 < fderiv ℝ σ r (1, 0))
    (k : Fin q) (v : ℤ)
    (hk : strandParam a₀ δ₀ q n (k : ℕ) 0 = Circle.exp ((a₀ + v * (2 * π)) / q)) :
    ∃ Ψ, D.IsMeridianFactor p k (v + 1) v Ψ := by
  classical
  have W := D.first.frame
  have hπ := Real.pi_gt_three
  set e' := min (F.s₀ + η - b - ε * q) (π / 4)
  have he : 0 < e' := lt_min (by linarith [D.lt_gap]) (by positivity)
  have he' : b + ε * q + e' ≤ F.s₀ + η := by linarith [min_le_left (F.s₀ + η - b - ε * q) (π / 4)]
  have hce : -c / 2 + e' < π := by
    linarith [min_le_right (F.s₀ + η - b - ε * q) (π / 4), D.spread, D.neg,
      mul_nonneg D.width_pos.le (Nat.cast_nonneg (α := ℝ) q)]
  obtain ⟨Gs, hband, hpos, hG⟩ := D.exists_sweepBand (v := v) he hce he' hσ
  set x₁ := a₀ + v * (2 * π) with hx₁
  set C := nextLevel δ₀ x₁ m a c with hCdef
  obtain ⟨τc, hτc, hlinec, hzero, hd, hrange⟩ := D.exists_nextLevel_spec x₁
  obtain ⟨hC1, hanti⟩ := D.nextLevel_contDiff_antitone x₁
  obtain ⟨-, hlanti, -, hl0, -, hran, τs, hτs, hlines⟩ :=
    sweepLine_spec (x₁ := x₁) W.pos W.le_one
  obtain ⟨-, -, -, hline⟩ := sweepAngle_spec (x₁ := x₁) W.pos W.le_one D.neg.le he hce
  obtain ⟨hh, -⟩ : cornerHeight m a c ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧ _ := D.cornerHeight_spec
  obtain ⟨l, hl⟩ := D.exists_slot_residue k v hk
  have h01 : |τc| < 1 := abs_lt.2 ⟨hτc.1, by linarith [hτc.2]⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℂ → ℝ × ℝ, Isotopy.IsLiftedTriangle Gs (cutTriangle C 0 τc)
      {r | r.1 = 0} {r | r.1 = C r.2} {r | r.2 = 0} Ψ (0, τc) (C 0, 0) (0, 0) :=
    hband.exists_cutTriangle hpos (hC1.differentiable (by simp)) hanti hzero hd hτc.2.ne h01
  have hmap : ∀ {r : ℝ × ℝ}, r ∈ cutTriangle C 0 τc → r ∈ cutPeriods C 0 τc := fun hr =>
    ⟨0, by simpa using hr⟩
  have hsides : IsCutSides Gs C 0 τc (circleSet (shiftedFamily F φ γ))
      (circleSet (fractionalFamily F δ)) (circleSet F.core) := by
    refine ⟨fun s w hs hw hwP hwA x hx x' hx' => ?_, fun s w hs hw hwP hwB x hx x' hx' => ?_,
      fun r hr hrC => (D.sweep_sides he hce he' hG hτc hrange hr).2.2 hrC⟩
    · exact eq_of_mem_countable hs (continuous_fst.comp_continuousOn hw) (countable_slotShifts q ε)
        (fun y hy => (D.sweep_sides he hce he' hG hτc hrange (hwP y hy)).1 (hwA y hy)) hx hx'
    · exact eq_of_mem_countable hs (f := fun y => (w y).1 - C (w y).2)
        ((continuous_fst.comp_continuousOn hw).sub
          (hC1.continuous.comp_continuousOn (continuous_snd.comp_continuousOn hw)))
        (countable_slotShifts q ε)
        (fun y hy => (D.sweep_sides he hce he' hG hτc hrange (hwP y hy)).2.1 (hwB y hy)) hx hx'
  obtain ⟨hrunA, hrunB, hrunC⟩ := D.sweep_runs he hce hG hτc hrange hband
  have hC0 : C 0 = c - π * (2 * a + 1) := by
    rw [hCdef, D.nextLevel_of_le x₁ (by norm_num), sweepHeight, hl0]
    rw [sub_self, neg_zero, zero_div, twistDescent_middle ⟨by norm_num, by norm_num⟩]
  have hrow : ∀ s, Gs (s, 0) = F.band F.μ (b + s + ε * (k : ℕ), 0) := fun s => by
    rw [D.sweep_eq_band hG (i := v) (θ := 0) (by norm_num)
      (by rw [hline s 0 (Or.inr (by norm_num)), hl0]; simp [hx₁]),
      turnLevel_of_le (by norm_num), hl, ← add_assoc, (F.isBand F.μ).periodic_int]
  have hT : ∀ {z₀ : ℂ}, z₀ ∈ closedBall (0 : ℂ) 1 →
      (Ψ z₀).2 ∈ Icc τc 0 ∧ sweepAngle δ₀ x₁ c e' (Ψ z₀) = sweepLine δ₀ x₁ (Ψ z₀).2 := fun hz =>
    have h := D.sweep_angle_eq he hce hτc hrange (hmap (hΨ.bijOn.mapsTo hz))
    ⟨h.1, h.2.1⟩
  refine ⟨Gs ∘ Ψ, {
    factor := hband.isTriangleFactor_cut hC1 hanti hzero hτc.2.ne h01 hΨ hsides
    turns := hband.hasFactorTurns_cut hC1 h01 hΨ hpos hd
      (by simpa only [shiftedFamily_self] using D.isCurveFamily_first.contMDiff F.μ)
      (by simpa only [fractionalFamily_self] using
        (show IsCurveFamily (fractionalFamily F δ) from D.isCurveFamily 2).contMDiff F.μ)
      (F.isCurveFamily_core.contMDiff F.μ) hrunA hrunB fun s _ => hrunC s
    apply_x := ?_
    apply_y := by rw [comp_apply, hΨ.apply_y, hrow, hC0]; ring_nf
    apply_v := by rw [comp_apply, hΨ.apply_v, hrow, add_zero]
    misses := fun j hj r hr ⟨z₀, _, he₀⟩ =>
      D.sweep_ne_band he hce he' hG (Ψ z₀) hj (hr.trans (by norm_num)) he₀
    base := fun ⟨z₀, _, he₀⟩ => D.sweep_ne_base he hce he' hG Pf Gf (Ψ z₀) he₀
    value₁ := ?_
    value₂ := ?_ }⟩
  · rw [comp_apply, hΨ.apply_x, D.sweep_eq_band hG (i := v + 1) (θ := cornerHeight m a c)
      (abs_le.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩) ?_, turnLevel_of_le (by linarith [hh.2]),
      add_zero]
    rw [hline 0 τc (Or.inl ⟨0, by simp [D.neg.le]⟩), hlinec, hx₁]
    push_cast
    ring
  · exact D.sweep_value_below he hce hG hτc hrange hlinec hl hΨ
  · refine ⟨∅, fun x => iff_of_false (Finset.notMem_empty x) ?_, by simp, by simp [cornerValues]⟩
    rintro ⟨hx, he₀⟩
    obtain ⟨i, hi⟩ := D.sweep_line_eq he hce hG hτc hrange (hmap (hΨ.bijOn.mapsTo hx))
      (by norm_num) he₀
    have h1 : sweepLine δ₀ x₁ (Ψ x).2 ≤ sweepLine δ₀ x₁ τc := hlanti.antitone (hT hx).1.1
    have h2 : x₁ ≤ sweepLine δ₀ x₁ (Ψ x).2 := hl0.symm.trans_le (hlanti.antitone (hT hx).1.2)
    rw [hlinec, hi] at h1
    rw [hi] at h2
    have k2 : ((0 : ℤ) : ℝ) < ((i - v : ℤ) : ℝ) := by push_cast; nlinarith [W.pos]
    have k1 : ((i - v : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [W.pos, hh.1]
    have := Int.cast_lt.1 k1
    have := Int.cast_lt.1 k2
    omega

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
