/-
The time on all ends of a manifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Euler.FormIndex
import Canon.Lemmas.FurtherProofs.Orbifold.Euler.WeightedDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Joined

/-!
# The time on all ends

The time on the ends of a manifold extends to a function on the manifold which is constant between
the ends.  So there are functions which rise in the direction of the time on all ends.

## Main definition

* `FurtherProofs.Orbifold.signedTime τ Φ`: the function.

## Main results

* `FurtherProofs.Orbifold.IsEndSystem.isExponent_signedTime`: it has bounded derivatives.
* `FurtherProofs.Orbifold.IsEndSystem.frameDeriv_signedTime`: its derivatives far out.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.PropertyP (lateTime hasDerivAt_lateTime)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M (n + 1)} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {τ : M → ℝ}
  {Φ : κ → T.End J}

/-- The time on the ends.  It is constant between the ends. -/
def signedTime (τ : M → ℝ) (Φ : κ → T.End J) (x : M) : ℝ :=
  lateTimeOn τ Φ {k | 0 < (Φ k).sign} x - lateTimeOn τ Φ {k | (Φ k).sign < 0} x

namespace IsEndSystem

variable (h : IsEndSystem τ Φ)
include h

theorem signedTime_map {k : κ} {p : ℝ × (Φ k).Slice} (hp : p ∈ (Φ k).map.source) :
    signedTime τ Φ ((Φ k).map p) =
      (Φ k).sign * (lateTime ((Φ k).sign * p.1 - 1) + 1) := by
  rw [signedTime, h.lateTimeOn_map_eq _ hp, h.lateTimeOn_map_eq _ hp]
  have h1 : ¬(1 : ℝ) < 0 := one_pos.not_gt
  rcases mul_self_eq_one_iff.1 (Φ k).sign_mul_self with hk | hk
  · simp [indicator, hk, h1]
  · simp [indicator, hk, h1]
    ring

theorem isExponent_signedTime : T.IsExponent (signedTime τ Φ) :=
  (h.isNeckTime_lateTimeOn _).isExponent.sub (h.isNeckTime_lateTimeOn _).isExponent

/-- **Far out the derivative of the time is one.** -/
theorem frameDeriv_signedTime (k : κ) {p : ℝ × (Φ k).Slice} (hp : 3 < (Φ k).sign * p.1)
    (i : Fin (n + 1)) : T.frameDeriv i (signedTime τ Φ) ((Φ k).map p) =
      (Pi.single 0 1 : Fin (n + 1) → ℝ) i := by
  have hp' : p ∈ (Φ k).map.source := ((Φ k).mem_source_map p).2 (by linarith)
  have h1 : HasDerivAt (fun t => (Φ k).sign * (lateTime ((Φ k).sign * t - 1) + 1)) 1 p.1 := by
    have h2 := (((hasDerivAt_lateTime ((Φ k).sign * p.1 - 1)).comp p.1
      (((hasDerivAt_id p.1).const_mul (Φ k).sign).sub_const 1)).add_const 1).const_mul (Φ k).sign
    rwa [Real.smoothTransition.one_of_one_le (by linarith), mul_one, one_mul,
      (Φ k).sign_mul_self] at h2
  have h2 := (Φ k).gradient_map (φ := signedTime τ Φ) (fun q hq => h.signedTime_map hq) hp'
    (h.isExponent_signedTime.contMDiff.isDiffFunctionAt _) h1
  have h3 := congrArg (fun a : PiLp 2 fun _ : Fin (n + 1) => ℝ => a i) h2
  simp only [MetricBundle.gradient_apply, MetricBundle.deriv_trivial] at h3
  rw [h3]
  rfl

omit h in
/-- **Multiples of the time.** -/
theorem hasSlope_const_mul_signedTime {T : MetricFrame I M 4} {Φ : κ → T.End J}
    (h : IsEndSystem τ Φ) (c : ℝ) : HasSlope Φ (fun x => c * signedTime τ Φ x) c :=
  ⟨3, fun k p hp i => by
    rw [h.isExponent_signedTime.frameDeriv_const_mul, h.frameDeriv_signedTime k hp, ← smul_eq_mul,
      ← Pi.smul_apply, ← Pi.single_smul, smul_eq_mul, mul_one]⟩

/-- On some of the ends it is the time on these, up to the sign and a constant. -/
theorem signedTime_eq {K : Type*} {f : K → κ} {s : M → ℝ} (hs : IsEndTime (fun k => Φ (f k)) s)
    {ε : ℝ} (hε : ∀ k, (Φ (f k)).sign = ε) {x : M} (hx : 0 < s x) :
    signedTime τ Φ x = ε * (s x + 1) := by
  by_cases hx' : x ∈ ⋃ k, (Φ (f k)).map.target
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx'
    have h1 := (Φ (f k)).map.map_target hk
    rw [← (Φ (f k)).map.right_inv hk, h.signedTime_map h1, hs.apply_map k _ h1, hε]
  · rw [hs.eq_neg_one x hx'] at hx
    linarith

end IsEndSystem

end FurtherProofs.Orbifold
