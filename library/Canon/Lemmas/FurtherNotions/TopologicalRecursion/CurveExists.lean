/-
Existence and uniqueness of the spectral curve of two meromorphic functions.
-/
import Canon.Lemmas.FurtherNotions.TopologicalRecursion.FiniteZeros
import Canon.Lemmas.FurtherNotions.TopologicalRecursion.Meromorphic
import Canon.Lemmas.TopologicalRecursion.Existence
import Canon.Lemmas.TopologicalRecursion.Uniqueness
import Canon.FurtherNotions.TopologicalRecursion.GenusZeroCurve

/-!
# Spectral curves of genus zero from their functions

## Main results

* `FurtherNotions.TopologicalRecursion.GenusZeroCurve.exists_iff`: which pairs of meromorphic functions
  are those of a spectral curve.
* `FurtherNotions.TopologicalRecursion.GenusZeroCurve.form_eq`: the functions determine the ramification
  points and the stable differentials.
-/

namespace FurtherNotions.TopologicalRecursion.GenusZeroCurve

open Filter _root_.TopologicalRecursion
open scoped Topology

/-- **Which functions have a spectral curve**: two meromorphic functions `X` and `Y` on the
projective line are those of a curve if and only if the zeros of `dX / X` are simple, `dY / Y` is
regular and not zero there, and none of them lies at infinity. -/
theorem exists_iff {X Y : ℂ → ℂ} (hX : IsMeromorphic X) (hY : IsMeromorphic Y) :
    (∃ S : GenusZeroCurve, S.X = X ∧ S.Y = Y) ↔
      (∀ a, AnalyticAt ℂ (logDeriv X) a → logDeriv X a = 0 →
        deriv (logDeriv X) a ≠ 0 ∧ AnalyticAt ℂ (logDeriv Y) a ∧ logDeriv Y a ≠ 0) ∧
      ¬ Tendsto (fun s => s ^ 2 * logDeriv X s) (Bornology.cobounded ℂ) (𝓝 0) := by
  constructor
  · rintro ⟨S, rfl, rfl⟩
    have h := S.isGenusZeroInvariants
    rw [S.dx_eq, S.dy_eq] at h
    exact ⟨fun a h1 h2 => have ha := (h.1.1 a).2 ⟨h1, h2⟩
      ⟨(h.2.1 a ha).2.2.2.2.2.2, h.1.2.1 a ha⟩, h.1.2.2⟩
  · rintro ⟨h, hi⟩
    have hX' := isMeromorphic_iff.1 hX
    have hinf : MeromorphicAt (fun w => logDeriv X w⁻¹) 0 := by
      refine (hX'.2.logDeriv.mul (g := fun w => -w ^ 2) (by fun_prop)).congr ?_
      filter_upwards [hX'.2.eventually_analyticAt, self_mem_nhdsWithin] with w hw (h0 : w ≠ 0)
      have h1 := logDeriv_comp (f := fun w => X w⁻¹) (g := fun w => w⁻¹) (x := w⁻¹)
        (by simpa using hw.differentiableAt) (differentiableAt_inv (inv_ne_zero h0))
      simp only [Function.comp_def, inv_inv, deriv_inv] at h1
      rw [Pi.mul_apply, h1]
      simp
    have hR := finite_zeros (fun a => (hX'.1 a).logDeriv) hinf (fun a h1 h2 => (h a h1 h2).1) hi
    have hR' a (ha : a ∈ hR.toFinset) := hR.mem_toFinset.1 ha
    choose! σ hσ using fun a ha =>
      exists_isDeckInvolution (hR' a ha).1 (hR' a ha).2 (h a (hR' a ha).1 (hR' a ha).2).1
    exact ⟨⟨X, Y, _, _, hR.toFinset, σ, _, hX, hY, rfl, rfl, isGenusZeroInvariants_pointInvariant
      (fun a ha => (hR' a ha).1) (fun a ha => (h a (hR' a ha).1 (hR' a ha).2).2.1) hσ
      (fun a => hR.mem_toFinset) (fun a ha => (h a (hR' a ha).1 (hR' a ha).2).2.2) hi⟩, rfl, rfl⟩

/-- The functions `X` and `Y` of a spectral curve determine its ramification points and its stable
differentials. -/
theorem form_eq {S S' : GenusZeroCurve} (hX : S.X = S'.X) (hY : S.Y = S'.Y) :
    S.ramification = S'.ramification ∧ ∀ g n, 2 ≤ 2 * g + n → ∀ p : Fin (n + 1) → ℂ,
      (∀ i, p i ∉ S.ramification) → S.form g (n + 1) p = S'.form g (n + 1) p := by
  have h := S.isGenusZeroInvariants
  have h' := S'.isGenusZeroInvariants
  rw [S.dx_eq, S.dy_eq] at h
  rw [S'.dx_eq, S'.dy_eq, ← hX, ← hY] at h'
  have hR : S.ramification = S'.ramification := Finset.ext fun a => (h.1.1 a).trans (h'.1.1 a).symm
  refine ⟨hR, fun g n hn p hp => ?_⟩
  rw [← hR] at h'
  exact h.apply_eq h' (fun a ha => (h.2.1 a ha).eventually_eq (h'.2.1 a ha)) g n (by omega) p hp
    fun e => absurd e (by omega)

end FurtherNotions.TopologicalRecursion.GenusZeroCurve
