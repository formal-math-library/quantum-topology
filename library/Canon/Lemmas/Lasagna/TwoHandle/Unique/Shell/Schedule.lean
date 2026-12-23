/-
The inverse of a stretch and of the motions of a shell move.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# The schedule of a squeezed shell move

A shell move followed by a stretch of the cores moves each strand, at the radius that corresponds
to the distance `s` from the cocore, to its image under the inverse motion at the time of `s`.
Here are the two inverses.

## Main results

* `Lasagna.exists_stretchInverse`: the inverse of a stretch of the half line.
* `Lasagna.HandleChart.IsShellMove.exists_inverse`: the inverse motions and their permutation.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

/-- **The inverse of a stretch.**  An increasing function with positive derivative which fixes
`0` and all large numbers has an inverse on the half line, smooth on the open one. -/
theorem exists_stretchInverse {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) (hpos : ∀ s, 0 < deriv h s)
    (h0 : h 0 = 0) {R : ℝ} (hid : ∀ s, R ≤ s → h s = s) :
    ∃ S : ℝ → ℝ, (∀ s, S (h s) = s) ∧ (∀ y, 0 ≤ y → h (S y) = y) ∧
      ∀ y, 0 < y → ContDiffAt ℝ ∞ S y ∧ ∃ d, 0 < d ∧ HasDerivAt S d y := by
  have hmono : StrictMono h := strictMono_of_deriv_pos hpos
  have hleft : ∀ s, invFun h (h s) = s := leftInverse_invFun hmono.injective
  have hright : ∀ y, 0 ≤ y → h (invFun h y) = y := fun y hy => by
    refine invFun_eq ?_
    have hM : h (max y R) = max y R := hid _ (le_max_right _ _)
    rcases le_total 0 (max y R) with h' | h'
    · obtain ⟨s, -, hs'⟩ := intermediate_value_Icc h' hs.continuous.continuousOn
        ⟨h0.le.trans hy, (le_max_left y R).trans hM.ge⟩
      exact ⟨s, hs'⟩
    · exact ⟨0, by rw [h0]; linarith [le_max_left y R]⟩
  refine ⟨invFun h, hleft, hright, fun y hy => ?_⟩
  set s := invFun h y
  have hys : h s = y := hright y hy.le
  have hd : HasDerivAt h (deriv h s) s := (hs.differentiable (by simp) s).hasDerivAt
  have hf' := hd.hasFDerivAt_equiv (hpos s).ne'
  have hsm := hs.contDiffAt.to_localInverse (a := s) hf' (by simp)
  have he : invFun h =ᶠ[𝓝 y] hs.contDiffAt.localInverse hf' (by simp) := by
    rw [← hys]
    filter_upwards [(hs.contDiffAt.hasStrictFDerivAt' hf' (by simp)).eventually_right_inverse]
      with z hz
    exact (congrArg _ hz).symm.trans (hleft _)
  rw [hys] at hsm
  have hS : ContDiffAt ℝ ∞ (invFun h) y := hsm.congr_of_eventuallyEq he
  refine ⟨hS, (deriv h s)⁻¹, inv_pos.2 (hpos s),
    hd.of_local_left_inverse hS.continuousAt (hpos s).ne' ?_⟩
  filter_upwards [Ioi_mem_nhds hy] with z hz
  exact hright z (mem_Ioi.1 hz).le

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

omit [T2Space W] in
/-- **The inverse motions of a shell move.**  They end at the points of the strands of the inverse
permutation, as translations near them, and keep every disc off which the motions are trivial. -/
theorem HandleChart.IsShellMove.exists_inverse {σ : CablePerm k} {δ : ℝ}
    {Θ : Fin m → ℝ → ℂ → ℂ} {β : ℝ → ℝ} {Q : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hQ : H.IsShellMove σ δ Θ β Q) {R : ℝ} (hΘ : ∀ i t x, R ≤ ‖x‖ → Θ i t x = x) :
    ∃ (Φ : Fin m → ℝ → ℂ → ℂ) (π : CablePerm k),
      (∀ i, Manifold.IsSupportedFamily (ball (0 : ℂ) 1) (Φ i)) ∧
      (∀ i t x, Θ i t (Φ i t x) = x) ∧ (∀ i t x, ‖x‖ < R → ‖Φ i t x‖ < R) ∧
      (∀ a : Strand k, Φ a.1 1 a.point = (π.onStrands a).point) ∧
      ∀ a : Strand k, fderiv ℝ (Φ a.1 1) a.point Complex.I = Complex.I := by
  obtain ⟨-, -, hΘs, hend, -⟩ := hQ
  choose Φ hΦ hinv using fun i => (hΘs i).exists_inverse
  refine ⟨Φ, σ⁻¹, hΦ, fun i t x => (hinv i t x).2, fun i t x hx => ?_, fun a => ?_, fun a => ?_⟩
  · by_contra hle
    have h := hΘ i t _ (not_lt.1 hle)
    rw [(hinv i t x).2] at h
    exact hle (h ▸ hx)
  all_goals
    obtain ⟨e, rfl⟩ := σ.onStrands.surjective a
    have he : σ⁻¹.onStrands (σ.onStrands e) = e := by
      obtain ⟨i, j | j⟩ := e <;> simp [CablePerm.onStrands]
    have h1 := (hend e).self_of_nhds
    rw [add_sub_cancel] at h1
  · rw [he, ← h1]
    exact (hinv e.1 1 _).1
  · have hd : HasFDerivAt (Θ e.1 1) (ContinuousLinearMap.id ℝ ℂ) e.point :=
      ((hasFDerivAt_id e.point).add_const _).congr_of_eventuallyEq (hend e)
    have hc := ((hΦ e.1).contDiff 1).differentiable (by simp) (Θ e.1 1 e.point) |>.hasFDerivAt.comp
      e.point hd
    rw [show Φ e.1 1 ∘ Θ e.1 1 = id from funext fun x => (hinv e.1 1 x).1, h1] at hc
    exact DFunLike.congr_fun (hc.unique (hasFDerivAt_id e.point)) Complex.I

end Lasagna

end
