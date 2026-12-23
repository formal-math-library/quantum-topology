/-
The Weierstrass function of the difference of two points in a coordinate.
-/
import Canon.Lemmas.FurtherTheory.GenusOne.Bergman
import Canon.Lemmas.FurtherTheory.RamifiedRoot.RegularPart
import Canon.Lemmas.TopologicalRecursion.DeckInvolution

/-!
# The regular part of the Bergman kernel in genus one

In each coordinate the form `(℘ (z - w) + C) dz dw` is the double pole of this coordinate, up to a
continuous function.

## Main results

* `FurtherTheory.GenusOne.exists_continuousOn_sub`: near the diagonal.
* `FurtherTheory.GenusOne.exists_continuousOn`: near a pair of points that differ.
-/

noncomputable section

open Filter Set Metric TopologicalRecursion PeriodPair
open scoped Topology

namespace FurtherTheory.GenusOne

variable {φ ψ : ℂ → ℂ} (L : PeriodPair) (C : ℂ)

/-- The form is continuous off its pole. -/
theorem continuousAt_sub {u w : ℂ} (hφ : AnalyticAt ℂ φ u) (hψ : AnalyticAt ℂ ψ w)
    (hn : φ u - ψ w ∉ L.lattice) : ContinuousAt (fun x : ℂ × ℂ =>
      (℘[L] (φ x.1 - ψ x.2) + C) * deriv φ x.1 * deriv ψ x.2) (u, w) := by
  have h1 : ∀ {f : ℂ → ℂ}, AnalyticAt ℂ f u → ContinuousAt (fun x : ℂ × ℂ => f x.1) (u, w) :=
    fun hf => hf.continuousAt.comp (f := Prod.fst) continuousAt_fst
  have h2 : ∀ {f : ℂ → ℂ}, AnalyticAt ℂ f w → ContinuousAt (fun x : ℂ × ℂ => f x.2) (u, w) :=
    fun hf => hf.continuousAt.comp (f := Prod.snd) continuousAt_snd
  have h3 : ContinuousAt (fun x : ℂ × ℂ => ℘[L] (φ x.1 - ψ x.2)) (u, w) :=
    ContinuousAt.comp (g := ℘[L]) (f := fun x : ℂ × ℂ => φ x.1 - ψ x.2)
      (L.analyticOnNhd_weierstrassP _ hn).continuousAt ((h1 hφ).sub (h2 hψ))
  exact ((h3.add continuousAt_const).mul (h1 hφ.deriv)).mul (h2 hψ.deriv)

/-- The regular part is continuous near the diagonal. -/
theorem exists_continuousOn_sub (hφ : AnalyticAt ℂ φ 0) (h0 : deriv φ 0 ≠ 0) :
    ∃ r > 0, ∃ E : ℂ → ℂ → ℂ,
      ContinuousOn (Function.uncurry E) (ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r) ∧
      ∀ u ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r, u ≠ w → φ u - φ w ∉ L.lattice ∧
        (℘[L] (φ u - φ w) + C) * deriv φ u * deriv φ w = 1 / (u - w) ^ 2 + E u w := by
  obtain ⟨f, -, -, -, hf, -⟩ := exists_localInverse hφ h0
  have h1 : ∀ᶠ u in 𝓝 0, f (φ u) = u ∧ AnalyticAt ℂ φ u ∧ deriv φ u ≠ 0 :=
    hf.and (hφ.eventually_analyticAt.and (hφ.deriv.continuousAt.eventually_ne h0))
  have h2 : ∀ᶠ x in 𝓝 (0 : ℂ) ×ˢ 𝓝 (0 : ℂ), φ x.1 - φ x.2 ∈ ((L.lattice : Set ℂ) \ {0})ᶜ := by
    have hc : ContinuousAt (fun x : ℂ × ℂ => φ x.1 - φ x.2) (0, 0) :=
      (hφ.continuousAt.comp (f := Prod.fst) continuousAt_fst).sub
        (hφ.continuousAt.comp (f := Prod.snd) continuousAt_snd)
    rw [← nhds_prod_eq]
    refine hc.preimage_mem_nhds ?_
    rw [sub_self]
    exact L.compl_lattice_sdiff_singleton_mem_nhds 0
  obtain ⟨r, hr, h3⟩ := nhds_basis_closedBall.prod_self.eventually_iff.1 (h2.and (h1.prod_mk h1))
  have h4 : ∀ u ∈ closedBall (0 : ℂ) r, ∀ w ∈ closedBall (0 : ℂ) r, u ≠ w →
      φ u - φ w ∉ L.lattice := fun u hu w hw huw hm => by
    obtain ⟨h5, h6, h7⟩ := @h3 (u, w) ⟨hu, hw⟩
    have h8 : φ u - φ w = 0 := by simpa [hm] using h5
    exact huw (h6.1.symm.trans ((congrArg f (sub_eq_zero.1 h8)).trans h7.1))
  have h5 : ∀ u ∈ closedBall (0 : ℂ) r, AnalyticAt ℂ φ u ∧ deriv φ u ≠ 0 := fun u hu =>
    (@h3 (u, u) ⟨hu, hu⟩).2.1.2
  refine (exists_continuousOn_regularPart
    (k := fun u w => (℘[L] (φ u - φ w) + C) * deriv φ u * deriv φ w) hr (fun w hw => ?_)
    (fun w hw u hu huw => ?_) fun x hx => ?_).elim fun E hE => ⟨r, hr, E, hE.1, fun u hu w hw huw =>
      ⟨h4 u (ball_subset_closedBall hu) w (ball_subset_closedBall hw) huw, hE.2 u hu w hw huw⟩⟩
  · obtain ⟨hw1, hw2⟩ := h5 w (ball_subset_closedBall hw)
    obtain ⟨g, hg, hg1⟩ := exists_analyticAt_doublePole hw1 hw2
    have hP : AnalyticAt ℂ (fun u => ℘[L - (0 : ℂ)] (φ u - φ w)) w :=
      AnalyticAt.comp (g := ℘[L - (0 : ℂ)]) (f := fun u => φ u - φ w)
        (by rw [sub_self]; exact L.analyticAt_weierstrassPExcept 0) (hw1.fun_sub analyticAt_const)
    refine ⟨fun u => g u + (℘[L - (0 : ℂ)] (φ u - φ w) + C) * deriv φ u * deriv φ w,
      hg.fun_add (((hP.fun_add analyticAt_const).fun_mul hw1.deriv).fun_mul analyticAt_const), ?_⟩
    filter_upwards [hg1] with u hu
    have hz := L.weierstrassPExcept_add 0 (φ u - φ w)
    simp only [Submodule.coe_zero, sub_zero] at hz
    rw [← hz, ← add_assoc, ← hu]
    ring
  · have hu1 := (h5 u hu).1
    have hP : AnalyticAt ℂ (fun u => ℘[L] (φ u - φ w)) u :=
      AnalyticAt.comp (g := ℘[L]) (f := fun u => φ u - φ w) (L.analyticOnNhd_weierstrassP _
        (h4 u hu w (ball_subset_closedBall hw) huw)) (hu1.fun_sub analyticAt_const)
    exact (((hP.fun_add analyticAt_const).fun_mul hu1.deriv).fun_mul
      analyticAt_const).differentiableAt
  · obtain ⟨hu, hw⟩ := hx
    exact (continuousAt_sub L C (h5 _ (sphere_subset_closedBall hu)).1
      (h5 _ (ball_subset_closedBall hw)).1 (h4 _ (sphere_subset_closedBall hu) _
        (ball_subset_closedBall hw) fun he => (mem_ball.1 hw).ne (he ▸ hu))).continuousWithinAt

end FurtherTheory.GenusOne

end
