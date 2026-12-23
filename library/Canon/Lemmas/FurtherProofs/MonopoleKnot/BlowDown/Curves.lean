/-
Smooth maps of pairs along smooth curves of pairs.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Families
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The chain rule along curves of pairs

A smooth curve `z` of pairs is `z 0 + t w t` for a smooth curve `w`.  So a map that takes smooth
families to smooth families has along `z` the derivative that it has along the tangent line.

## Main results

* `FurtherProofs.MonopoleKnot.IsSmoothFamily.exists_eq_add_smul`: division by the time.
* `FurtherProofs.MonopoleKnot.IsSmoothMap.hasDerivAt_comp`: the chain rule.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The mean over the unit interval of a smooth function at scaled times is smooth. -/
theorem contMDiff_integral_scaled [IsManifold (𝓡 3) ∞ Y] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {g : ℝ × Y → V} (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ g) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞
      fun p : ℝ × Y => ∫ s in (0 : ℝ)..1, g (p.1 * s, p.2) := by
  rintro ⟨t₀, y₀⟩
  set φ := extChartAt (𝓡 3) y₀
  have hT : IsOpen φ.target := isOpen_extChartAt_target_of_boundaryless y₀
  have hmap : ContMDiffOn 𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ => (q.1.1 * q.2, φ.symm q.1.2))
      ((univ ×ˢ φ.target) ×ˢ univ) :=
    ((contDiff_fst.fst.mul contDiff_snd).contMDiff.contMDiffOn).prodMk
      ((contMDiffOn_extChartAt_symm y₀).comp contDiff_fst.snd.contMDiff.contMDiffOn
        fun q hq => hq.1.2)
  have hint : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      ∫ s in (0 : ℝ)..1, g (p.1 * s, φ.symm p.2)) (univ ×ˢ φ.target) :=
    ParametricInterval.contDiffOn_integral (isOpen_univ.prod hT)
      (f := fun q : (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ => g (q.1.1 * q.2, φ.symm q.1.2))
      (contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn hmap))
  have hchart : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      (fun p : ℝ × Y => (p.1, φ p.2)) (univ ×ˢ (chartAt _ y₀).source) :=
    contMDiff_fst.contMDiffOn.prodMk_space ((contMDiffOn_extChartAt (x := y₀)).comp
      contMDiff_snd.contMDiffOn fun p hp => hp.2)
  have hsrc : ∀ y ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) y₀).source, y ∈ φ.source := fun y hy => by
    rwa [extChartAt_source]
  refine ((hint.contMDiffOn.comp hchart fun p hp =>
    ⟨trivial, φ.map_source (hsrc _ hp.2)⟩).congr fun p hp => ?_).contMDiffAt
      ((isOpen_univ.prod (chartAt _ y₀).open_source).mem_nhds ⟨trivial, mem_chart_source _ y₀⟩)
  simp only [Function.comp_apply, φ.left_inv (hsrc _ hp.2)]

/-- A smooth function of time and point is its value at time zero plus the time times a smooth
function, whose value at time zero is the derivative. -/
theorem exists_eq_add_smul [IsManifold (𝓡 3) ∞ Y] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {f : ℝ × Y → V}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ f) :
    ∃ w : ℝ × Y → V, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ w ∧
      ∀ t y, f (t, y) = f (0, y) + t • w (t, y) := by
  have hd := contMDiff_deriv_family (F := fun t y => f (t, y)) hf
  refine ⟨_, contMDiff_integral_scaled hd, fun t y => ?_⟩
  have h1 : ContDiff ℝ ∞ fun s => f (s, y) :=
    (hf.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have h2 := intervalIntegral.integral_deriv_eq_sub (a := 0) (b := t)
    (fun s _ => h1.differentiable (by simp) s)
    ((h1.continuous_deriv (by simp)).intervalIntegrable _ _)
  rw [intervalIntegral.smul_integral_comp_mul_left (f := fun s => deriv (fun s => f (s, y)) s),
    mul_zero, mul_one, h2]
  abel

/-- The velocity of a path of pairs. -/
theorem timeDeriv_one {Y : Type*} (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) : timeDeriv 1 z t =
    (fun y => deriv (fun s => (z s).1 y) t, fun y => deriv (fun s => (z s).2 y) t) := by
  simp only [timeDeriv, iteratedDeriv_one]

/-- A smooth path of pairs has a velocity at each point. -/
theorem hasDerivAt_timeDeriv {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (t : ℝ)
    (y : Y) : HasDerivAt (fun s => (z s).1 y) ((timeDeriv 1 z t).1 y) t ∧
      HasDerivAt (fun s => (z s).2 y) ((timeDeriv 1 z t).2 y) t := by
  have h := contDiff_of_isSmoothFamily hz y
  rw [timeDeriv_one]
  exact ⟨(h.1.differentiable (by simp) t).hasDerivAt, (h.2.differentiable (by simp) t).hasDerivAt⟩

variable [IsManifold (𝓡 3) ∞ Y] {z : ℝ → MonopoleFloer.Field Y}

/-- **Division by the time.**  A smooth path `z` of pairs is `z 0 + t w t` for a smooth path `w`
that starts at the velocity. -/
theorem exists_isSmoothFamily_eq_add_smul (hz : IsSmoothFamily z) :
    ∃ w : ℝ → MonopoleFloer.Field Y, IsSmoothFamily w ∧ (∀ t, z t = z 0 + t • w t) ∧
      w 0 = timeDeriv 1 z 0 := by
  obtain ⟨a, ha, h1⟩ := exists_eq_add_smul hz.1
  obtain ⟨ψ, hψ, h2⟩ := exists_eq_add_smul hz.2
  set w : ℝ → MonopoleFloer.Field Y := fun t => (fun y => a (t, y), fun y => ψ (t, y)) with hw
  have hws : IsSmoothFamily w := ⟨ha, hψ⟩
  refine ⟨w, hws, fun t => Prod.ext (funext fun y => h1 t y) (funext fun y => h2 t y), ?_⟩
  have h3 : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : ℝ → V} {v : V},
      (∀ t, f t = f 0 + t • g t) → ContDiff ℝ ∞ g → HasDerivAt f v 0 → g 0 = v :=
    fun {V} _ _ {f g v} hfg hg hv => by
      have h := ((hasDerivAt_id (0 : ℝ)).smul (hg.differentiable (by simp) 0).hasDerivAt).const_add
        (f 0)
      refine ((h.congr_of_eventuallyEq (Filter.Eventually.of_forall hfg)).congr_deriv ?_).unique hv
      simp
  have hc := contDiff_of_isSmoothFamily hws
  have hv := hasDerivAt_timeDeriv hz 0
  exact Prod.ext (funext fun y => h3 (fun t => h1 t y) (hc y).1 (hv y).1)
    (funext fun y => h3 (fun t => h2 t y) (hc y).2 (hv y).2)

/-- A path of pairs moved in time. -/
theorem isSmoothFamily_shift {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) (t : ℝ) : IsSmoothFamily fun s => z (s + t) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y =>
      (p.1 + t, p.2) := (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
  exact ⟨hz.1.comp h, hz.2.comp h⟩

/-- The velocity of a path moved in time. -/
theorem timeDeriv_shift {Y : Type*} (z : ℝ → MonopoleFloer.Field Y) (t s : ℝ) :
    timeDeriv 1 (fun s => z (s + t)) s = timeDeriv 1 z (s + t) := by
  simp only [timeDeriv_one]
  exact Prod.ext (funext fun y => deriv_comp_add_const (fun s => (z s).1 y) t s)
    (funext fun y => deriv_comp_add_const (fun s => (z s).2 y) t s)

/-- **The chain rule.**  Along a smooth path of pairs a smooth map has the derivative that it has
along the velocity of the path. -/
theorem IsSmoothMap.hasDerivAt_comp {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : IsSmoothMap q) (hz : IsSmoothFamily z) (t : ℝ) (y : Y) :
    HasDerivAt (fun s => (q (z s)).1 y) ((fieldDerivative q ![timeDeriv 1 z t] (z t)).1 y) t ∧
      HasDerivAt (fun s => (q (z s)).2 y) ((fieldDerivative q ![timeDeriv 1 z t] (z t)).2 y) t := by
  obtain ⟨w, hw, h1, h2⟩ := exists_isSmoothFamily_eq_add_smul (isSmoothFamily_shift hz t)
  simp only [timeDeriv_shift, zero_add] at h1 h2
  set Z : (Fin 2 → ℝ) → MonopoleFloer.Field Y := fun p => z t + p 0 • w (p 1) with hZ
  have hp : ∀ i, ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (Fin 2 → ℝ) × Y => p.1 i :=
    fun i => (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).contMDiff.comp contMDiff_fst
  have hx : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (z t).1 ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (z t).2 := by
    have h : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => (t, y) :=
      contMDiff_const.prodMk contMDiff_id
    exact ⟨hz.1.comp h, hz.2.comp h⟩
  have hZs : IsSmoothFamily Z :=
    ⟨(hx.1.comp contMDiff_snd).add ((hp 0).smul (hw.1.comp ((hp 1).prodMk contMDiff_snd))),
      (hx.2.comp contMDiff_snd).add ((hp 0).smul (hw.2.comp ((hp 1).prodMk contMDiff_snd)))⟩
  have hc := contDiff_of_isSmoothFamily (hq 2 Z hZs) y
  have e1 : ∀ s : ℝ, Z ![s, s] = z (s + t) := fun s => by simp [hZ, h1 s]
  have e2 : ∀ s : ℝ, Z ![s, 0] = z t + s • timeDeriv 1 z t := fun s => by simp [hZ, h2]
  have e3 : ∀ s : ℝ, Z ![0, s] = Z 0 := fun s => by simp [hZ]
  have h3 := hasDerivAt_diagonal (hc.1.differentiable (by simp) 0) fun s => by rw [e3]
  have h4 := hasDerivAt_diagonal (hc.2.differentiable (by simp) 0) fun s => by rw [e3]
  simp only [e1, e2] at h3 h4
  rw [← sub_self t] at h3 h4
  have h5 := h3.comp_sub_const t t
  have h6 := h4.comp_sub_const t t
  simp only [sub_add_cancel, sub_self] at h5 h6
  exact ⟨h5, h6⟩

end FurtherProofs.MonopoleKnot
