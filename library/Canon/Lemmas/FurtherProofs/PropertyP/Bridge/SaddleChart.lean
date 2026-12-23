/-
A chart of an annulus times an interval in a collar of a surface.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Port.Manifold.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Handle
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SheetPair
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.SaddleBand
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A chart next to a saddle

The coordinates of a torus with two marked points in a surface, and a collar of the surface, give a
chart of the product of an annulus and an interval.

## Main definitions

* `FurtherProofs.PropertyP.IsMarkedTorus p`: the coordinates of the torus.
* `FurtherProofs.PropertyP.collarChart J p`: coordinates of the product of the torus and the line.
* `FurtherProofs.PropertyP.bandChart J p`: coordinates of the product of a band and an interval.
* `FurtherProofs.PropertyP.saddleChart J p`: the chart.

## Main results

* `FurtherProofs.PropertyP.saddleChart_exp`
* `FurtherProofs.PropertyP.injOn_saddleChart`
* `FurtherProofs.PropertyP.isLocalDiffeomorphAt_saddleChart`
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The map `p` gives the coordinates of a torus with two marked points and a hole. -/
structure IsMarkedTorus (p : ℂ → S) : Prop where
  isLocalDiffeomorphAt {z : ℂ} : z ∈ markedPlane → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ p z
  eq_iff {z z' : ℂ} : z ∈ markedPlane → z' ∈ markedPlane →
    (p z = p z' ↔ ∃ m n : ℤ, z' = z + ⟨m, n⟩)

/-- The coordinates of the product of the torus and a line. -/
def collarChart (J : S × ℝ → N) (p : ℂ → S) (q : ℂ × ℝ) : N := J (p q.1, q.2)

/-- The product of the band next to the saddle and an interval. -/
def bandChart (J : S × ℝ → N) (p : ℂ → S) (q : ℂ × ℝ) : N :=
  collarChart J p (saddleBand q.1, 3 / 2 * q.2)

/-- The chart of an annulus times an interval. -/
def saddleChart (J : S × ℝ → N) (p : ℂ → S) (y : ℂ × ℝ) : N :=
  bandChart J p (Complex.log y.1, y.2)

variable {J : S × ℝ → N} {p : ℂ → S} {ρ : ℝ} {g : S → ℂ} {B E : N → ℂ}

theorem IsMarkedTorus.isLocalDiffeomorphAt_collarChart (hp : IsMarkedTorus p)
    (hJ : IsSheetPair ρ g J B E) {q : ℂ × ℝ} (hq : q.1 ∈ markedPlane) (hq' : q.2 ∈ Ioo (-ρ) ρ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (collarChart J p) q := by
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map p id) (q.1, q.2) :=
    (hp.isLocalDiffeomorphAt hq).prodMap' ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph q.2)
  have h2 := h1.comp (K := 𝓡 3) (P := N) (g := J) (hJ.isLocalDiffeomorphAt (p q.1) hq')
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2

/-- The band in the product. -/
private theorem isLocalDiffeomorph_band (q : ℂ × ℝ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ)
    𝓘(ℝ, ℂ × ℝ) ∞ (fun q : ℂ × ℝ => (saddleBand q.1, 3 / 2 * q.2)) q := by
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 3 / 2 * t) q.2 :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (3 / 2 : ℝ) (by norm_num)) :
      ℝ ≃L[ℝ] ℝ).toDiffeomorph.isLocalDiffeomorph q.2
  have h2 := (isLocalDiffeomorph_saddleBand q.1).prodMap' h1
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2

/-- The exponential map in the product. -/
private theorem isLocalDiffeomorph_expMap (q : ℂ × ℝ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ)
    𝓘(ℝ, ℂ × ℝ) ∞ (fun q : ℂ × ℝ => (Complex.exp q.1, q.2)) q := by
  have h2 := (Manifold.isLocalDiffeomorphAt_of_analyticAt (f := Complex.exp) (z := q.1)
    (by fun_prop) (by rw [Complex.deriv_exp]; exact Complex.exp_ne_zero _)).prodMap'
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph q.2)
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2

theorem mem_Ioo_of_handleBox {t : ℝ} (ht : |t| < 4) (hρ : 2 * Real.pi ≤ ρ) :
    3 / 2 * t ∈ Ioo (-ρ) ρ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have h3 := Real.pi_gt_three
  exact ⟨by linarith, by linarith⟩

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem IsMarkedTorus.saddleChart_exp (hp : IsMarkedTorus p) (J : S × ℝ → N) {w : ℂ}
    (hw : |w.re| < 4) (t : ℝ) :
    saddleChart J p (Complex.exp w, t) = bandChart J p (w, t) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (Complex.exp_log (Complex.exp_ne_zero w))
  have h1 := (hp.eq_iff (saddleBand_mem hw) (z' := saddleBand (Complex.log (Complex.exp w)))
    (saddleBand_mem (by simpa [hk] using hw))).2 ⟨0, k, by rw [hk, saddleBand_add, Int.cast_zero]⟩
  rw [saddleChart, bandChart, bandChart, collarChart, collarChart, h1]

theorem IsMarkedTorus.injOn_saddleChart (hp : IsMarkedTorus p) (hJ : IsSheetPair ρ g J B E)
    (hρ : 2 * Real.pi ≤ ρ) : InjOn (saddleChart J p) handleBox := by
  rintro ⟨ζ, t⟩ ⟨h0, h1, h2⟩ ⟨ζ', t'⟩ ⟨h0', h1', h2'⟩ h
  have h3 := hJ.injOn ⟨mem_univ _, mem_Ioo_of_handleBox h2 hρ⟩
    ⟨mem_univ _, mem_Ioo_of_handleBox h2' hρ⟩ h
  obtain rfl : t = t' := by
    have : 3 / 2 * t = 3 / 2 * t' := congrArg Prod.snd h3
    linarith
  have h4 : |(Complex.log ζ).re| < 4 := by rwa [Complex.log_re]
  have h5 : |(Complex.log ζ').re| < 4 := by rwa [Complex.log_re]
  obtain ⟨m, n, h6⟩ := (hp.eq_iff (saddleBand_mem h4) (saddleBand_mem h5)).1 (congrArg Prod.fst h3)
  have h7 := congrArg Complex.exp (eq_of_saddleBand_eq_add h4 h5 h6)
  rw [Complex.exp_log h0', Complex.exp_add, Complex.exp_log h0, Complex.exp_int_mul_two_pi_mul_I,
    mul_one] at h7
  exact Prod.ext h7.symm rfl

theorem IsMarkedTorus.isLocalDiffeomorphAt_bandChart (hp : IsMarkedTorus p)
    (hJ : IsSheetPair ρ g J B E) (hρ : 2 * Real.pi ≤ ρ) {q : ℂ × ℝ} (hq : |q.1.re| < 4)
    (hq' : |q.2| < 4) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (bandChart J p) q :=
  (isLocalDiffeomorph_band q).comp (K := 𝓡 3) (P := N) (hp.isLocalDiffeomorphAt_collarChart hJ
    (q := (saddleBand q.1, 3 / 2 * q.2)) (saddleBand_mem hq) (mem_Ioo_of_handleBox hq' hρ))

theorem IsMarkedTorus.isLocalDiffeomorphAt_saddleChart (hp : IsMarkedTorus p)
    (hJ : IsSheetPair ρ g J B E) (hρ : 2 * Real.pi ≤ ρ) {y : ℂ × ℝ} (hy : y ∈ handleBox) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (saddleChart J p) y := by
  obtain ⟨h0, h1, h2⟩ := hy
  have h3 : |(Complex.log y.1).re| < 4 := by rwa [Complex.log_re]
  have h4 := hp.isLocalDiffeomorphAt_bandChart hJ hρ (q := (Complex.log y.1, y.2)) h3 h2
  have h5 := (isLocalDiffeomorph_expMap (Complex.log y.1, y.2)).of_comp_localInverse (K := 𝓡 3)
    (h := saddleChart J p) (h4.congr_of_eventuallyEq ?_)
  · simpa only [Complex.exp_log h0] using h5
  · have h6 : ContinuousAt (fun q : ℂ × ℝ => |q.1.re|) (Complex.log y.1, y.2) := by fun_prop
    filter_upwards [h6.eventually (gt_mem_nhds h3)] with q hq
    exact hp.saddleChart_exp J hq q.2

end FurtherProofs.PropertyP
