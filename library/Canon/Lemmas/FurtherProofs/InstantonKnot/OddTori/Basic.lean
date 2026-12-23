/-
Tori over which a bundle is odd.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Frame
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Plane
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Square
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Odd tori

A torus in a manifold is given by a map of the plane with the periods `(1, 0)` and `(0, 1)`.  A
bundle of quaternion algebras is odd over it if the changes of a frame under the two periods are
conjugations with unit quaternions which anticommute.  Then no section is nearly parallel along the
torus for a connection whose curvature is small there.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOddTorus`: tori over which the bundle is odd.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOddTorus.norm_le`: sections are bounded by their
  covariant derivatives along the torus.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOddTorus.integral_norm_sq_le`: the bound for the
  integrals of the squares.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOddTorus.pi_le_integral_norm_curvatureAlong`:
  the curvature of a connection with a parallel section.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace Real
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsConnectionOn)
open FurtherProofs.PropertyP.Local (formCurvature gaugeForm)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

section Frames

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {φ : P → M}
  {V : P → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- Smooth sections along the map are smooth in a frame. -/
theorem IsFrameAlong.contDiff_symm_apply (hV : F.IsFrameAlong φ V) {f : P → ℍ[ℝ]}
    (hf : ∀ z k, φ z ∈ T.source k → ContDiffAt ℝ ∞ (fun y => F.turn k (φ y) (f y)) z) :
    ContDiff ℝ ∞ fun z => (V z).symm (f z) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have hk := T.mem_source_index (φ z)
  set k := T.index (φ z)
  let b := stdOrthonormalBasis ℝ ℍ[ℝ]
  have h1 (y : P) : (V y).symm (f y) =
      ∑ i, ⟪F.turn k (φ y) (V y (b i)), F.turn k (φ y) (f y)⟫ • b i := by
    conv_lhs => rw [← b.sum_repr' ((V y).symm (f y))]
    refine Finset.sum_congr rfl fun i _ => congrArg (· • b i) ?_
    rw [LinearIsometryEquiv.inner_map_map, ← (V y).inner_map_map,
      LinearIsometryEquiv.apply_symm_apply]
  simp only [h1]
  exact ContDiffAt.sum fun i _ =>
    ((hV.contDiffAt (b i) hk).inner ℝ (hf z _ hk)).smul contDiffAt_const

/-- The form of a connection at a translate. -/
theorem IsFormAt.comp_add {L : P →L[ℝ] ℍ[ℝ]} {z e : P} (h : F.IsFormAt A φ V (z + e) L)
    (he : ∀ z, φ (z + e) = φ z) (hφ : MDifferentiable 𝓘(ℝ, P) I φ) :
    F.IsFormAt A φ (fun y => V (y + e)) z L := by
  refine ⟨h.re_eq_zero, fun {f} hf => ?_⟩
  obtain ⟨D, hD, hDw⟩ := h.exists_hasFDerivAt (f := f) (by rwa [he])
  have h1 := (hasFDerivAt_comp_add_right e).2 hD
  simp only [he, covAlong_add he hφ] at h1 hDw
  exact ⟨D, h1, hDw⟩

end Frames

/-- The map `φ` is a torus over which the bundle is odd: under its two periods a frame changes by
the conjugations with unit quaternions which anticommute. -/
structure IsOddTorus (F : QuaternionBundle T) (φ : ℝ × ℝ → M) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ φ
  apply_add_left (z : ℝ × ℝ) : φ (z + (1, 0)) = φ z
  apply_add_right (z : ℝ × ℝ) : φ (z + (0, 1)) = φ z
  exists_frame : ∃ (V : ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (p q : ℝ × ℝ → ℍ[ℝ]), F.IsFrameAlong φ V ∧
    (Differentiable ℝ p ∧ ∀ z, ‖p z‖ = 1 ∧ ∀ u, V (z + (1, 0)) u = V z (p z * u * (p z)⁻¹)) ∧
    (Differentiable ℝ q ∧ ∀ z, ‖q z‖ = 1 ∧ ∀ u, V (z + (0, 1)) u = V z (q z * u * (q z)⁻¹)) ∧
      ∀ z, p z * q (z + (1, 0)) = -(q z * p (z + (0, 1)))

namespace IsOddTorus

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] {φ : ℝ × ℝ → M}

/-- The integral over a period does not depend on where it begins. -/
private theorem integral_add_eq {g : ℝ → ℝ} (hg : Function.Periodic g 1) (x : ℝ) :
    ∫ s in (0 : ℝ)..1, g (s + x) = ∫ s in (0 : ℝ)..1, g s := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 x,
    Function.Periodic.intervalIntegral_add_eq hg x 0, zero_add]

variable (hφ : F.IsOddTorus φ) (hA : F.IsConnection A)
  (hF : ∫ z in Icc 0 1, ‖F.curvatureAlong A φ z (1, 0) (0, 1)‖ ≤ 1)
  {f : M → ℍ[ℝ]} (hf : F.IsSmooth f) (hf0 : ∀ x, (f x).re = 0)
include hφ hA hf hf0

/-- A connection and a section over an odd torus in a frame over the plane: they are periodic up to
gauge transformations which anticommute. -/
private theorem exists_gaugeForm (x y : ℝ) :
    ∃ (α : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℍ[ℝ]) (p q g : ℝ × ℝ → ℍ[ℝ]), IsConnectionOn α univ ∧
      (Differentiable ℝ p ∧ ∀ z, ‖p z‖ = 1) ∧ (Differentiable ℝ q ∧ ∀ z, ‖q z‖ = 1) ∧
      (∀ t, α (1, t) = gaugeForm p α (0, t)) ∧ (∀ s, α (s, 1) = gaugeForm q α (s, 0)) ∧
      p (0, 0) * q (1, 0) = -(q (0, 0) * p (0, 1)) ∧
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖formCurvature α (s, t) (1, 0) (0, 1)‖ =
        ∫ z in Icc 0 1, ‖F.curvatureAlong A φ z (1, 0) (0, 1)‖ ∧
      ContDiff ℝ 1 g ∧ (g (0, 0)).re = 0 ∧ p (0, 0) * g (1, 0) = g (0, 0) * p (0, 0) ∧
      q (0, 0) * g (0, 1) = g (0, 0) * q (0, 0) ∧ ‖g (0, 0)‖ = ‖f (φ (x, y))‖ ∧ ∀ z w,
        ‖fderiv ℝ g z w + ⁅α z w, g z⁆‖ = ‖F.covAlong A f φ (z + (x, y)) w‖ := by
  obtain ⟨V, p, q, hV, ⟨hp, hp'⟩, ⟨hq, hq'⟩, hpq⟩ := hφ.exists_frame
  obtain ⟨a, ha, haf, hac⟩ := hV.exists_form hA hφ.contMDiff
  have hd := hφ.contMDiff.mdifferentiable (by simp)
  have hl := hφ.apply_add_left
  have hr := hφ.apply_add_right
  have hap (z : ℝ × ℝ) : a (z + (1, 0)) = gaugeForm p a z :=
    ((haf (z + (1, 0))).comp_add hl hd).unique ((haf z).conj (hp z) (.of_forall hp'))
  have haq (z : ℝ × ℝ) : a (z + (0, 1)) = gaugeForm q a z :=
    ((haf (z + (0, 1))).comp_add hr hd).unique ((haf z).conj (hq z) (.of_forall hq'))
  have hg (g : ℝ × ℝ → ℍ[ℝ]) (z : ℝ × ℝ) :
      gaugeForm (fun z => g (z + (x, y))) (fun z => a (z + (x, y))) z =
        gaugeForm g a (z + (x, y)) := by
    rw [gaugeForm, gaugeForm, fderiv_comp_add_right]
  have hfV : ContDiff ℝ ∞ fun z => (V z).symm (f (φ z)) := hV.contDiff_symm_apply fun z k hk =>
    ((hf.contMDiffAt hk).comp z (hφ.contMDiff z)).contDiffAt
  have hV' {g : ℝ × ℝ → ℍ[ℝ]} {e : ℝ × ℝ} (he : ∀ z, φ (z + e) = φ z)
      (hg : ∀ z, ‖g z‖ = 1 ∧ ∀ u, V (z + e) u = V z (g z * u * (g z)⁻¹)) (z : ℝ × ℝ) :
      g z * (V (z + e)).symm (f (φ (z + e))) = (V z).symm (f (φ z)) * g z := by
    have h0 : g z ≠ 0 := norm_ne_zero_iff.1 (by simp [(hg z).1])
    rw [he, symm_eq_of_conj h0 (hg z).2, mul_assoc (g z)⁻¹, mul_inv_cancel_left₀ h0]
  refine ⟨fun z => a (z + (x, y)), fun z => p (z + (x, y)), fun z => q (z + (x, y)),
    fun z => (V (z + (x, y))).symm (f (φ (z + (x, y)))),
    ⟨(ha.comp (contDiff_id.add contDiff_const)).contDiffOn, fun _ v _ => (haf _).re_eq_zero v⟩,
    ⟨hp.comp (differentiable_id.add_const _), fun z => (hp' _).1⟩,
    ⟨hq.comp (differentiable_id.add_const _), fun z => (hq' _).1⟩, fun t => ?_, fun s => ?_, ?_, ?_,
    (hfV.comp (contDiff_id.add contDiff_const)).of_le (by simp), ?_, ?_, ?_, ?_, fun z w => ?_⟩
  · rw [hg, ← hap]
    exact congrArg a (by ext <;> simp [add_comm])
  · rw [hg, ← haq]
    exact congrArg a (by ext <;> simp [add_comm])
  · simpa [add_comm] using hpq (x, y)
  · have h2 (z : ℝ × ℝ) : ‖formCurvature (fun z => a (z + (x, y))) z (1, 0) (0, 1)‖ =
        ‖F.curvatureAlong A φ (z + (x, y)) (1, 0) (0, 1)‖ := by
      have h3 := hac (z + (x, y)) (1, 0) (0, 1)
      rw [formCurvature] at h3 ⊢
      rw [fderiv_comp_add_right, h3, LinearIsometryEquiv.norm_map]
    rw [setIntegral_unitSquare (continuous_norm_curvatureAlong hA hφ.contMDiff _ _)]
    simp only [h2, Prod.mk_add_mk]
    have h3 (s : ℝ) := integral_add_eq (g := fun t => ‖F.curvatureAlong A φ (s, t) (1, 0) (0, 1)‖)
      (fun t => by simpa using congrArg norm (curvatureAlong_add hr hd (s, t) (1, 0) (0, 1))) y
    simp only [h3]
    exact integral_add_eq (g := fun s => ∫ t in (0 : ℝ)..1,
      ‖F.curvatureAlong A φ (s, t) (1, 0) (0, 1)‖) (fun s => intervalIntegral.integral_congr
        fun t _ => by simpa using congrArg norm (curvatureAlong_add hl hd (s, t) (1, 0) (0, 1))) x
  · rw [← re_apply_of_map_mul (hV.map_mul _), LinearIsometryEquiv.apply_symm_apply, hf0]
  · simpa [add_comm] using hV' hl hp' (x, y)
  · simpa [add_comm] using hV' hr hq' (x, y)
  · simp
  · obtain ⟨D, hD, h⟩ := (haf (z + (x, y))).exists_hasFDerivAt (hf.isDiffAt _)
    rw [fderiv_comp_add_right (f := fun z => (V z).symm (f (φ z))), hD.fderiv, h,
      LinearIsometryEquiv.norm_map]

/-- **The curvature along an odd torus** of a connection with a parallel section. -/
theorem pi_le_integral_norm_curvatureAlong (h : F.covForm A f = 0) {z : ℝ × ℝ} (hz : f (φ z) ≠ 0) :
    π ≤ ∫ z in Icc 0 1, ‖F.curvatureAlong A φ z (1, 0) (0, 1)‖ := by
  obtain ⟨α, p, q, g, hα, ⟨hp, hp1⟩, ⟨hq, hq1⟩, hαp, hαq, hpq, hF, hg, hg0, hgp, hgq, hgf, hgc⟩ :=
    hφ.exists_gaugeForm hA hf hf0 z.1 z.2
  rw [← hF]
  refine pi_le_of_gaugeForm hα hp hq hp1 hq1 hαp hαq hpq hg hg0 hgp hgq ?_ fun z w => ?_
  · rwa [← norm_ne_zero_iff, hgf, norm_ne_zero_iff]
  · rw [← norm_eq_zero, hgc, covAlong, h]
    simp [MetricFrame.value]

include hF

/-- **Sections along an odd torus** on which the curvature is small. -/
theorem norm_le (x y : ℝ) : ‖f (φ (x, y))‖ ≤
    (∫ s in (0 : ℝ)..1, ‖F.covAlong A f φ (s, y) (1, 0)‖) +
      ∫ t in (0 : ℝ)..1, ‖F.covAlong A f φ (x, t) (0, 1)‖ := by
  obtain ⟨α, p, q, g, hα, ⟨hp, hp1⟩, ⟨hq, hq1⟩, hαp, hαq, hpq, hF', hg, hg0, hgp, hgq, hgf, hgc⟩ :=
    hφ.exists_gaugeForm hA hf hf0 x y
  have hd := hφ.contMDiff.mdifferentiable (by simp)
  have h1 := norm_le_of_gaugeForm hα hp hq hp1 hq1 hαp hαq hpq hg hg0 hgp hgq (hF'.trans_le hF)
  simp only [hgc, hgf, Prod.mk_add_mk, zero_add] at h1
  refine h1.trans (le_of_eq (congrArg₂ (· + ·) ?_ ?_))
  · exact integral_add_eq (g := fun s => ‖F.covAlong A f φ (s, y) (1, 0)‖) (fun s => by
      simpa using congrArg norm (covAlong_add hφ.apply_add_left hd (s, y) (1, 0))) x
  · exact integral_add_eq (g := fun t => ‖F.covAlong A f φ (x, t) (0, 1)‖) (fun t => by
      simpa using congrArg norm (covAlong_add hφ.apply_add_right hd (x, t) (0, 1))) y

/-- **Squares of sections along an odd torus** on which the curvature is small. -/
theorem integral_norm_sq_le : ∫ z in Icc 0 1, ‖f (φ z)‖ ^ 2 ≤ 2 * ∫ z in Icc 0 1,
    (‖F.covAlong A f φ z (1, 0)‖ ^ 2 + ‖F.covAlong A f φ z (0, 1)‖ ^ 2) :=
  setIntegral_sq_le_unitSquare (hf.continuous_norm.comp hφ.contMDiff.continuous)
    (continuous_norm_covAlong hA hφ.contMDiff hf _) (continuous_norm_covAlong hA hφ.contMDiff hf _)
    (fun _ => norm_nonneg _) (hφ.norm_le hA hF hf hf0)

end IsOddTorus

end FurtherProofs.InstantonKnot.QuaternionBundle
