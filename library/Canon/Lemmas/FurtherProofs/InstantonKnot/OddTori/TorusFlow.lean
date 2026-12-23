/-
Tori which are the orbits of a flow along two parallel fields.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SlowLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.LoopGauge

/-!
# Flows of tori with odd orbits

On a manifold with a parallel frame let a torus act along two fields of the frame.  If a bundle of
quaternion algebras is odd over the orbits, then the covariant derivatives along these two fields
bound all imaginary sections, for each connection whose curvature is small on the two fields.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.IsTorusFlow T i j ℓ ℓ' θ`: the action.
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasOddOrbits F i j ℓ ℓ' θ`: the bundle is odd over
  the orbits.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsTorusFlow.integral_eq`: means over the orbits.
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasOddOrbits.integral_norm_sq_le`: the bound.
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasOddOrbits.eq_zero`: there are no harmonic pairs
  along the orbits.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {i j : Fin n} {ℓ ℓ' : ℝ} {θ : ℝ × ℝ → M → M}

/-- The maps `θ z` are the flow of the `i`-th and the `j`-th field of the frame, for the times
`z.1 * ℓ` and `z.2 * ℓ'`, and preserve the volume. -/
structure MetricFrame.IsTorusFlow (T : MetricFrame I M n) (i j : Fin n) (ℓ ℓ' : ℝ)
    (θ : ℝ × ℝ → M → M) : Prop where
  continuous : Continuous fun p : (ℝ × ℝ) × M => θ p.1 p.2
  measurePreserving (z : ℝ × ℝ) : MeasurePreserving (θ z) T.volume T.volume
  mfderiv_apply (x : M) (z v : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z => θ z x) z v =
    (v.1 * ℓ) • T.frame i (θ z x) + (v.2 * ℓ') • T.frame j (θ z x)

namespace MetricFrame.IsTorusFlow

variable [BoundarylessManifold I M] [CompactSpace M] (hθ : T.IsTorusFlow i j ℓ ℓ' θ) {h : M → ℝ}
  (hh : Continuous h)
include hθ hh

/-- Continuous functions on the torus and the manifold. -/
theorem integrable_prod : Integrable (fun p : M × (ℝ × ℝ) => h (θ p.2 p.1))
    (T.volume.prod (MeasureTheory.volume.restrict (Icc 0 1))) := by
  obtain ⟨C, hC⟩ := (isCompact_range hh).isBounded.exists_norm_le
  have h1 : IsFiniteMeasure (MeasureTheory.volume.restrict (Icc (0 : ℝ × ℝ) 1)) :=
    ⟨by simp [volume_unitSquare]⟩
  exact (integrable_const C).mono'
    (hh.comp (hθ.continuous.comp continuous_swap)).aestronglyMeasurable
    (ae_of_all _ fun p => hC _ ⟨_, rfl⟩)

/-- **The mean over the orbits.** -/
theorem integral_eq : ∫ x, (∫ z in Icc 0 1, h (θ z x)) ∂T.volume = ∫ x, h x ∂T.volume := by
  have h1 (z : ℝ × ℝ) : ∫ x, h (θ z x) ∂T.volume = ∫ x, h x ∂T.volume := by
    have h2 := hθ.measurePreserving z
    conv_rhs => rw [← h2.map_eq]
    exact (integral_map h2.measurable.aemeasurable hh.aestronglyMeasurable).symm
  rw [integral_integral_swap (hθ.integrable_prod hh)]
  simp [h1, measureReal_def, volume_unitSquare]

end MetricFrame.IsTorusFlow

/-- The orbits of the flow `θ` along two fields of a parallel frame are tori over which the bundle
is odd. -/
structure QuaternionBundle.HasOddOrbits (F : QuaternionBundle T) (i j : Fin n) (ℓ ℓ' : ℝ)
    (θ : ℝ × ℝ → M → M) : Prop where
  isParallel : T.IsParallel
  isTorusFlow : T.IsTorusFlow i j ℓ ℓ' θ
  isOddTorus (x : M) : F.IsOddTorus fun z => θ z x

namespace QuaternionBundle

variable [BoundarylessManifold I M] [CompactSpace M] {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {δ : ℝ} {f g : M → ℍ[ℝ]}

/-- **Sections are bounded by their derivatives along the orbits**, if the curvature is small. -/
theorem HasOddOrbits.integral_norm_sq_le (h : F.HasOddOrbits i j ℓ ℓ' θ) (hA : F.IsConnection A)
    (hδ : ∀ x, ‖F.curvature A i j x‖ ≤ δ) (hℓ : |ℓ * ℓ'| * δ ≤ 1) (hf : F.IsSmooth f)
    (hf0 : ∀ x, (f x).re = 0) : ∫ x, ‖f x‖ ^ 2 ∂T.volume ≤
      2 * ∫ x, (ℓ ^ 2 * ‖F.covForm A f x i‖ ^ 2 + ℓ' ^ 2 * ‖F.covForm A f x j‖ ^ 2) ∂T.volume := by
  have hθ := h.isTorusFlow
  have h1 {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : M) (z v : ℝ × ℝ)
      (a : PiLp 2 fun _ : Fin n => V) :
      T.value a (θ z x) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z => θ z x) z v) =
        (v.1 * ℓ) • a i + (v.2 * ℓ') • a j := by
    rw [hθ.mfderiv_apply, map_add, map_smul, map_smul, T.value_frame, T.value_frame]
  set g : M → ℝ := fun x => ℓ ^ 2 * ‖F.covForm A f x i‖ ^ 2 + ℓ' ^ 2 * ‖F.covForm A f x j‖ ^ 2
  have hg : Continuous g := by
    have h2 (i : Fin n) : Continuous fun x => ‖F.covForm A f x i‖ :=
      ((h.isParallel.isParallel_proj F.toMetricBundle i).isSmooth
        (isSmooth_covForm hA.1 hf)).continuous_norm
    fun_prop
  have h2 (x : M) (z : ℝ × ℝ) : ‖F.covAlong A f (fun z => θ z x) z (1, 0)‖ ^ 2 +
      ‖F.covAlong A f (fun z => θ z x) z (0, 1)‖ ^ 2 = g (θ z x) := by
    rw [covAlong, covAlong, h1, h1]
    simp [g, norm_smul, mul_pow]
  have hf2 : Continuous fun x => ‖f x‖ ^ 2 := hf.continuous_norm.pow 2
  rw [← hθ.integral_eq hf2, ← hθ.integral_eq hg, ← integral_const_mul]
  refine integral_mono (hθ.integrable_prod hf2).integral_prod_left
    ((hθ.integrable_prod hg).integral_prod_left.const_mul 2) fun x => ?_
  refine ((h.isOddTorus x).integral_norm_sq_le hA ?_ hf hf0).trans_eq (by simp only [h2])
  have h3 (z : ℝ × ℝ) : ‖F.curvatureAlong A (fun z => θ z x) z (1, 0) (0, 1)‖ ≤ 1 := by
    rw [curvatureAlong, h1, h1]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (hδ (θ z x)) (abs_nonneg _)).trans hℓ)
    simp [norm_smul, abs_mul, curvatureForm_apply]
    ring
  refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const (C := 1)
    (by simp [volume_unitSquare]) fun z _ => by simpa using h3 z).trans_eq ?_)
  simp [measureReal_def, volume_unitSquare]

variable [T2Space M]

/-- The derivatives of a harmonic pair along two fields of a parallel frame. -/
private theorem integral_norm_sq_covForm_le (hT : T.IsParallel) (hA : F.IsConnection A)
    (hδ : ∀ x, ‖F.curvature A i j x‖ ≤ δ) (hf : F.IsSmooth f) (hg : F.IsSmooth g)
    (h1 : ∀ x, F.covForm A f x i = -F.covForm A g x j)
    (h2 : ∀ x, F.covForm A f x j = F.covForm A g x i) :
    ∫ x, (‖F.covForm A f x i‖ ^ 2 + ‖F.covForm A f x j‖ ^ 2) ∂T.volume ≤
      δ * ∫ x, (‖f x‖ ^ 2 + ‖g x‖ ^ 2) ∂T.volume := by
  set G := F.recentre hA.1
  have hG (f : M → ℍ[ℝ]) (x : M) (i : Fin n) : F.covForm A f x i = G.deriv i f x :=
    (deriv_recentre hA.1 i f x).symm
  have hd {f : M → ℍ[ℝ]} (hf : G.IsSmooth f) (i : Fin n) : G.IsSmooth (G.deriv i f) :=
    hT.isSmooth_deriv G.toMetricBundle hf i
  have hc {f g : M → ℍ[ℝ]} (hf : G.IsSmooth f) (hg : G.IsSmooth g) :
      Integrable (fun x => ⟪f x, g x⟫) T.volume :=
    (hf.contMDiff_inner hg).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h3 (x : M) : ‖F.covForm A f x i‖ ^ 2 + ‖F.covForm A f x j‖ ^ 2 =
      ⟪G.deriv j f x, G.deriv i g x⟫ - ⟪G.deriv i f x, G.deriv j g x⟫ := by
    rw [← hG, ← hG, ← hG, ← hG, ← h2, ← neg_eq_iff_eq_neg.2 (h1 x), inner_neg_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have h4 (x : M) : ⟪G.deriv j (G.deriv i f) x, g x⟫ - ⟪G.deriv i (G.deriv j f) x, g x⟫ ≤
      δ * (‖f x‖ ^ 2 + ‖g x‖ ^ 2) := by
    rw [← inner_sub_left, hT.deriv_deriv_sub G.toMetricBundle hf, curvatureMap_recentre,
      F.curvature_swap]
    have h5 : ‖⁅-F.curvature A i j x, f x⁆‖ ≤ 2 * (δ * ‖f x‖) := by
      refine (PropertyP.Local.norm_lie_le _ _).trans ?_
      rw [norm_neg]
      have := hδ x
      gcongr
    have h6 : 0 ≤ δ := (norm_nonneg _).trans (hδ x)
    nlinarith [real_inner_le_norm ⁅-F.curvature A i j x, f x⁆ (g x),
      mul_le_mul_of_nonneg_right h5 (norm_nonneg (g x)), mul_nonneg h6 (sq_nonneg (‖f x‖ - ‖g x‖))]
  simp only [h3]
  rw [integral_sub (hc (hd hf j) (hd hg i)) (hc (hd hf i) (hd hg j)), ← integral_const_mul,
    ← neg_eq_iff_eq_neg.2 (hT.integral_inner_deriv G.toMetricBundle (hd hf j) hg i),
    ← neg_eq_iff_eq_neg.2 (hT.integral_inner_deriv G.toMetricBundle (hd hf i) hg j)]
  refine le_trans (le_of_eq ?_) (integral_mono
    ((hc (hd (hd hf i) j) hg).sub (hc (hd (hd hf j) i) hg))
    ((((hf.continuous_norm.pow 2).add (hg.continuous_norm.pow 2)).const_mul
      δ).integrable_of_hasCompactSupport (.of_compactSpace _)) h4)
  refine Eq.trans ?_ (integral_sub (hc (hd (hd hf i) j) hg) (hc (hd (hd hf j) i) hg)).symm
  ring

/-- **There are no harmonic pairs** along the orbits, if the curvature is small. -/
theorem HasOddOrbits.eq_zero (h : F.HasOddOrbits i j ℓ ℓ' θ) (hA : F.IsConnection A)
    (hδ : ∀ x, ‖F.curvature A i j x‖ ≤ δ) (hℓ : 4 * (ℓ ^ 2 + ℓ' ^ 2) * δ < 1) (hf : F.IsSmooth f)
    (hg : F.IsSmooth g) (hf0 : ∀ x, (f x).re = 0) (hg0 : ∀ x, (g x).re = 0)
    (h1 : ∀ x, F.covForm A f x i = -F.covForm A g x j)
    (h2 : ∀ x, F.covForm A f x j = F.covForm A g x i) : f = 0 ∧ g = 0 := by
  have hi {f : M → ℍ[ℝ]} (hf : F.IsSmooth f) : Integrable (fun x => ‖f x‖ ^ 2) T.volume :=
    (hf.continuous_norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have key {f g : M → ℍ[ℝ]} (hf : F.IsSmooth f) (hf0 : ∀ x, (f x).re = 0) (hg : F.IsSmooth g)
      (h1 : ∀ x, F.covForm A f x i = -F.covForm A g x j)
      (h2 : ∀ x, F.covForm A f x j = F.covForm A g x i) : ∫ x, ‖f x‖ ^ 2 ∂T.volume ≤
        2 * (ℓ ^ 2 + ℓ' ^ 2) * δ * (∫ x, ‖f x‖ ^ 2 ∂T.volume + ∫ x, ‖g x‖ ^ 2 ∂T.volume) := by
    have hc (i : Fin n) : Integrable (fun x => ‖F.covForm A f x i‖ ^ 2) T.volume :=
      hi ((h.isParallel.isParallel_proj F.toMetricBundle i).isSmooth (isSmooth_covForm hA.1 hf))
    refine (h.integral_norm_sq_le hA hδ ?_ hf hf0).trans ?_
    · have h3 : |ℓ * ℓ'| ≤ ℓ ^ 2 + ℓ' ^ 2 := by
        rw [abs_mul, ← sq_abs ℓ, ← sq_abs ℓ']
        nlinarith [sq_nonneg (|ℓ| - |ℓ'|), sq_nonneg (|ℓ| + |ℓ'|)]
      rcases le_or_gt 0 δ with h0 | h0
      · nlinarith [mul_le_mul_of_nonneg_right h3 h0]
      · nlinarith [abs_nonneg (ℓ * ℓ')]
    · rw [← integral_add (hi hf) (hi hg), mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left
        (integral_norm_sq_covForm_le h.isParallel hA hδ hf hg h1 h2) (by positivity))) zero_le_two
      rw [← integral_const_mul]
      refine integral_mono (((hc i).const_mul _).add ((hc j).const_mul _))
        (((hc i).add (hc j)).const_mul _) fun x => ?_
      show ℓ ^ 2 * ‖F.covForm A f x i‖ ^ 2 + ℓ' ^ 2 * ‖F.covForm A f x j‖ ^ 2 ≤
        (ℓ ^ 2 + ℓ' ^ 2) * (‖F.covForm A f x i‖ ^ 2 + ‖F.covForm A f x j‖ ^ 2)
      nlinarith [mul_nonneg (sq_nonneg ℓ) (sq_nonneg ‖F.covForm A f x j‖),
        mul_nonneg (sq_nonneg ℓ') (sq_nonneg ‖F.covForm A f x i‖)]
  have h3 (x : M) (i : Fin n) : F.covForm A (fun x => -f x) x i = -F.covForm A f x i := by
    have h := congrFun (F.covForm_smul A hf (-1)) x
    simp only [neg_one_smul] at h
    exact congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => a i) h
  have h4 := key hf hf0 hg h1 h2
  have h5 := key hg hg0 hf.neg (fun x => by rw [h3, neg_neg, h2]) fun x => by rw [h3, h1, neg_neg]
  simp only [norm_neg] at h5
  have h6 {f : M → ℍ[ℝ]} (hf : F.IsSmooth f) (h : ∫ x, ‖f x‖ ^ 2 ∂T.volume ≤ 0) : f = 0 := by
    have h7 := (hf.continuous_norm.pow 2).ae_eq_iff_eq T.volume continuous_const |>.1
      ((integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (hi hf)).1
        (h.antisymm (integral_nonneg fun x => sq_nonneg _)))
    exact funext fun x => norm_eq_zero.1 (sq_eq_zero_iff.1 (congrFun h7 x))
  have h7 : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂T.volume := integral_nonneg fun x => sq_nonneg _
  have h8 : 0 ≤ ∫ x, ‖g x‖ ^ 2 ∂T.volume := integral_nonneg fun x => sq_nonneg _
  constructor <;> refine h6 ‹_› ?_ <;> nlinarith

end QuaternionBundle

end FurtherProofs.InstantonKnot
