/-
Bundles of quaternion algebras which are glued from parts of one bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Reframe
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Bivector

/-!
# Gluing parts of a bundle

Let open sets cover a manifold with a bundle of quaternion algebras.  Sections of norm one on the
overlaps, which are ratios of functions on the sets, glue the parts of the bundle over the sets to
another bundle.  Connections over the sets which are transformed to each other by these sections are
a connection of the new bundle.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsGluing`: the sections and the connections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.glue`: the new bundle.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.isBundleMap_glue`: it is the old one over each of
  the sets.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Filter
open FurtherProofs.InstantonKnot.Official (conjugation)
open FarTopology.Excision.ParallelFrame (unit_mul_star)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {ι : Type} {s : ι → Set M} {u : ι → M → ℍ[ℝ]} {c : ι → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The sections of a gauge are smooth. -/
private theorem isSmoothAt_turn_symm (F : QuaternionBundle T) {k : T.Index} {x : M}
    (hk : x ∈ T.source k) (p : ℍ[ℝ]) : F.IsSmoothAt (fun y => (F.turn k y).symm p) x :=
  (MetricBundle.isSmoothAt_iff hk).2 ((contMDiffAt_const (c := p)).congr_of_eventuallyEq
    (.of_forall fun _ => (F.turn k _).apply_symm_apply p))

/-- Conjugation respects products. -/
private theorem conjugation_mul {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (a b : ℍ[ℝ]) :
    conjugation q hq (a * b) = conjugation q hq a * conjugation q hq b := by
  show q * (a * b) * star q = q * a * star q * (q * b * star q)
  simp only [mul_assoc]
  rw [← mul_assoc (star q) q, (unit_mul_star hq).2, one_mul]

/-- Sections which are conjugated. -/
private theorem deriv_conjugate {w φ : M → ℍ[ℝ]} {x : M} (hw : F.IsDiffAt w x)
    (h1 : ∀ y, ‖w y‖ = 1) (hφ : F.IsDiffAt φ x) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (i : Fin n) :
    F.deriv i (fun y => w y * φ y * star (w y)) x + ⁅A x i, w x * φ x * star (w x)⁆ =
      w x * (F.deriv i φ x + ⁅F.gaugeTransform w A x i, φ x⁆) * star (w x) := by
  have h2 : F.deriv i (fun y => w y * star (w y)) x = 0 := by
    have h : (fun y => w y * star (w y)) = fun _ => 1 := funext fun y => (unit_mul_star (h1 y)).1
    rw [h, deriv_one]
  obtain ⟨h3, h4⟩ := unit_mul_star (h1 x)
  have h5 : (w x)⁻¹ = star (w x) := inv_eq_of_mul_eq_one_right h3
  rw [deriv_mul hw (isDiffAt_star hw), deriv_star hw] at h2
  have h6 : star (F.deriv i w x) = -(star (w x) * F.deriv i w x * star (w x)) := by
    have h := congrArg (star (w x) * ·) (eq_neg_of_add_eq_zero_right h2)
    simpa only [← mul_assoc, h4, one_mul, mul_neg] using h
  rw [deriv_mul (isDiffAt_mul hw hφ) (isDiffAt_star hw), deriv_mul hw hφ, deriv_star hw, h6,
    gaugeTransform_apply, h5, Ring.lie_def, Ring.lie_def]
  have h7 (p : ℍ[ℝ]) : w x * (star (w x) * p) = p := by rw [← mul_assoc, h3, one_mul]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, h7, h3, mul_one, mul_neg]
  abel

variable [CompleteSpace E]

/-- The sections `u a * star (u b)` on the overlaps of the sets `s a` are smooth and of norm one,
and they transform the connections `c a` to each other. -/
structure IsGluing (F : QuaternionBundle T) (s : ι → Set M) (u : ι → M → ℍ[ℝ])
    (c : ι → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop where
  norm_eq_one (a : ι) (x : M) : ‖u a x‖ = 1
  measurable (a : ι) : @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) (u a)
  re_eq_zero (a : ι) (x : M) (i : Fin n) : (c a x i).re = 0
  isSmoothAt {a : ι} {x : M} : x ∈ s a → F.forms.IsSmoothAt (c a) x
  isSmoothAt_ratio {a b : ι} {x : M} : x ∈ s a → x ∈ s b →
    F.IsSmoothAt (fun y => u a y * star (u b y)) x
  gaugeTransform_eq {a b : ι} {x : M} : x ∈ s a → x ∈ s b →
    F.gaugeTransform (fun y => u a y * star (u b y)) (c a) x = c b x

namespace IsGluing

variable (h : F.IsGluing s u c) {a b : ι} {x : M}
include h

/-- The norm of the ratios. -/
private theorem norm_ratio (a b : ι) (y : M) : ‖u a y * star (u b y)‖ = 1 := by
  rw [norm_mul, norm_star, h.norm_eq_one, h.norm_eq_one, one_mul]

/-- The ratios of the conjugations. -/
private theorem conjugation_symm_apply (a b : ι) (y : M) (p : ℍ[ℝ]) :
    conjugation (u a y) (h.norm_eq_one a y) ((conjugation (u b y) (h.norm_eq_one b y)).symm p) =
      u a y * star (u b y) * p * star (u a y * star (u b y)) := by
  rw [star_mul, star_star]
  show u a y * (star (u b y) * p * u b y) * star (u a y) = _
  simp only [mul_assoc]

/-- Smooth sections over one set are smooth over the others. -/
private theorem isSmoothAt_conjugation (ha : x ∈ s a) (hb : x ∈ s b) {φ : M → ℍ[ℝ]}
    (hφ : F.IsSmoothAt φ x) : F.IsSmoothAt (fun y => conjugation (u a y) (h.norm_eq_one a y)
      ((conjugation (u b y) (h.norm_eq_one b y)).symm (φ y))) x := by
  simp only [h.conjugation_symm_apply]
  have h1 := h.isSmoothAt_ratio ha hb
  exact isSmoothAt_mul (isSmoothAt_mul h1 hφ) (F.isParallel_star.isSmoothAt h1)

/-- Derivatives of the sections. -/
private theorem deriv_conjugation (ha : x ∈ s a) (hb : x ∈ s b) {φ : M → ℍ[ℝ]}
    (hφ : F.IsSmoothAt φ x) (i : Fin n) :
    F.deriv i (fun y => conjugation (u a y) (h.norm_eq_one a y)
        ((conjugation (u b y) (h.norm_eq_one b y)).symm (φ y))) x +
      ⁅c a x i, conjugation (u a x) (h.norm_eq_one a x)
        ((conjugation (u b x) (h.norm_eq_one b x)).symm (φ x))⁆ =
    conjugation (u a x) (h.norm_eq_one a x) ((conjugation (u b x) (h.norm_eq_one b x)).symm
      (F.deriv i φ x + ⁅c b x i, φ x⁆)) := by
  simp only [h.conjugation_symm_apply]
  rw [deriv_conjugate (h.isSmoothAt_ratio ha hb).isDiffAt (h.norm_ratio a b) hφ.isDiffAt,
    h.gaugeTransform_eq ha hb]

end IsGluing

variable [Countable ι]

/-- **The bundle which is glued from parts** of the bundle `F`. -/
def glue (F : QuaternionBundle T) (h : F.IsGluing s u c) (hs : ∀ a, IsOpen (s a))
    (hx : ∀ x, ∃ a, x ∈ s a) : QuaternionBundle (T.refine hs hx) where
  turn k x := (conjugation (u k.2 x) (h.norm_eq_one k.2 x)).trans (F.turn k.1 x)
  measurable_turn k p := by
    borelize M ℍ[ℝ]
    have h1 := h.measurable k.2
    have h2 := (h1.mul_const p).mul (continuous_star.measurable.comp h1)
    exact (F.stronglyMeasurable_turn k.1 h2.stronglyMeasurable).measurable
  contMDiffOn_turn k l p x hx := ((MetricBundle.isSmoothAt_iff hx.1.1).1
    (h.isSmoothAt_conjugation hx.1.2 hx.2.2
      (F.isSmoothAt_turn_symm hx.2.1 p))).contMDiffWithinAt
  form k i x := F.form k.1 i x + (LinearMap.mulLeft ℝ (F.turn k.1 x (c k.2 x i)) -
    LinearMap.mulRight ℝ (F.turn k.1 x (c k.2 x i)))
  contMDiffOn_form k i p := by
    have h1 : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => F.forms.read k.1 (c k.2) x i)
        (T.source k.1 ∩ s k.2) := fun x hx =>
      ((PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) i : (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ]
        ℍ[ℝ]).contMDiff.contMDiffAt.comp x ((MetricBundle.isSmoothAt_iff hx.1).1
          (h.isSmoothAt hx.2))).contMDiffWithinAt
    refine (((F.contMDiffOn_form k.1 i p).mono inter_subset_left).add
      ((LinearMap.mulRight ℝ p - LinearMap.mulLeft ℝ p).toContinuousLinearMap.contMDiff
        |>.comp_contMDiffOn h1)).congr fun x hx => ?_
    have h2 : F.forms.read k.1 (c k.2) x i = ∑ j, T.turn k.1 x i j • F.turn k.1 x (c k.2 x j) :=
      F.forms_turn_apply _ _ _ _
    show ∑ j, T.turn k.1 x i j • (F.form k.1 j x p + (F.turn k.1 x (c k.2 x j) * p -
      p * F.turn k.1 x (c k.2 x j))) = ∑ j, T.turn k.1 x i j • F.form k.1 j x p +
        (F.forms.read k.1 (c k.2) x i * p - p * F.forms.read k.1 (c k.2) x i)
    simp only [h2, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  inner_form k i x p q := by
    have h1 := F.inner_form k.1 i x p q
    have h2 := inner_lie_left (F.turn k.1 x (c k.2 x i)) p q
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, ← Ring.lie_def, inner_add_left, inner_add_right]
    linarith
  turn_form k l i x p hk hl := by
    have h1 := F.isSmoothAt_turn_symm hl.1 p
    have h2 : F.turn l.1 x (F.deriv i (fun y => (F.turn l.1 y).symm p) x) = F.form l.1 i x p := by
      have h : F.read l.1 (fun y => (F.turn l.1 y).symm p) = fun _ => p :=
        funext fun y => (F.turn l.1 y).apply_symm_apply p
      rw [MetricBundle.turn_deriv hl.1 h1.isDiffAt, h, frameDeriv_fun_const, zero_add]
    have h3 := congrArg (F.turn k.1 x) (h.deriv_conjugation hk.2 hl.2 h1 i)
    rw [map_add, MetricBundle.turn_deriv hk.1 (h.isSmoothAt_conjugation hk.2 hl.2 h1).isDiffAt,
      F.turn_lie] at h3
    have h4 : (F.turn l.1 x).symm (F.form l.1 i x p + ⁅F.turn l.1 x (c l.2 x i), p⁆) =
        F.deriv i (fun y => (F.turn l.1 y).symm p) x + ⁅c l.2 x i, (F.turn l.1 x).symm p⁆ := by
      refine (F.turn l.1 x).injective ?_
      rw [LinearIsometryEquiv.apply_symm_apply, map_add, h2, F.turn_lie,
        LinearIsometryEquiv.apply_symm_apply]
    rw [← h4] at h3
    refine h3.symm.trans ?_
    rw [add_assoc]
    rfl
  turn_mul k x p q := (congrArg (F.turn k.1 x) (conjugation_mul (h.norm_eq_one k.2 x) p q)).trans
    (F.turn_mul k.1 x _ _)
  form_mul k i x p q := by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, F.form_mul]
    noncomm_ring

/-- **The glued bundle over each of the sets** is the old one. -/
theorem isBundleMap_glue (h : F.IsGluing s u c) (hs : ∀ a, IsOpen (s a)) (hx : ∀ x, ∃ a, x ∈ s a)
    (a : ι) {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ x p, U x p = u a x * p * star (u a x)) :
    (F.glue h hs hx).IsBundleMap F (.ofSet (s a) (hs a)) U (fun _ => 1)
      fun x => WithLp.toLp 2 fun i => -(U x).symm (c a x i) := by
  obtain rfl : U = fun x => conjugation (u a x) (h.norm_eq_one a x) :=
    funext fun x => LinearIsometryEquiv.ext (hU x)
  have hr {k : T.Index} {φ : M → ℍ[ℝ]} : (F.glue h hs hx).read (k, a)
      (fun y => (conjugation (u a y) (h.norm_eq_one a y)).symm (φ y)) = F.read k φ :=
    funext fun y => congrArg (F.turn k y) (LinearIsometryEquiv.apply_symm_apply _ _)
  have hd {x : M} (hxa : x ∈ s a) {φ : M → ℍ[ℝ]} (hφ : F.IsDiffAt φ x) :
      (F.glue h hs hx).IsDiffAt
        (fun y => (conjugation (u a y) (h.norm_eq_one a y)).symm (φ y)) x := by
    have hk : x ∈ (T.refine hs hx).source (T.index x, a) := ⟨T.mem_source_index x, hxa⟩
    rw [MetricBundle.isDiffAt_iff hk, hr]
    exact hφ
  refine ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun {x} i hx => ?_,
    fun x => conjugation_mul (h.norm_eq_one a x), ?_, fun x i => ?_, fun {x φ} i hxa hφ => ?_⟩
  · show mfderiv I I id x (T.frame i x) = _
    rw [mfderiv_id]
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rfl
  · refine MetricBundle.isCovered_of_forall fun φ x hxa hφ => ?_
    have hk : x ∈ (T.refine hs hx).source (T.index x, a) := ⟨T.mem_source_index x, hxa⟩
    refine (MetricBundle.isSmoothAt_iff hk).2 ?_
    exact hr.symm ▸ hφ
  · have h1 (p q : ℍ[ℝ]) : (conjugation (u a x) (h.norm_eq_one a x)).symm (p * q) =
        (conjugation (u a x) (h.norm_eq_one a x)).symm p *
          (conjugation (u a x) (h.norm_eq_one a x)).symm q :=
      (conjugation (u a x) (h.norm_eq_one a x)).injective (by simp [conjugation_mul])
    show (-(conjugation (u a x) (h.norm_eq_one a x)).symm (c a x i)).re = 0
    rw [Quaternion.re_neg, re_apply_of_map_mul h1, h.re_eq_zero, neg_zero]
  · have hk : x ∈ (T.refine hs hx).source (T.index x, a) := ⟨T.mem_source_index x, hxa⟩
    have h1 := MetricBundle.turn_deriv hk (hd hxa hφ) i
    rw [hr] at h1
    refine ((F.glue h hs hx).turn (T.index x, a) x).injective (h1.trans ?_)
    have h2 := MetricBundle.turn_deriv (T.mem_source_index x) hφ i
    set U := conjugation (u a x) (h.norm_eq_one a x)
    have h3 : U (U.symm (F.deriv i φ x) - ⁅-U.symm (c a x i), U.symm (φ x)⁆) =
        F.deriv i φ x + ⁅c a x i, φ x⁆ := by
      simp only [Ring.lie_def, map_sub, U, conjugation_mul, map_neg,
        LinearIsometryEquiv.apply_symm_apply]
      noncomm_ring
    have h4 : ∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l • F.deriv l φ x = F.deriv i φ x := by
      simp [Matrix.one_apply]
    show _ = F.turn (T.index x) x (U (U.symm (∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l •
      F.deriv l φ x) - ⁅-U.symm (c a x i), U.symm (φ x)⁆))
    rw [h4, h3, map_add, F.turn_lie, h2, add_assoc]
    rfl

end FurtherProofs.InstantonKnot.QuaternionBundle

end
