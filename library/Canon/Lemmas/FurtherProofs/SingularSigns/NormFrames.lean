/-
Norms of sections over a part of the cylinder over the three-sphere which are norms of components in
a frame: the square integrable sections, and the density of the smooth ones.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Examples
import Canon.Lemmas.FurtherProofs.SingularCobordism.Basic
import Canon.Lemmas.FurtherProofs.SingularForms.SquareSpace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfGram

/-!
# Square integrable sections in a frame

Over an open part of `ℝ × S³` let the pointwise norm of sections be the norm of their components in
a smooth frame.  If a measure space `X` is this part with its volume, then the square integrable
sections are the square integrable functions on `X` with values in four imaginary quaternions, and
the smooth sections with compact support are dense among them.

## Main definitions

* `SingularInstanton.SobolevData.IsSmoothPart`: the part is open, and its volume is smooth.
* `SingularInstanton.SobolevData.IsNormFrame`: a frame in which a pointwise norm is the norm of the
  components.
* `SingularInstanton.SobolevData.IsVolume`: a measure space is the part with its volume.

## Main results

* `SingularInstanton.SobolevData.IsNormFrame.isQuadratic`: the norm is a positive quadratic form.
* `SingularInstanton.SobolevData.IsNormFrame.exists_squareSpace`: **square integrable sections** as
  functions on `X`.
* `SingularInstanton.SobolevData.SquareSpace.exists_form`: the linear forms of test sections are
  bounded.
* `SingularInstanton.SobolevData.IsNormFrame.exists_integralAgainst_eq`: they are inner products
  with test sections.
* `SingularInstanton.SobolevData.IsNormFrame.dense`: **smooth sections are dense**.
-/

open scoped Quaternion ContDiff RealInnerProductSpace ENNReal Matrix
open MeasureTheory Set
open Quaternion (linearIsometryEquivTuple)

noncomputable section

namespace SingularInstanton

open FurtherProofs.InstantonKnot (IsSmoothOver component readPath sum_smul_sum_smul)

variable {M : Gram4}

/-- The components of a value. -/
private def flat : (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) ≃L[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
  (Fin.consEquivL ℝ fun _ : Fin 4 => ℍ[ℝ]).trans (PiLp.continuousLinearEquiv 2 ℝ fun _ => ℍ[ℝ]).symm

/-- The components are changed by a matrix. -/
private def turn (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) →ₗ[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ] where
  toFun w := WithLp.toLp 2 fun μ => ∑ ν, M μ ν • w ν
  map_add' v w := PiLp.ext fun μ => by simp [smul_add, Finset.sum_add_distrib]
  map_smul' c v := PiLp.ext fun μ => by simp [smul_comm _ c, Finset.smul_sum]

private theorem turn_turn_eq (A B : Matrix (Fin 4) (Fin 4) ℝ) (w : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) :
    turn A (turn B w) = turn (A * B) w :=
  PiLp.ext (sum_smul_sum_smul A B w)

private theorem turn_smul_one (c : ℝ) (w : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) :
    turn (c • 1) w = c • w :=
  PiLp.ext fun μ => by simp [turn, Matrix.one_apply]

private theorem turn_turn {A B : Matrix (Fin 4) (Fin 4) ℝ} (h : A * B = 1)
    (w : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) : turn A (turn B w) = w := by
  rw [turn_turn_eq, h]
  simpa using turn_smul_one 1 w

private theorem continuous_turn : Continuous
    fun z : (Fin 4 → Fin 4 → ℝ) × PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => turn z.1 z.2 := by
  change Continuous fun z : (Fin 4 → Fin 4 → ℝ) × PiLp 2 fun _ : Fin 4 => ℍ[ℝ] =>
    WithLp.toLp 2 fun μ => ∑ ν, z.1 μ ν • z.2 ν
  fun_prop

private theorem readPath_eq {X : Type*} (M : Gram4) (r : X → ℝ × ℍ[ℝ]) (u : PairPath) (x : X) :
    readPath M r u x = turn (M (r x).1 (r x).2)
      (flat ((u (r x).1).1 (r x).2, fun a => (u (r x).1).2 a (r x).2)) :=
  PiLp.ext fun μ => by
    change ∑ ν, M (r x).1 (r x).2 μ ν • component u ν (r x).1 (r x).2 =
      ∑ ν, M (r x).1 (r x).2 μ ν • flat ((u (r x).1).1 (r x).2, fun a => (u (r x).1).2 a (r x).2) ν
    refine Finset.sum_congr rfl fun ν _ => ?_
    refine Fin.cases ?_ (fun a => ?_) ν <;> rfl

/-- The inverse of a smooth field of invertible matrices is smooth. -/
theorem _root_.FurtherProofs.InstantonKnot.IsSmoothOver.matrix_inv {W : ℝ → Set ℍ[ℝ]}
    (hM : ∀ μ ν, IsSmoothOver W fun t x => M t x μ ν) (hd : ∀ {t x}, x ∈ W t → (M t x).det ≠ 0)
    (μ ν : Fin 4) : IsSmoothOver W fun t x => (M t x)⁻¹ μ ν :=
  contMDiffOn_iff_contDiffOn.1 (Manifold.contMDiffOn_matrix_inv
    (A := fun q : ℝ × ℍ[ℝ] => M q.1 (‖q.2‖⁻¹ • q.2))
    (fun i j => contMDiffOn_iff_contDiffOn.2 (hM i j)) (fun _ hq => hd hq) μ ν)

namespace SobolevData

/-- The points of the open part of the data `S`. -/
def part (S : SobolevData) : Set (ℝ × EuclideanSpace ℝ (Fin 4)) :=
  {p | toQuaternion p.2 ∈ S.slice p.1}

/-- The open part of the data `S` is open in `ℝ × S³`, and the density of the volume is smooth and
positive there. -/
structure IsSmoothPart (S : SobolevData) : Prop where
  norm_eq_one {t : ℝ} {x : ℍ[ℝ]} : x ∈ S.slice t → ‖x‖ = 1
  isOpen : IsOpen {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ S.slice q.1}
  isSmoothOver_density : IsSmoothOver S.slice S.density
  density_pos {t : ℝ} {x : ℍ[ℝ]} : x ∈ S.slice t → 0 < S.density t x

/-- Over the open part of the data `S` the pointwise norm `N` is the norm of the components in the
frame of the matrices `M`. -/
structure IsNormFrame (S : SobolevData) (N : PairPath → ℝ → ℍ[ℝ] → ℝ) (M : Gram4) : Prop
    extends S.IsSmoothPart where
  isSmoothOver (μ ν : Fin 4) : IsSmoothOver S.slice fun t x => M t x μ ν
  det_ne_zero {t : ℝ} {x : ℍ[ℝ]} : x ∈ S.slice t → (M t x).det ≠ 0
  norm_eq (u : PairPath) {t : ℝ} {x : ℍ[ℝ]} : x ∈ S.slice t → N u t x = ‖readPath M id u (t, x)‖
  congr {u w : PairPath} {t : ℝ} {x : ℍ[ℝ]} : (u t).1 x = (w t).1 x →
    (∀ a, (u t).2 a x = (w t).2 a x) → N u t x = N w t x
  zero (t : ℝ) (x : ℍ[ℝ]) : N 0 t x = 0

variable {S : SobolevData} {N : PairPath → ℝ → ℍ[ℝ] → ℝ} {ε : ℝ}

namespace IsSmoothPart

variable (h : S.IsSmoothPart)
include h

/-- Smooth functions are continuous on the open part. -/
theorem continuousOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → ℍ[ℝ] → V}
    (hf : IsSmoothOver S.slice f) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => f p.1 (toQuaternion p.2)) S.part := by
  have h1 {p : ℝ × EuclideanSpace ℝ (Fin 4)} (hp : p ∈ S.part) :
      ‖toQuaternion p.2‖⁻¹ • toQuaternion p.2 = toQuaternion p.2 := by
    rw [h.norm_eq_one hp, inv_one, one_smul]
  have h2 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 4) => (p.1, toQuaternion p.2) :=
    continuous_fst.prodMk (continuous_toQuaternion.comp continuous_snd)
  refine (hf.continuousOn.comp h2.continuousOn fun p hp => ?_).congr fun p hp =>
    congrArg (f p.1) (h1 hp).symm
  exact mem_ofPred.2 ((h1 hp).symm ▸ (show toQuaternion p.2 ∈ S.slice p.1 from hp))

/-- The open part is measurable. -/
theorem measurableSet : MeasurableSet S.part := by
  have h1 : S.part = {p | (p.1, toQuaternion p.2) ∈ {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ S.slice q.1}} ∩
      {p | ‖toQuaternion p.2‖ = 1} := by
    ext p
    constructor
    · intro hp
      have h2 := h.norm_eq_one hp
      exact ⟨by simpa [h2] using show toQuaternion p.2 ∈ S.slice p.1 from hp, h2⟩
    · rintro ⟨hp, h2⟩
      have h2 : ‖toQuaternion p.2‖ = 1 := h2
      exact show toQuaternion p.2 ∈ S.slice p.1 by simpa [h2] using hp
  have h2 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 4) => (p.1, toQuaternion p.2) :=
    continuous_fst.prodMk (continuous_toQuaternion.comp continuous_snd)
  rw [h1]
  exact (h.isOpen.preimage h2).measurableSet.inter
    (isClosed_eq h2.snd.norm continuous_const).measurableSet

end IsSmoothPart

namespace IsNormFrame

private theorem continuousOn_matrix (h : S.IsNormFrame N M) : ContinuousOn
    (fun (p : ℝ × EuclideanSpace ℝ (Fin 4)) μ ν => M p.1 (toQuaternion p.2) μ ν) S.part :=
  continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν => h.continuousOn (h.isSmoothOver μ ν)

private theorem energy_eq (h : S.IsNormFrame N M) (u : PairPath) {p : ℝ × EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ S.part) : S.energy N u p = S.density p.1 (toQuaternion p.2) *
      ‖turn (M p.1 (toQuaternion p.2)) (flat (valueAt u p))‖ ^ 2 := by
  rw [energy, h.norm_eq u hp, readPath_eq]
  rfl

/-- The pointwise norm is a positive quadratic form in the value. -/
theorem isQuadratic (h : S.IsNormFrame N M) : S.IsQuadratic N where
  congr {u w p} hp := congrArg (S.density p.1 (toQuaternion p.2) * · ^ 2)
    (h.congr (congrArg Prod.fst hp) fun a => congrFun (congrArg Prod.snd hp) a)
  zero p := by simp [energy, h.zero]
  nonneg u p hp := mul_nonneg (h.density_pos hp).le (sq_nonneg _)
  add_le u w p hp := by
    have h1 := (h.density_pos hp).le
    rw [h.energy_eq _ hp, h.energy_eq _ hp, h.energy_eq _ hp, valueAt_add, Pi.add_apply, map_add,
      map_add]
    have h2 := norm_add_le (turn (M p.1 (toQuaternion p.2)) (flat (valueAt u p)))
      (turn (M p.1 (toQuaternion p.2)) (flat (valueAt w p)))
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [mul_le_mul_of_nonneg_left h3 h1, mul_nonneg h1 (sq_nonneg
      (‖turn (M p.1 (toQuaternion p.2)) (flat (valueAt u p))‖ -
        ‖turn (M p.1 (toQuaternion p.2)) (flat (valueAt w p))‖))]
  smul c u p hp := by
    rw [h.energy_eq _ hp, h.energy_eq _ hp, valueAt_smul, Pi.smul_apply, map_smul, map_smul,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  aemeasurable u hu := by
    have h1 : AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
        S.density p.1 (toQuaternion p.2) * ‖turn (M p.1 (toQuaternion p.2)) (flat (u p))‖ ^ 2)
          (cylinderMeasure.restrict S.part) :=
      ((h.continuousOn h.isSmoothOver_density).aemeasurable h.measurableSet).mul
        ((continuous_turn.comp_aestronglyMeasurable
          ((h.continuousOn_matrix.aestronglyMeasurable h.measurableSet).prodMk
            (flat.continuous.comp_aestronglyMeasurable
              u.aestronglyMeasurable.restrict))).norm.pow 2).aemeasurable
    refine ((aemeasurable_indicator_iff h.measurableSet).2 h1).congr ?_
    filter_upwards [hu] with p hp
    by_cases hpS : p ∈ S.part
    · rw [indicator_of_mem hpS, h.energy_eq _ hpS, valueAt_ofClass]
    · have h2 : valueAt (ofClass u) p = valueAt 0 p := (valueAt_ofClass u p).trans (hp hpS)
      rw [indicator_of_notMem hpS, energy, h.congr (w := 0) (congrArg Prod.fst h2)
        fun a => congrFun (congrArg Prod.snd h2) a, h.zero]
      simp
  bounds K hK hKS := by
    have hS := (isCompact_preimage hK).prod (isCompact_sphere (0 : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 1)
    set A := {p : ℝ × EuclideanSpace ℝ (Fin 4) | (p.1, toQuaternion p.2) ∈ K} ×ˢ
      Metric.sphere (0 : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 1
    have hA : MapsTo Prod.fst A S.part := fun q hq => hKS _ hq.1
    have hc : ContinuousOn (fun q : (ℝ × EuclideanSpace ℝ (Fin 4)) × (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) =>
        S.density q.1.1 (toQuaternion q.1.2) *
          ‖turn (M q.1.1 (toQuaternion q.1.2)) (flat q.2)‖ ^ 2) A :=
      ((h.continuousOn h.isSmoothOver_density).comp continuousOn_fst hA).mul
        ((continuous_turn.comp_continuousOn ((h.continuousOn_matrix.comp continuousOn_fst hA).prodMk
          (flat.continuous.comp continuous_snd).continuousOn)).norm.pow 2)
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc
    obtain ⟨c, hc0, hcm⟩ : ∃ c > 0, ∀ q ∈ A, c ≤ S.density q.1.1 (toQuaternion q.1.2) *
        ‖turn (M q.1.1 (toQuaternion q.1.2)) (flat q.2)‖ ^ 2 := by
      rcases A.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun q hq => by simp [he] at hq⟩
      · obtain ⟨q, hq, hmin⟩ := hS.exists_isMinOn hne hc
        refine ⟨_, mul_pos (h.density_pos (hA hq)) (pow_pos (norm_pos_iff.2 fun h0 => ?_) 2),
          fun r hr => hmin hr⟩
        have h1 := turn_turn (Matrix.nonsing_inv_mul _ (h.det_ne_zero (hA hq)).isUnit) (flat q.2)
        rw [h0, map_zero, eq_comm, map_eq_zero_iff _ flat.injective] at h1
        have h2 := hq.2
        simp [h1] at h2
    refine ⟨c, hc0, C, fun u p hp => ?_⟩
    rw [h.energy_eq u (hKS _ hp)]
    rcases eq_or_ne (valueAt u p) 0 with h0 | h0
    · rw [h0]
      simp
    · have hn : 0 < ‖valueAt u p‖ := norm_pos_iff.2 h0
      have hm : (p, ‖valueAt u p‖⁻¹ • valueAt u p) ∈ A := ⟨hp, by simp [norm_smul, hn.ne']⟩
      have e1 := hcm _ hm
      have e2 := (le_abs_self _).trans (hC _ hm)
      simp only [map_smul, norm_smul, mul_pow, norm_inv, norm_norm, inv_pow] at e1 e2
      have hs : 0 < ‖valueAt u p‖ ^ 2 := by positivity
      constructor
      · rw [← le_div_iff₀ hs]
        exact e1.trans_eq (by ring)
      · rw [← div_le_iff₀ hs]
        exact (Eq.le (by ring)).trans e2

end IsNormFrame

/-- The measure space `X` is the open part of the data `S` with its volume, by the map `r`. -/
structure IsVolume (S : SobolevData) {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (r : X → ℝ × ℍ[ℝ]) : Prop extends S.IsSmoothPart where
  measurableEmbedding : MeasurableEmbedding fun x => ((r x).1, linearIsometryEquivTuple (r x).2)
  map_eq : μ.map (fun x => ((r x).1, linearIsometryEquivTuple (r x).2)) =
    (cylinderMeasure.restrict S.part).withDensity fun p =>
      ENNReal.ofReal (S.density p.1 (toQuaternion p.2))

namespace IsVolume

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {r : X → ℝ × ℍ[ℝ]}

/-- The density of the volume is measurable. -/
private theorem aemeasurable (h : S.IsVolume μ r) : AEMeasurable
    (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => ENNReal.ofReal (S.density p.1 (toQuaternion p.2)))
      (cylinderMeasure.restrict S.part) :=
  (ENNReal.continuous_ofReal.comp_continuousOn (h.continuousOn h.isSmoothOver_density)).aemeasurable
    h.measurableSet

/-- Almost all points lie over the open part. -/
theorem ae_mem (h : S.IsVolume μ r) : ∀ᵐ x ∂μ, (r x).2 ∈ S.slice (r x).1 := by
  have h1 : ∀ᵐ p ∂μ.map fun x => ((r x).1, linearIsometryEquivTuple (r x).2), p ∈ S.part :=
    h.map_eq ▸ (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem h.measurableSet)
  filter_upwards [h.measurableEmbedding.ae_map_iff.1 h1] with x hx
  have h2 : toQuaternion (linearIsometryEquivTuple (r x).2) = (r x).2 :=
    linearIsometryEquivTuple.symm_apply_apply _
  exact h2 ▸ (show toQuaternion (linearIsometryEquivTuple (r x).2) ∈ S.slice (r x).1 from hx)

/-- Sets of measure zero in the cylinder. -/
theorem quasiMeasurePreserving (h : S.IsVolume μ r) : Measure.QuasiMeasurePreserving
    (fun x => ((r x).1, linearIsometryEquivTuple (r x).2)) μ cylinderMeasure := by
  refine ⟨h.measurableEmbedding.measurable, ?_⟩
  rw [h.map_eq]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

/-- What holds almost everywhere over `X` holds almost everywhere in the open part. -/
theorem ae_of_ae (h : S.IsVolume μ r) {P : ℝ × EuclideanSpace ℝ (Fin 4) → Prop}
    (hP : ∀ᵐ x ∂μ, P ((r x).1, linearIsometryEquivTuple (r x).2)) :
    ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∈ S.slice p.1 → P p := by
  have h1 := (h.measurableEmbedding.ae_map_iff (p := P)).2 hP
  rw [h.map_eq, ae_withDensity_iff' h.aemeasurable, ae_restrict_iff' h.measurableSet] at h1
  filter_upwards [h1] with p hp hS
  exact hp hS (ENNReal.ofReal_pos.2 (h.density_pos hS)).ne'

/-- Integrals over the open part. -/
theorem setLIntegral_eq (h : S.IsVolume μ r) {g : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ≥0∞}
    (hg : AEMeasurable (fun x => g ((r x).1, linearIsometryEquivTuple (r x).2)) μ) :
    ∫⁻ p in S.part, ENNReal.ofReal (S.density p.1 (toQuaternion p.2)) * g p ∂cylinderMeasure =
      ∫⁻ x, g ((r x).1, linearIsometryEquivTuple (r x).2) ∂μ := by
  refine Eq.trans ?_ (h.measurableEmbedding.lintegral_map g)
  have h1 := h.measurableEmbedding.aemeasurable_map_iff.2 hg
  rw [h.map_eq] at h1 ⊢
  exact (lintegral_withDensity_eq_lintegral_mul₀' h.aemeasurable h1).symm

end IsVolume

section SquareSpace

open FurtherProofs.InstantonKnot (ImaginaryForm imaginary imaginaryPart re_toForm toForm
  toForm_imaginaryPart)

private theorem readPath_ofClass {X : Type*} (M : Gram4) (r : X → ℝ × ℍ[ℝ]) (u : SectionClass)
    (x : X) : readPath M r (ofClass u) x = turn (M (r x).1 (r x).2)
      (flat (u ((r x).1, linearIsometryEquivTuple (r x).2))) := readPath_eq M r _ x

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {r : X → ℝ × ℍ[ℝ]}

/-- Sections over `X` which are turned by matrices over the open part are measurable. -/
private theorem aestronglyMeasurable_turn (hr : S.IsVolume μ r) {P : Gram4} (hP : ∀ i j,
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => P p.1 (toQuaternion p.2) i j) S.part)
    {f : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => turn (P (r x).1 (r x).2) (f x)) μ := by
  have h1 : AEStronglyMeasurable (fun x i j => P (r x).1 (r x).2 i j) μ := by
    have h1 := (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => hP i j).aestronglyMeasurable
      (μ := cylinderMeasure) hr.measurableSet
    have h2 : Measure.QuasiMeasurePreserving
        (fun x => ((r x).1, linearIsometryEquivTuple (r x).2)) μ
          (cylinderMeasure.restrict S.part) := by
      refine ⟨hr.measurableEmbedding.measurable, ?_⟩
      rw [hr.map_eq]
      exact withDensity_absolutelyContinuous _ _
    refine (h1.comp_quasiMeasurePreserving h2).congr (.of_forall fun x => ?_)
    have h3 : toQuaternion (linearIsometryEquivTuple (r x).2) = (r x).2 :=
      linearIsometryEquivTuple.symm_apply_apply _
    exact congrArg (P (r x).1) h3
  exact continuous_turn.comp_aestronglyMeasurable (h1.prodMk hf)

/-- The class `u` vanishes off the open part, and over `X` it is `exp (-ε t) f` in the frame of the
matrices `M`. -/
private def Reads (S : SobolevData) (M : Gram4) (μ : Measure X) (r : X → ℝ × ℍ[ℝ]) (ε : ℝ)
    (u : SectionClass) (f : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) : Prop :=
  S.IsSupported u ∧ ∀ᵐ x ∂μ, f x = Real.exp (ε * (r x).1) • readPath M r (ofClass u) x

/-- Reading is linear. -/
private theorem Reads.add_smul (hr : S.IsVolume μ r) {u w : SectionClass}
    {f g k : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hu : Reads S M μ r ε u f)
    (hw : Reads S M μ r ε w g) (c : ℝ) (hk : ∀ᵐ x ∂μ, k x = f x + c • g x) :
    Reads S M μ r ε (u + c • w) k := by
  refine ⟨hu.1.add_smul hw.1 c, ?_⟩
  filter_upwards [hu.2, hw.2, hk, hr.quasiMeasurePreserving.ae (AEEqFun.coeFn_add u (c • w)),
    hr.quasiMeasurePreserving.ae (AEEqFun.coeFn_smul c w)] with x h1 h2 h3 h4 h5
  rw [h3, h1, h2, readPath_ofClass, readPath_ofClass, readPath_ofClass, h4, Pi.add_apply, h5,
    Pi.smul_apply, map_add, map_add, map_smul, map_smul, smul_add, smul_comm c]

/-- The sections over `X` given by classes are measurable. -/
private theorem aestronglyMeasurable_readPath (h : S.IsNormFrame N M) (hr : S.IsVolume μ r) (ε : ℝ)
    (u : SectionClass) :
    AEStronglyMeasurable (fun x => Real.exp (ε * (r x).1) • readPath M r (ofClass u) x) μ := by
  have h1 : Measurable fun x => (r x).1 := hr.measurableEmbedding.measurable.fst
  have h2 : Measurable fun x => Real.exp (ε * (r x).1) := by fun_prop
  refine h2.aestronglyMeasurable.smul ?_
  exact (aestronglyMeasurable_turn hr (fun i j => h.continuousOn (h.isSmoothOver i j))
    (flat.continuous.comp_aestronglyMeasurable (u.aestronglyMeasurable.comp_quasiMeasurePreserving
      hr.quasiMeasurePreserving))).congr (.of_forall fun x => (readPath_ofClass M r u x).symm)

/-- **The square of the norm.** -/
private theorem normSq_eq_lintegral (h : S.IsNormFrame N M) (hr : S.IsVolume μ r) {u : SectionClass}
    (hu : S.IsSupported u) : S.normSq N ε u =
      ∫⁻ x, ‖Real.exp (ε * (r x).1) • readPath M r (ofClass u) x‖ₑ ^ 2 ∂μ := by
  let g : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (2 * ε * p.1) *
    ‖turn (M p.1 (toQuaternion p.2)) (flat (u p))‖ ^ 2)
  have h1 (x : X) : ‖Real.exp (ε * (r x).1) • readPath M r (ofClass u) x‖ₑ ^ 2 =
      g ((r x).1, linearIsometryEquivTuple (r x).2) := by
    have h2 : toQuaternion (linearIsometryEquivTuple (r x).2) = (r x).2 :=
      linearIsometryEquivTuple.symm_apply_apply _
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_smul, mul_pow,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, readPath_ofClass]
    simp only [g, h2]
    congr 3
    push_cast
    ring
  have h3 : (fun p => ENNReal.ofReal (Real.exp (2 * ε * p.1) * S.energy N (ofClass u) p))
      =ᵐ[cylinderMeasure] S.part.indicator fun p =>
        ENNReal.ofReal (S.density p.1 (toQuaternion p.2)) * g p := by
    filter_upwards [h.isQuadratic.energy_eq_zero hu] with p hp
    by_cases hS : p ∈ S.part
    · rw [indicator_of_mem hS, h.energy_eq _ hS, valueAt_ofClass,
        ← ENNReal.ofReal_mul (h.density_pos hS).le]
      ring_nf
    · rw [indicator_of_notMem hS, hp hS, mul_zero, ENNReal.ofReal_zero]
  rw [normSq_eq, lintegral_congr_ae h3, lintegral_indicator hr.measurableSet,
    hr.setLIntegral_eq (((aestronglyMeasurable_readPath h hr ε u).enorm.pow_const 2).congr
      (.of_forall h1))]
  exact lintegral_congr fun x => (h1 x).symm

/-- Sections over `X` are sections over the open part. -/
private theorem exists_reads (h : S.IsNormFrame N M) (hr : S.IsVolume μ r) (ε : ℝ)
    {f : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hf : AEStronglyMeasurable f μ) :
    ∃ u, Reads S M μ r ε u f := by
  have hφ := hr.measurableEmbedding
  have h1 : Measurable fun x => (r x).1 := hφ.measurable.fst
  have h2 : Measurable fun x => Real.exp (-(ε * (r x).1)) := by fun_prop
  have h3 : AEStronglyMeasurable (fun x => Real.exp (-(ε * (r x).1)) • f x) μ :=
    h2.aestronglyMeasurable.smul hf
  have h3 := aestronglyMeasurable_turn hr (P := fun t x => (M t x)⁻¹)
    (fun i j => h.continuousOn (IsSmoothOver.matrix_inv h.isSmoothOver h.det_ne_zero i j)) h3
  obtain ⟨v, hv, hfv⟩ := flat.symm.continuous.comp_aestronglyMeasurable h3
  have hg : StronglyMeasurable (S.part.indicator (Function.extend
      (fun x => ((r x).1, linearIsometryEquivTuple (r x).2)) v fun _ => 0)) :=
    (hφ.stronglyMeasurable_extend hv stronglyMeasurable_const).indicator hr.measurableSet
  have hu := AEEqFun.coeFn_mk _ (hg.aestronglyMeasurable (μ := cylinderMeasure))
  refine ⟨AEEqFun.mk _ hg.aestronglyMeasurable, ?_, ?_⟩
  · filter_upwards [hu] with p hp hpS
    rw [hp]
    exact indicator_of_notMem (s := S.part) hpS _
  · filter_upwards [hr.ae_mem, hfv, hr.quasiMeasurePreserving.ae hu] with x hx hxv hxu
    have h2 : toQuaternion (linearIsometryEquivTuple (r x).2) = (r x).2 :=
      linearIsometryEquivTuple.symm_apply_apply _
    have h3 : ((r x).1, linearIsometryEquivTuple (r x).2) ∈ S.part :=
      show toQuaternion _ ∈ S.slice _ from h2.symm ▸ hx
    rw [readPath_ofClass, hxu, indicator_of_mem h3, hφ.injective.extend_apply v _ x, ← hxv,
      flat.apply_symm_apply, turn_turn (Matrix.mul_nonsing_inv _ (h.det_ne_zero hx).isUnit),
      smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

/-- A section which vanishes over `X` is zero. -/
private theorem Reads.eq_zero (h : S.IsNormFrame N M) (hr : S.IsVolume μ r) {u : SectionClass}
    {f : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hu : Reads S M μ r ε u f) (hf : f =ᵐ[μ] 0) : u = 0 := by
  have h1 := hr.ae_of_ae (P := fun p => u p = 0) (by
    filter_upwards [hu.2, hf, hr.ae_mem] with x h1 h2 h3
    rw [h2, Pi.zero_apply, eq_comm, smul_eq_zero_iff_right (Real.exp_pos _).ne',
      readPath_ofClass] at h1
    have h4 := turn_turn (Matrix.nonsing_inv_mul _ (h.det_ne_zero h3).isUnit)
      (flat (u ((r x).1, linearIsometryEquivTuple (r x).2)))
    rwa [h1, map_zero, eq_comm, map_eq_zero_iff _ flat.injective] at h4)
  refine AEEqFun.ext ?_
  filter_upwards [hu.1, h1, AEEqFun.coeFn_zero (α := ℝ × EuclideanSpace ℝ (Fin 4))
    (β := ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) (μ := cylinderMeasure)] with p hp hp' h2
  rw [h2]
  by_cases hpV : toQuaternion p.2 ∈ S.slice p.1
  exacts [hp' hpV, hp hpV]

private theorem reads_zero (hr : S.IsVolume μ r) {f : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (hf : f =ᵐ[μ] 0) : Reads S M μ r ε 0 f := by
  have h0 := AEEqFun.coeFn_zero (α := ℝ × EuclideanSpace ℝ (Fin 4)) (β := ℍ[ℝ] × (Fin 3 → ℍ[ℝ]))
    (μ := cylinderMeasure)
  refine ⟨isSupported_zero, ?_⟩
  filter_upwards [hf, hr.quasiMeasurePreserving.ae h0] with x h1 h2
  rw [h1, readPath_ofClass, h2, Pi.zero_apply, Pi.zero_apply, map_zero, map_zero, smul_zero]

private theorem re_turn (P : Matrix (Fin 4) (Fin 4) ℝ) {w : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (hw : ∀ i, (w i).re = 0) (i : Fin 4) : (turn P w i).re = 0 :=
  imaginary.sum_mem fun j _ => imaginary.smul_mem _ (hw j)

private theorem re_flat_iff {v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])} :
    (∀ i, (flat v i).re = 0) ↔ v.1.re = 0 ∧ ∀ a, (v.2 a).re = 0 := Fin.forall_fin_succ

private theorem Reads.normSq_eq (h : S.IsNormFrame N M) (hr : S.IsVolume μ r) {u : SectionClass}
    {y : Lp (ImaginaryForm 4) 2 μ} (hu : Reads S M μ r ε u fun x => toForm (y x)) :
    S.normSq N ε u = ENNReal.ofReal (‖y‖ ^ 2) := by
  have h5 := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := y) (p := 2) two_ne_zero
  simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_ofNat] at h5
  rw [normSq_eq_lintegral h hr hu.1, ENNReal.ofReal_pow (norm_nonneg y), ofReal_norm, Lp.enorm_def,
    h5]
  refine lintegral_congr_ae ?_
  filter_upwards [hu.2] with x hx
  rw [← hx, LinearIsometry.enorm_map]

private theorem exists_reads_iff (h : S.IsNormFrame N M) (hr : S.IsVolume μ r) (u : SectionClass) :
    (∃ y : Lp (ImaginaryForm 4) 2 μ, Reads S M μ r ε u fun x => toForm (y x)) ↔
      u ∈ S.squareIntegrable N ε := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨?_, (hy.normSq_eq h hr).trans_lt ENNReal.ofReal_lt_top⟩
    have h5 := hr.ae_of_ae (P := fun p => ∀ i, (flat (u p) i).re = 0) (by
      filter_upwards [hy.2, hr.ae_mem] with x h1 h3 i
      rw [eq_comm, ← eq_inv_smul_iff₀ (Real.exp_pos _).ne', readPath_ofClass] at h1
      rw [← turn_turn (Matrix.nonsing_inv_mul _ (h.det_ne_zero h3).isUnit) (flat (u _)), h1]
      exact re_turn _ (fun j => imaginary.smul_mem _ (re_toForm _ j)) i)
    filter_upwards [hy.1, h5] with p h6 h7
    by_cases hp : toQuaternion p.2 ∈ S.slice p.1
    · have h8 := re_flat_iff.1 (h7 hp)
      exact ⟨h8.1, h8.2, fun h9 => (h9 hp).elim⟩
    · rw [h6 hp]
      exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  · intro hu
    have h5 : S.IsSupported u := hu.1.mono fun _ hp => hp.2.2
    have h6 := hu.2
    rw [normSq_eq_lintegral h hr h5] at h6
    have h8 : MemLp (fun x => Real.exp (ε * (r x).1) • readPath M r (ofClass u) x) 2 μ :=
      ⟨aestronglyMeasurable_readPath h hr ε u, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
        two_ne_zero ENNReal.ofNat_ne_top).2 (by simpa using h6)⟩
    have h9 := (imaginaryPart (n := 4)).comp_memLp' h8
    refine ⟨h9.toLp, h5, ?_⟩
    filter_upwards [h9.coeFn_toLp, hr.quasiMeasurePreserving.ae hu.1] with x h10 h11
    rw [h10]
    refine toForm_imaginaryPart fun i => imaginary.smul_mem _ ?_
    rw [readPath_ofClass]
    exact re_turn _ (re_flat_iff.2 ⟨h11.1, h11.2.1⟩) i

/-- **Square integrable sections** over the open part are square integrable sections over `X`. -/
theorem IsNormFrame.exists_squareSpace (h : S.IsNormFrame N M) (hr : S.IsVolume μ r) (ε : ℝ) :
    ∃ A : S.SquareSpace N ε (Lp (ImaginaryForm 4) 2 μ), ∀ u ∈ A.space, ∀ y, A.Is u y ↔
      ∀ᵐ x ∂μ, toForm (y x) = Real.exp (ε * (r x).1) • readPath M r (ofClass u) x := by
  have h0 {u v : SectionClass} {y z k : Lp (ImaginaryForm 4) 2 μ} (c : ℝ)
      (hu : Reads S M μ r ε u fun x => toForm (y x)) (hv : Reads S M μ r ε v fun x => toForm (z x))
      (hk : k = y + c • z) : Reads S M μ r ε (u + c • v) fun x => toForm (k x) := by
    refine hu.add_smul hr hv c ?_
    filter_upwards [Lp.coeFn_add y (c • z), Lp.coeFn_smul c z] with x h1 h2
    rw [hk, h1, Pi.add_apply, h2, Pi.smul_apply, map_add, map_smul]
  have h00 : Reads S M μ r ε 0 fun x => toForm ((0 : Lp (ImaginaryForm 4) 2 μ) x) := by
    refine reads_zero hr ?_
    filter_upwards [Lp.coeFn_zero (ImaginaryForm 4) 2 μ] with x h1
    rw [h1, Pi.zero_apply, Pi.zero_apply, map_zero]
  let Γ : Submodule ℝ (SectionClass × Lp (ImaginaryForm 4) 2 μ) :=
    { carrier := {z | Reads S M μ r ε z.1 fun x => toForm (z.2 x)}
      add_mem' := fun {a b} h1 h2 => by
        have h3 := h0 1 h1 h2 rfl
        rwa [one_smul, one_smul ℝ b.1] at h3
      zero_mem' := h00
      smul_mem' := fun c a h1 => by
        have h3 := h0 c h00 h1 rfl
        rwa [zero_add, zero_add] at h3 }
  have h₂ (y) : ∃ u, (u, y) ∈ Γ := exists_reads h hr ε
    (toForm.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable y))
  have h₃ (u) (hu : (u, 0) ∈ Γ) : u = 0 := Reads.eq_zero h hr hu (by
    filter_upwards [Lp.coeFn_zero (ImaginaryForm 4) 2 μ] with x h2
    rw [h2, Pi.zero_apply, Pi.zero_apply, map_zero])
  obtain ⟨A, hA⟩ := SobolevData.exists_squareSpace Γ (exists_reads_iff h hr) h₂ h₃
    fun u y hu => Reads.normSq_eq h hr hu
  exact ⟨A, fun u hu y => (hA u y).trans
    (and_iff_right ((A.mem_space_iff.1 hu).1.mono fun _ hp => hp.2.2))⟩

/-- Integrals over the open part. -/
theorem IsVolume.integral_eq (hr : S.IsVolume μ r) (g : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ) :
    ∫ p in S.part, S.density p.1 (toQuaternion p.2) * g p ∂cylinderMeasure =
      ∫ x, g ((r x).1, linearIsometryEquivTuple (r x).2) ∂μ := by
  have h1 := hr.measurableEmbedding.integral_map (μ := μ) g
  rw [hr.map_eq, integral_withDensity_eq_integral_toReal_smul₀ hr.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
  refine Eq.trans (setIntegral_congr_fun hr.measurableSet fun p hp => ?_) h1
  rw [ENNReal.toReal_ofReal (hr.density_pos hp).le, smul_eq_mul]

private theorem contDiffOn_smul (hS : IsOpen {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ S.slice q.1})
    {c : ℝ → ℍ[ℝ] → ℝ} (hc : IsSmoothOver S.slice c) {f : ℝ → ℍ[ℝ] → ℍ[ℝ]}
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => f p.1 (‖p.2‖⁻¹ • p.2)) {p | p.2 ≠ 0})
    {K : Set (ℝ × ℍ[ℝ])} (hK : IsCompact K) (hKS : ∀ p ∈ K, p.2 ∈ S.slice p.1)
    (h0 : ∀ t x, (t, x) ∉ K → f t x = 0) : ContDiffOn ℝ ∞
      (fun p : ℝ × ℍ[ℝ] => c p.1 (‖p.2‖⁻¹ • p.2) • f p.1 (‖p.2‖⁻¹ • p.2)) {p | p.2 ≠ 0} := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hpK : radial p ∈ K
  · have h1 : p ∈ {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ S.slice q.1} := hKS _ hpK
    exact ((hc p h1).contDiffAt (hS.mem_nhds h1)).smul
      ((hf p hp).contDiffAt (isOpen_snd_ne_zero.mem_nhds hp))
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [(contDiffAt_radial hp).continuousAt.eventually
      (eventually_eq_zero hK h0 hpK)] with q hq
    exact (congrArg (c (radial q).1 (radial q).2 • ·) hq).trans (smul_zero _)

/-- Smooth matrices carry smooth sections with compact support to such sections. -/
theorem applyMatrix_mem_testSections
    (hS : IsOpen {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ S.slice q.1}) {C : Gram4}
    (hC : ∀ i j, IsSmoothOver S.slice fun t x => C t x i j) {φ : PairPath}
    (hφ : φ ∈ S.testSections) : (fun t => applyMatrix (C t) (φ t)) ∈ S.testSections := by
  obtain ⟨h1, h2, h3, K, hK, hKS, h0⟩ := hφ
  have h4 (i : Fin 4) : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] =>
      C p.1 (‖p.2‖⁻¹ • p.2) i 0 • (φ p.1).1 (‖p.2‖⁻¹ • p.2) +
        ∑ l : Fin 3, C p.1 (‖p.2‖⁻¹ • p.2) i l.succ • (φ p.1).2 l (‖p.2‖⁻¹ • p.2)) {p | p.2 ≠ 0} :=
    (contDiffOn_smul hS (hC i 0) h1 hK hKS fun t x hx => (h0 t x hx).1).add
      (ContDiffOn.sum fun l _ => contDiffOn_smul hS (hC i l.succ) (f := fun t => (φ t).2 l) (h2 l)
        hK hKS fun t x hx => (h0 t x hx).2 l)
  have h5 (t : ℝ) (x : ℍ[ℝ]) (i : Fin 4) : (C t x i 0 • (φ t).1 x +
      ∑ l : Fin 3, C t x i l.succ • (φ t).2 l x).re = 0 :=
    imaginary.add_mem (imaginary.smul_mem _ (h3 t x).1)
      (imaginary.sum_mem fun l _ => imaginary.smul_mem _ ((h3 t x).2 l))
  refine ⟨h4 0, fun a => h4 a.succ, fun t x => ⟨h5 t x 0, fun a => h5 t x a.succ⟩, K, hK, hKS,
    fun t x hx => ?_⟩
  have h6 := h0 t x hx
  simp [applyMatrix, h6.1, h6.2]

/-- **The linear forms** that integrate against smooth sections with compact support are bounded. -/
theorem SquareSpace.exists_form {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : S.SquareSpace N ε Y) (h : S.IsQuadratic N) {q : SectionClass → ℝ} (hq : q ∈ S.forms) :
    ∃ l : Y →L[ℝ] ℝ, ∀ u : A.space, q u = l (A.equiv u) := by
  obtain ⟨_, ⟨η, hη, rfl⟩, rfl⟩ := hq
  obtain ⟨C, hC⟩ := exists_lintegral_valueInner_le h ε hη
  have h1 (u : A.space) : S.normSq N ε u < ⊤ := (A.mem_space_iff.1 u.2).2
  have h2 (u : A.space) (c : ℝ) (w : A.space) : integralAgainst η (ofClass (u + c • w : A.space)) =
      integralAgainst η (ofClass u) + c * integralAgainst η (ofClass w) :=
    integralAgainst_add_smul h hη (h1 u) (h1 w) c
  let l : A.space →ₗ[ℝ] ℝ :=
    { toFun := fun u => integralAgainst η (ofClass u)
      map_add' := fun u w => by simpa using h2 u 1 w
      map_smul' := fun c u => by
        have h3 : integralAgainst η (ofClass (0 : A.space)) = 0 := by simpa using h2 0 1 0
        have h4 := h2 0 c u
        rwa [zero_add, h3, zero_add] at h4 }
  refine ⟨(l ∘ₗ A.equiv.symm.toLinearMap).mkContinuous C fun y => ?_, fun u => ?_⟩
  · have h3 := (enorm_integral_le_lintegral_enorm _).trans (hC (A.equiv.symm y))
    rw [A.normSq_eq, LinearEquiv.apply_symm_apply, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _)
      (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg y), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg, ← ofReal_norm,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    have h4 : integralAgainst η (ofClass (A.equiv.symm y)) =
        ∫ p, valueInner (valueAt η p) ((A.equiv.symm y : SectionClass) p) ∂cylinderMeasure := by
      simp only [integralAgainst_eq, valueAt_ofClass]
    exact (congrArg (fun c : ℝ => ‖c‖) h4).trans_le h3
  · exact congrArg l (A.equiv.symm_apply_apply u).symm

private theorem inner_flat (v w : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) : ⟪flat v, flat w⟫ = valueInner v w :=
  (PiLp.inner_apply _ _).trans (Fin.sum_univ_succ _)

private theorem inner_turn (P : Matrix (Fin 4) (Fin 4) ℝ) (v w : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) :
    ⟪turn Pᵀ v, w⟫ = ⟪v, turn P w⟫ := by
  have h1 (i : Fin 4) : ⟪∑ j, Pᵀ i j • v j, w i⟫ = ∑ j, P j i * ⟪v j, w i⟫ := by
    simp only [sum_inner, real_inner_smul_left, Matrix.transpose_apply]
  have h2 (j : Fin 4) : ⟪v j, ∑ i, P j i • w i⟫ = ∑ i, P j i * ⟪v j, w i⟫ := by
    simp only [inner_sum, real_inner_smul_right]
  exact ((PiLp.inner_apply _ _).trans (Finset.sum_congr rfl fun i _ => h1 i)).trans
    (Finset.sum_comm.trans
      ((PiLp.inner_apply _ _).trans (Finset.sum_congr rfl fun j _ => h2 j)).symm)

/-- The linear forms that integrate against smooth sections with compact support are inner products
with such sections. -/
theorem IsNormFrame.exists_integralAgainst_eq (h : S.IsNormFrame N M) (hr : S.IsVolume μ r) (ε : ℝ)
    {η : PairPath} (hη : η ∈ S.testSections) : ∃ φ ∈ S.testSections, ∀ u : PairPath,
      integralAgainst η u =
        ∫ x, Real.exp (2 * ε * (r x).1) * ⟪readPath M r φ x, readPath M r u x⟫ ∂μ := by
  let C : Gram4 := fun t x => (Real.exp (-(2 * ε * t)) * (S.density t x)⁻¹) • ((M t x)ᵀ * M t x)⁻¹
  have hC (i j : Fin 4) : IsSmoothOver S.slice fun t x => C t x i j := by
    have h5 (i j : Fin 4) : IsSmoothOver S.slice fun t x => ((M t x)ᵀ * M t x) i j :=
      show ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => ∑ k, M q.1 (‖q.2‖⁻¹ • q.2) k i *
        M q.1 (‖q.2‖⁻¹ • q.2) k j) _ from
          ContDiffOn.sum fun k _ => (h.isSmoothOver k i).mul (h.isSmoothOver k j)
    have h6 : ContDiff ℝ ∞ fun q : ℝ × ℍ[ℝ] => Real.exp (-(2 * ε * q.1)) := by fun_prop
    exact (h6.contDiffOn.mul (h.isSmoothOver_density.inv fun q hq => (h.density_pos hq).ne')).mul
      (IsSmoothOver.matrix_inv (M := fun t x => (M t x)ᵀ * M t x) h5 (fun hx => by
        simpa using h.det_ne_zero hx) i j)
  set φ : PairPath := fun t => applyMatrix (C t) (η t)
  refine ⟨φ, applyMatrix_mem_testSections h.isOpen hC hη, fun u => ?_⟩
  let g (p : ℝ × EuclideanSpace ℝ (Fin 4)) : ℝ := Real.exp (2 * ε * p.1) *
    ⟪turn (M p.1 (toQuaternion p.2)) (flat (valueAt φ p)),
      turn (M p.1 (toQuaternion p.2)) (flat (valueAt u p))⟫
  have h1 (x : X) : g ((r x).1, linearIsometryEquivTuple (r x).2) =
      Real.exp (2 * ε * (r x).1) * ⟪readPath M r φ x, readPath M r u x⟫ := by
    have h2 : toQuaternion (linearIsometryEquivTuple (r x).2) = (r x).2 :=
      linearIsometryEquivTuple.symm_apply_apply _
    simp only [g, readPath_eq, valueAt, h2]
  simp only [← h1]
  rw [← hr.integral_eq g, integralAgainst_eq,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S.part) fun p hp => ?_]
  · refine setIntegral_congr_fun hr.measurableSet fun p hp => ?_
    have h5 : flat (valueAt φ p) = turn (C p.1 (toQuaternion p.2)) (flat (valueAt η p)) :=
      PiLp.ext fun i => by
        refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
        refine Fin.cases ?_ (fun a => ?_) i <;> rfl
    have h6 := (h.density_pos hp).ne'
    have h7 : IsUnit ((M p.1 (toQuaternion p.2))ᵀ * M p.1 (toQuaternion p.2)).det := by
      simpa using h.det_ne_zero hp
    simp only [g]
    rw [h5, ← inner_turn, turn_turn_eq, turn_turn_eq, Matrix.mul_smul, Matrix.mul_nonsing_inv _ h7,
      turn_smul_one, real_inner_smul_left, inner_flat, Real.exp_neg]
    field_simp
  · rw [valueAt_eq_zero_of_test hη hp]
    simp [valueInner]

/-- **The smooth sections with compact support are dense** in the square integrable sections. -/
theorem IsNormFrame.dense (h : S.IsNormFrame N M) (hr : S.IsVolume μ r)
    {A : S.SquareSpace N ε (Lp (ImaginaryForm 4) 2 μ)} (hA : ∀ u ∈ A.space, ∀ y, A.Is u y ↔
      ∀ᵐ x ∂μ, toForm (y x) = Real.exp (ε * (r x).1) • readPath M r (ofClass u) x) :
    Dense {y | ∃ φ ∈ S.testSections, A.Is (toClass φ) y} := by
  have h1 {φ : PairPath} (hφ : φ ∈ S.testSections) : toClass φ ∈ A.space :=
    A.mem_space_iff.2 (h.isQuadratic.toClass_mem ε hφ)
  have h2 {φ ψ : PairPath} (hφ : φ ∈ S.testSections) (hψ : ψ ∈ S.testSections) (c : ℝ)
      {y z : Lp (ImaginaryForm 4) 2 μ} (hy : A.Is (toClass φ) y) (hz : A.Is (toClass ψ) z) :
      A.Is (toClass (φ + c • ψ)) (y + c • z) := by
    rw [toClass_add_smul (aestronglyMeasurable_of_test hφ) (aestronglyMeasurable_of_test hψ), ← hy,
      ← hz]
    unfold SquareSpace.Is
    simp
  have h00 : (0 : PairPath) ∈ S.testSections :=
    ⟨contDiffOn_const, fun _ => contDiffOn_const, fun _ _ => ⟨rfl, fun _ => rfl⟩, ∅,
      isCompact_empty, fun _ h => h.elim, fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩
  have h0 : A.Is (toClass 0) 0 := by
    rw [toClass_zero]
    exact congrArg Subtype.val (map_zero A.equiv.symm)
  let D : Submodule ℝ (Lp (ImaginaryForm 4) 2 μ) :=
    { carrier := {y | ∃ φ ∈ S.testSections, A.Is (toClass φ) y}
      add_mem' := by
        rintro y z ⟨φ, hφ, hy⟩ ⟨ψ, hψ, hz⟩
        exact ⟨_, add_smul_mem_testSections hφ hψ 1, by simpa using h2 hφ hψ 1 hy hz⟩
      zero_mem' := ⟨0, h00, h0⟩
      smul_mem' := by
        rintro c y ⟨φ, hφ, hy⟩
        exact ⟨_, add_smul_mem_testSections h00 hφ c, by simpa using h2 h00 hφ c h0 hy⟩ }
  suffices h : Dense (D : Set (Lp (ImaginaryForm 4) 2 μ)) from h
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  set f := A.equiv.symm y with hf
  suffices h3 : (f : SectionClass) = 0 by
    have h4 : f = 0 := Subtype.ext h3
    rw [← A.equiv.apply_symm_apply y, ← hf, h4, map_zero]
  have hS : S.IsOpenPart := ⟨fun _ _ => h.norm_eq_one, _, h.isOpen, fun t x hx => by simp [hx]⟩
  refine eq_zero_of_forall_integralAgainst h.isQuadratic hS (A.mem_space_iff.1 f.2) fun η hη => ?_
  obtain ⟨φ, hφ, e⟩ := h.exists_integralAgainst_eq hr ε hη
  set z := A.equiv ⟨_, h1 hφ⟩
  have hz : A.Is (toClass φ) z := A.is_equiv ⟨_, h1 hφ⟩
  have h3 : ⟪z, y⟫ = 0 := (Submodule.mem_orthogonal _ _).1 hy z ⟨φ, hφ, hz⟩
  rw [← h3, e, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hA _ hz.mem z).1 hz, (hA f f.2 y).1 (A.is_symm y),
    hr.quasiMeasurePreserving.ae (coeFn_toClass (aestronglyMeasurable_of_test hφ))] with x h5 h6 h7
  have h8 : toQuaternion (linearIsometryEquivTuple (r x).2) = (r x).2 :=
    linearIsometryEquivTuple.symm_apply_apply _
  rw [← toForm.inner_map_map, h5, h6, readPath_ofClass _ _ (toClass φ), h7,
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← Real.exp_add, ← two_mul,
    ← mul_assoc]
  simp only [readPath_eq M r φ, valueAt, h8]

end SquareSpace

end SobolevData

end SingularInstanton
