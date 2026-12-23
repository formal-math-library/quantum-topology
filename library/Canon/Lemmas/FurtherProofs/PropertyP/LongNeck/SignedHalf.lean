/-
Solutions on a half of a long neck and functions which are defined up to sign.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MatchedFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SignedEnd

/-!
# Symmetries of the equation on a half

A signed field on a half of a long neck which commutes with the perturbation and is a gauge
transformation on the regions of the insertions carries regular solutions to regular solutions.
Their limits on the neck are related by the signed field on the slices.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.IsSymmetry`: such signed fields.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.HasRegularLimit.signedTransform`: transforms of solutions.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {w : M → ℍ[ℝ]} {A B X : Fin 4 → M → ℍ[ℝ]} {U : Set M}

/-- The difference of transforms has the same size. -/
theorem IsSignedField.norm_toForm_signedTransform_sub (hw : IsSignedField I q U w) (x : M) :
    ‖toForm (signedTransform e w A - signedTransform e w B) x‖ = ‖toForm (A - B) x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp [toForm, signedTransform_sub, hw.norm_eq_one x]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {he : IsLocalFrameOn I E ∞ e univ} {P : Perturbation (I := I) e q} {s : M → ℝ}

/-- **Limits of transforms** by signed fields. -/
theorem HasEndLimit.signedTransform (h : HasEndLimit he P s A X) (ht : IsTwist e q)
    (hs : Measurable s) (hA : IsConnection I q A) (hw : IsSignedField I q univ w)
    (hP : P.CommutesWith w) :
    HasEndLimit he P s (PropertyP.signedTransform e w A) (PropertyP.signedTransform e w X) where
  isConnection := hw.isConnection ht he h.isConnection
  selfDualCurvature_add i y hy := by
    rw [hw.selfDualCurvature_signedTransform he (fun i => (h.isConnection i).1),
      hP h.isConnection, ← add_mul, ← mul_add, h.selfDualCurvature_add i y hy,
      mul_zero, zero_mul]
  memLp := by
    have hc := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (((hw.isConnection ht he hA).sub (hw.isConnection ht he h.isConnection)) i).1.continuous)
    refine h.memLp.of_le (hc.aestronglyMeasurable.indicator (measurableSet_lt measurable_const hs))
      (.of_forall fun y => ?_)
    rw [norm_indicator_eq_indicator_norm, norm_indicator_eq_indicator_norm]
    exact indicator_le_indicator (hw.norm_toForm_signedTransform_sub y).le
  exists_norm_le := h.exists_norm_le.imp fun m hm y hy =>
    (hw.norm_toForm_signedTransform_sub y).trans_le (hm y hy)

end Forms

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {ι : Type*} {ϑ : Type}

/-- The signed field `w` on a half is a symmetry of the equation with the perturbation `P` and the
insertions `C`. -/
structure IsSymmetry (L : TwistedHalf f A c) [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
    (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ) (w : L.toPiece → ℍ[ℝ]) : Prop where
  isSignedField : IsSignedField (𝓡 4) pairTwist univ w
  exists_norm_le : ∃ K, ∀ i y, ‖signedTransform L.toPiece.frame w 0 i y‖ ≤ K
  commutesWith : P.CommutesWith w
  exists_isLocalGauge (i : ι) : ∃ u, IsLocalGauge (𝓡 4) pairTwist (C.region i) u ∧
    ∀ y ∈ C.region i, w y = u y ∨ w y = -u y

variable {L : TwistedHalf f A c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ} {w : L.toPiece → ℍ[ℝ]}
  (hw : L.IsSymmetry P C w) {B ξ : Fin 4 → L.toPiece → ℍ[ℝ]} {p : ι → L.toPiece}
include hw

/-- Transforms of bounded connections are bounded. -/
theorem IsSymmetry.exists_norm_signedTransform_le (hB : ∃ K, ∀ i y, ‖B i y‖ ≤ K) :
    ∃ K, ∀ i y, ‖signedTransform L.toPiece.frame w B i y‖ ≤ K := by
  obtain ⟨K, hK⟩ := hB
  obtain ⟨K', hK'⟩ := hw.exists_norm_le
  refine ⟨K + K', fun i y => (norm_le_norm_sub_add _
    (signedTransform L.toPiece.frame w 0 i y)).trans (add_le_add ?_ (hK' i y))⟩
  rw [signedTransform_sub]
  simpa [hw.isSignedField.norm_eq_one y] using hK i y

variable [Fintype ϑ]

/-- The conditions hold for the transform. -/
theorem IsSymmetry.value_signedTransform (hC : C.IsAdmissible P)
    (hB : IsConnection (𝓡 4) pairTwist B) (hp : ∀ i, p i ∈ C.region i)
    (h0 : C.value pairTwist B p = 0) :
    C.value pairTwist (signedTransform L.toPiece.frame w B) p = 0 := by
  choose u hu hwu using hw.exists_isLocalGauge
  have h1 := (hC.conditionTurn_eq L.toPiece.isTwist hB (hw.isSignedField.isConnection
    L.toPiece.isTwist L.toPiece.isLocalFrameOn hB) hu (fun i k y hy =>
      (hw.isSignedField.isDoubleGauge B).eq_gaugeTransform (hu i) (hwu i) k hy) hp).1
  rw [h1, h0, map_zero]

variable [Fintype ι]

/-- **Transforms of regular solutions.** -/
theorem IsSymmetry.isRegularToward (hC : C.IsAdmissible P)
    (h : IsRegularToward L.toPiece.isLocalFrameOn P C L.neckTime ξ B p) :
    IsRegularToward L.toPiece.isLocalFrameOn P C L.neckTime (signedTransform L.toPiece.frame w ξ)
      (signedTransform L.toPiece.frame w B) p := by
  have ht := L.toPiece.isTwist
  have hB := h.isSolution.isConnection
  have hp := fun i => hC.domain_subset i (h.mem_domain i)
  exact
    { isSolution := hw.isSignedField.isSolution ht L.toPiece.isLocalFrameOn hw.commutesWith
        h.isSolution
      exists_norm_le := hw.exists_norm_signedTransform_le h.exists_norm_le
      exists_hasGap := h.exists_hasGap.imp fun _ hK => hw.isSignedField.hasGap ht hK
      hasEndLimit := h.hasEndLimit.signedTransform ht
        L.isNeckTimeFunction.contMDiff.continuous.measurable hB hw.isSignedField hw.commutesWith
      mem_domain := h.mem_domain
      value_eq_zero := hw.value_signedTransform hC hB hp h.value_eq_zero
      isRegular := h.isRegular.of_isDoubleGauge ht hC hB
        (hw.isSignedField.isConnection ht L.toPiece.isLocalFrameOn hB) h.exists_norm_le
        (hw.exists_norm_signedTransform_le h.exists_norm_le) (hw.isSignedField.isDoubleGauge B)
        (fun a ha i x => hw.commutesWith.deriv_eq hw.isSignedField ht L.toPiece.isLocalFrameOn hB ha
          i x) hw.exists_isLocalGauge hp h.value_eq_zero }

variable [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [T2Space N] {β : Fin 3 → N → ℍ[ℝ]}

/-- **Transforms of regular solutions** with a limit by a symmetry which does not depend on the time
on the neck. -/
theorem HasRegularLimit.signedTransform (hC : C.IsAdmissible P) {θ : N → ℍ[ℝ]}
    (hθ : IsSignedField J pairTwist univ θ)
    (hwθ : ∀ t y, 0 < t → w (L.neck (t, y)) = θ y ∨ w (L.neck (t, y)) = -θ y)
    (h : L.HasRegularLimit P C β ξ B p) :
    L.HasRegularLimit P C (PropertyP.signedTransform f θ β)
      (PropertyP.signedTransform L.toPiece.frame w ξ)
      (PropertyP.signedTransform L.toPiece.frame w B) p where
  isRegularToward := hw.isRegularToward hC h.isRegularToward
  hasExpLimit := h.hasExpLimit.signedTransform L.isProductEnd hθ hwθ
  isConstantAt t ht := IsConstantAt.signedTransform L.isProductEnd hθ hwθ (one_pos.trans_le ht)
    (h.isConstantAt t ht)

end TwistedHalf

end FurtherProofs.PropertyP
