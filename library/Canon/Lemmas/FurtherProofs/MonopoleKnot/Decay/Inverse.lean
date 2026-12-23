/-
Where the functional is Morse, the extended Hessian is bounded below in all Sobolev norms.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.DualEstimate

/-!
# The inverse of the extended Hessian

On the sections orthogonal to its kernel the extended Hessian gains one derivative in every Sobolev
norm.  So, where the functional is Morse, every variation of the pair is the sum of one along its
gauge orbit and one orthogonal to it, of the same size, and on the latter the derivative of the
gradient gains one derivative.

## Main results

* `FurtherProofs.MonopoleKnot.exists_jetNorm_le_sliceOperator`: the gain.
* `FurtherProofs.MonopoleKnot.IsMorseAt.exists_orbitDirection_add`: the splitting.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed
open SeibergWitten (direction contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {x : MonopoleFloer.Field Y}

include hu hu0 hq

/-- **The extended Hessian gains one derivative** in every Sobolev norm on the sections orthogonal
to its kernel. -/
theorem exists_jetNorm_le_sliceOperator (hx : IsSmoothField x) (k : ℕ) : ∃ C : ℝ,
    ∀ v : FrameFields he SpinorPair,
      (∀ z, sliceOperator (contMDiff_direction he u hu hu0) hq.smooth hx z = 0 → ⟪z, v⟫ = 0) →
        jetNorm e (k + 1) ⇑v ≤
          C * jetNorm e k ⇑(sliceOperator (contMDiff_direction he u hu hu0) hq.smooth hx v) := by
  have hn := contMDiff_direction he u hu hu0
  set A := sliceOperator (he := he) hn hq.smooth hx with hA
  have hσ := isCliffordSystem_sliceSymbol
  -- one derivative is gained if the section is bounded
  have gain : ∀ (k : ℕ) (B : ℝ), (∀ v : FrameFields he SpinorPair, (∀ z, A z = 0 → ⟪z, v⟫ = 0) →
      jetNorm e k ⇑v ≤ B * jetNorm e k ⇑(A v)) → ∃ C, 0 ≤ C ∧ ∀ v : FrameFields he SpinorPair,
        (∀ z, A z = 0 → ⟪z, v⟫ = 0) →
          jetNorm e (k + 1) ⇑v ≤ C * jetNorm e k ⇑(A v) := fun k B hB => by
    obtain ⟨E, hE, hE'⟩ := jetNorm_succ_le_of_diracType he hσ.skew hσ.clifford
      (contMDiff_sliceTerm (he := he) hu hu0 hx) k
    obtain ⟨D, hD⟩ := exists_jetNorm_perturbationOperator_le (he := he) hq.smooth hx hq k
    refine ⟨E * (1 + (|D| + 1) * |B|), by positivity, fun v hv => (hE' v v.contMDiff).trans ?_⟩
    have h1 : systemApply sliceSymbol (sliceTerm u x he) e ⇑v =
        ⇑(A v) - ⇑(perturbationOperator (he := he) hq.smooth hx v) := by
      rw [← coe_sliceOperator_zero hn hx, hA, sliceOperator_eq_add hn hq.smooth hx,
        LinearMap.add_apply, FrameFields.coe_add, add_sub_cancel_right]
    have h2 := jetNorm_sub_le he k (A v).contMDiff
      (perturbationOperator (he := he) hq.smooth hx v).contMDiff
    have h3 := hD v
    have h4 := hB v hv
    have h5 := jetNorm_nonneg (e := e) k ⇑v
    have h6 := jetNorm_nonneg (e := e) k ⇑(A v)
    rw [h1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hE
    nlinarith [le_abs_self D, le_abs_self B, abs_nonneg D, abs_nonneg B,
      mul_le_mul_of_nonneg_right (le_abs_self D) h5, mul_le_mul_of_nonneg_right (le_abs_self B) h6]
  have key : ∀ k : ℕ, ∃ B, ∀ v : FrameFields he SpinorPair, (∀ z, A z = 0 → ⟪z, v⟫ = 0) →
      jetNorm e k ⇑v ≤ B * jetNorm e k ⇑(A v) := fun k => by
    induction k with
    | zero =>
      obtain ⟨C, hC⟩ := exists_norm_le_sliceOperator (he := he) hu hu0 hq hx
      exact ⟨C, fun v hv => by simpa only [FrameFields.norm_eq, jetNorm] using hC v hv⟩
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih
      obtain ⟨C, hC, hC'⟩ := gain k B hB
      exact ⟨C, fun v hv =>
        (hC' v hv).trans (mul_le_mul_of_nonneg_left (jetNorm_mono k.le_succ _) hC)⟩
  obtain ⟨B, hB⟩ := key k
  exact (gain k B hB).imp fun C hC => hC.2

/-- At a stationary pair the image of the derivative of the gradient is orthogonal to the gauge
orbit. -/
theorem IsStationary.orbitAdjoint_fieldDerivative (hx : IsStationary he u q x)
    {h : MonopoleFloer.Field Y} (hh : IsSmoothField h) :
    orbitAdjoint he u x (fieldDerivative (gradient he u q) ![h] x) = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hD := isSmoothField_fieldDerivative (isSmoothMap_gradient hn hq.smooth) hx.smooth hh
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (orbitAdjoint he u x (fieldDerivative (gradient he u q) ![h] x)) :=
    (isSmoothExtended_pairHessian hn hq.smooth hx.smooth (w := (0, _)) ⟨contMDiff_const, hD⟩).1
  have h1 := fieldInner_orbitDirection (he := he) hn hx.smooth hD hf
  rw [fieldInner_comm, hx.fieldInner_fieldDerivative_orbitDirection hu hu0 hq hh hf] at h1
  have h2 : FrameFields.mk he _ hf = 0 := inner_self_eq_zero (𝕜 := ℝ).1 h1.symm
  exact congrArg DFunLike.coe h2

/-- The extended Hessian loses at most one derivative in every Sobolev norm. -/
theorem exists_jetNorm_pairHessian_le (hx : IsSmoothField x) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ w : Extended Y, IsSmoothExtended w →
      jetNorm e k (extendedSection (pairHessian he u q x w)) ≤
        C * jetNorm e (k + 1) (extendedSection w) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨C, hC, hC'⟩ := exists_jetNorm_firstOrder_le he k
    (Z := fun i _ => sliceSymbol i) (fun _ => contMDiff_const)
    (contMDiff_sliceTerm (he := he) hu hu0 hx)
  have hqs : IsSmoothMap q := hq.smooth
  obtain ⟨D, hD⟩ := exists_jetNorm_perturbationOperator_le (he := he) hqs hx hq k
  refine ⟨C + |D|, by positivity, fun w hw => ?_⟩
  set v : FrameFields he SpinorPair := .mk he (extendedSection w) (contMDiff_extendedSection hw)
  have h1 : extendedSection (pairHessian he u q x w) =
      ⇑(sliceOperator (he := he) hn isSmoothMap_zero hx v) +
        ⇑(perturbationOperator (he := he) hqs hx v) := by
    rw [← FrameFields.coe_add, ← LinearMap.add_apply, ← sliceOperator_eq_add]
    exact congrArg (fun w => extendedSection (pairHessian he u q x w))
      (extendedSection.symm_apply_apply w).symm
  rw [h1, add_mul]
  refine (jetNorm_add_le he k (FrameFields.contMDiff _) (FrameFields.contMDiff _)).trans
    (add_le_add ?_ ?_)
  · rw [coe_sliceOperator_zero]
    exact hC' v v.contMDiff
  · exact (hD v).trans (mul_le_mul (le_abs_self D) (jetNorm_mono k.le_succ _) (jetNorm_nonneg _ _)
      (abs_nonneg D))

/-- **Variations along the gauge orbit and orthogonal to it.** -/
theorem IsMorseAt.exists_orbitDirection_add (hx : IsMorseAt he u q x) (k : ℕ) : ∃ C : ℝ,
    (∀ h, IsSmoothField h → ∃ (f : Y → ℝ) (v : MonopoleFloer.Field Y),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ IsSmoothField v ∧ h = orbitDirection he u x f + v ∧
      orbitAdjoint he u x v = 0 ∧ jetNorm e (k + 1) f ≤ C * fieldNorm e k h ∧
      fieldNorm e k v ≤ C * fieldNorm e k h) ∧
    ∀ v, IsSmoothField v → orbitAdjoint he u x v = 0 →
      fieldNorm e (k + 1) v ≤ C * fieldNorm e k (fieldDerivative (gradient he u q) ![v] x) := by
  have hn := contMDiff_direction he u hu hu0
  have hg := isSmoothMap_gradient hn hq.smooth
  obtain ⟨C₁, h1⟩ := exists_jetNorm_le_sliceOperator (he := he) hu hu0 hq hx.smooth k
  obtain ⟨C₂, h2⟩ := exists_jetNorm_extendedSection_le he k
  obtain ⟨C₃, h3⟩ := exists_fieldNorm_symm_le he k
  obtain ⟨C₄, h4⟩ := exists_fieldNorm_symm_le he (k + 1)
  obtain ⟨C₅, hC₅, h5⟩ := exists_jetNorm_pairHessian_le hu hu0 hq hx.smooth k
  -- the first component of a triple, and the triple without it
  let P : SpinorPair →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ ∘L
    ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ) ∘L valueTriple
  let Q : SpinorPair →L[ℝ] SpinorPair := ContinuousLinearMap.id ℝ _ +
    P.smulRight (WithLp.toLp 2 ((1 : ℍ[ℝ]), (0 : ℍ[ℝ])))
  have hP : ∀ w : Extended Y, w.1 = fun y => P (extendedSection w y) := fun w =>
    (congrArg Prod.fst (extendedSection.symm_apply_apply w)).symm
  have hQ : ∀ w : Extended Y, extendedSection (0, w.2) = fun y => Q (extendedSection w y) :=
    fun w => funext fun y => by
      change _ = extendedSection w y + P (extendedSection w y) • WithLp.toLp 2 (1, 0)
      rw [← congrFun (hP w) y]
      refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_) <;> simp [extendedSection_apply]
      rw [← Algebra.algebraMap_eq_smul_one, Quaternion.algebraMap_def, sub_add_cancel]
  have h0 : ∀ j (h : MonopoleFloer.Field Y), 0 ≤ fieldNorm e j h := fun j h => Real.sqrt_nonneg _
  have hB : ∀ v : FrameFields he SpinorPair,
      (∀ z, sliceOperator hn hq.smooth hx.smooth z = 0 → ⟪z, v⟫ = 0) →
        (pairHessian he u q x (extendedSection.symm v)).1 = 0 → jetNorm e (k + 1) ⇑v ≤
          |C₁| * |C₂| * fieldNorm e k (pairHessian he u q x (extendedSection.symm v)).2 :=
    fun v hv hv0 => by
      have hs := isSmoothExtended_pairHessian (he := he) hn hq.smooth hx.smooth
        (isSmoothExtended_symm v.contMDiff)
      have h6 := h2 _ hs.2
      rw [show ((0 : Y → ℝ), (pairHessian he u q x (extendedSection.symm v)).2) =
        pairHessian he u q x (extendedSection.symm v) from Prod.ext hv0.symm rfl] at h6
      rw [mul_assoc]
      exact (h1 v hv).trans (mul_le_mul (le_abs_self _) (h6.trans (mul_le_mul_of_nonneg_right
        (le_abs_self _) (h0 _ _))) (jetNorm_nonneg _ _) (abs_nonneg _))
  set B := |C₁| * |C₂|
  have hB0 : 0 ≤ B := by positivity
  refine ⟨‖P‖ * B + |C₃| * (C₅ * (‖Q‖ * B)) + |C₄| * B, fun h hh => ?_, fun v hv hv0 => ?_⟩
  · obtain ⟨v₀, hv₀, hv₀'⟩ := (solvableOperator_sliceOperator hq.smooth hx.smooth hq hu hu0
      hn).exists_apply_sub_eq 0
        (f := .mk he (extendedSection (0, h)) (contMDiff_extendedSection ⟨contMDiff_const, hh⟩))
        fun z hz => (real_inner_comm _ _).trans
          (hx.inner_extendedSection_eq_zero hu hu0 hq (by simpa using hz) _)
    rw [zero_smul, sub_zero] at hv₀
    set w := extendedSection.symm ⇑v₀
    have hw : IsSmoothExtended w := isSmoothExtended_symm v₀.contMDiff
    have hwh : pairHessian he u q x w = (0, h) :=
      extendedSection.injective (congrArg DFunLike.coe hv₀)
    have hv := isSmoothField_fieldDerivative hg hx.smooth hw.2
    have hwB := hB v₀ (fun z hz => (real_inner_comm _ _).trans (hv₀' z (by simpa using hz)))
      (congrArg Prod.fst hwh)
    rw [hwh] at hwB
    have hwv : extendedSection w = ⇑v₀ := extendedSection.apply_symm_apply _
    have h6 : pairHessian he u q x (0, w.2) =
        (0, fieldDerivative (gradient he u q) ![w.2] x) := by
      rw [pairHessian, orbitDirection_zero, add_zero]
      exact Prod.ext (show orbitAdjoint he u x w.2 = 0 from congrArg Prod.fst hwh) rfl
    have h7 := h3 _ (contMDiff_extendedSection
      (w := (0, fieldDerivative (gradient he u q) ![w.2] x)) ⟨contMDiff_const, hv⟩)
    have h8 := h5 (0, w.2) ⟨contMDiff_const, hw.2⟩
    rw [LinearEquiv.symm_apply_apply] at h7
    rw [h6, hQ w, hwv] at h8
    have h9 := jetNorm_clm_le he Q (k + 1) v₀.contMDiff
    have h10 := jetNorm_clm_le he P (k + 1) v₀.contMDiff
    rw [← hwv, ← hP, hwv] at h10
    have p1 : 0 ≤ ‖P‖ * B * fieldNorm e k h := mul_nonneg (by positivity) (h0 _ _)
    have p2 : 0 ≤ |C₃| * (C₅ * (‖Q‖ * B)) * fieldNorm e k h := mul_nonneg (by positivity) (h0 _ _)
    have p3 : 0 ≤ |C₄| * B * fieldNorm e k h := mul_nonneg (by positivity) (h0 _ _)
    refine ⟨w.1, _, hw.1, hv, ?_, hx.orbitAdjoint_fieldDerivative hu hu0 hq hw.2, ?_, ?_⟩
    · rw [add_comm]
      exact (congrArg Prod.snd hwh).symm
    · linarith [mul_le_mul_of_nonneg_left hwB (norm_nonneg P)]
    · linarith [mul_le_mul (le_abs_self C₃) (h8.trans (mul_le_mul_of_nonneg_left (h9.trans
        (mul_le_mul_of_nonneg_left hwB (norm_nonneg Q))) hC₅)) (jetNorm_nonneg _ _) (abs_nonneg C₃)]
  · have h6 : pairHessian he u q x (0, v) = (0, fieldDerivative (gradient he u q) ![v] x) := by
      rw [pairHessian, orbitDirection_zero, add_zero, hv0]
    have hs := contMDiff_extendedSection (w := (0, v)) ⟨contMDiff_const, hv⟩
    have h7 := hB (.mk he _ hs) fun z hz => hx.inner_extendedSection_eq_zero hu hu0 hq hz hs
    rw [FrameFields.coe_mk, LinearEquiv.symm_apply_apply, h6] at h7
    have h7 := h7 rfl
    have h8 := h4 _ hs
    rw [LinearEquiv.symm_apply_apply] at h8
    have p1 := mul_nonneg (show 0 ≤ ‖P‖ * B + |C₃| * (C₅ * (‖Q‖ * B)) by positivity)
      (h0 k (fieldDerivative (gradient he u q) ![v] x))
    linarith [mul_le_mul (le_abs_self C₄) h7 (jetNorm_nonneg _ _) (abs_nonneg C₄)]

end FurtherProofs.MonopoleKnot
