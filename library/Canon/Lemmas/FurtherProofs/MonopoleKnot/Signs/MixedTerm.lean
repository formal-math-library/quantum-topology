/-
The path from the operator of a pair to that of the point of the blow-up above it.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TermExtension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TrajectoryTerm

/-!
# From pairs to the blow-up

A point of the blow-up off the boundary has an operator which orients it, and the pair below it has
an extended Hessian.  The stretchings of the spinors connect them, by a path of operators of the
same kind.

## Main definition

* `FurtherProofs.MonopoleKnot.mixedTerm hn hq hc hr z`: the terms of order zero.

## Main results

* `FurtherProofs.MonopoleKnot.stretch_mul_mixedTerm_sub`: the operators.
* `FurtherProofs.MonopoleKnot.IsConvergingPoints.exists_continuous_mixedTerm`: their extensions
  along converging points depend continuously on the parameter.
-/

open Set Module Filter Topology UniformSpace MeasureTheory Manifold MonopoleFloer
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction)
open scoped Manifold ContDiff Quaternion
open scoped BoundedContinuousFunction RealInnerProductSpace unitInterval

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {c : BlownUp Y}

omit [IsManifold (𝓡 3) ∞ Y] [BorelSpace Y] [CompactSpace Y] [MeasurableSpace Y] in
/-- The pair below a smooth point is smooth. -/
theorem isSmoothField_blowDown (hc : IsSmoothField (c.form, c.spinor)) : IsSmoothField c.blowDown :=
  ⟨hc.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩

/-- Mixtures of the identity and a stretching are stretchings. -/
theorem smul_one_add_smul_stretch (f : FrameFields e.isFrame SpinorPair) (z r : ℝ) :
    (1 - z) • 1 + z • stretch e f r = stretch e f (1 - z + z * r) := by
  simp only [stretch]
  module

/-- Stretchings along the spinor of a point have inverses. -/
theorem stretch_mul_stretch_inv (hc : IsConfiguration e.toFun c) {t : ℝ} (ht : t ≠ 0) :
    stretch e (spinorField e hc.1.2) t * stretch e (spinorField e hc.1.2) t⁻¹ = 1 :=
  (stretch_mul_stretch _ hc.2.2 t t⁻¹).trans (by simp [stretch, ht])

/-- The inner product of a stretched section with a spinor that is orthogonal to the fixed one. -/
theorem inner_stretch {φ ψ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (h : ∀ y, ⟪ψ y, φ y⟫ = 0) (ρ : ℝ)
    (v : FrameFields e.isFrame SpinorPair) :
    ⟪spinorField e hψ, stretch e (spinorField e hφ) ρ v⟫ = ρ * ⟪spinorField e hψ, v⟫ := by
  have key := inner_tripleField (e := e) (ψ := ψ) ⟨contMDiff_const, contMDiff_const, hψ⟩
  have h1 : ⟪spinorField e hψ, spinorField e hφ⟫ = 0 :=
    (key _).trans (integral_eq_zero_of_ae (ae_of_all _ fun y => by
      simpa [spinorField, tripleField] using h y))
  have h2 : ⟪spinorField e hψ, fieldMul e (contMDiff_const (c := sectionSpinor)) v⟫ =
      ⟪spinorField e hψ, v⟫ := (key _).trans (key v).symm
  simp only [stretch, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    inner_add_right, real_inner_smul_right, h1, h2, Module.End.one_apply]
  ring

/-- Stretchings are injective. -/
theorem eq_zero_of_stretch_eq_zero (hc : IsConfiguration e.toFun c) {t : ℝ}
    (ht : t ≠ 0) {v : FrameFields e.isFrame SpinorPair}
    (h : stretch e (spinorField e hc.1.2) t v = 0) : v = 0 := by
  have h1 := LinearMap.congr_fun (stretch_mul_stretch_inv hc (inv_ne_zero ht)) v
  rwa [inv_inv, Module.End.mul_apply, h, map_zero, Module.End.one_apply, eq_comm] at h1

section Point

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) (hq : IsSmoothMap q)
  (hc : IsConfiguration e.toFun c) (hr : c.radius ≠ 0) (z : ℝ)

/-- The triple of the term of rank one. -/
theorem symm_orbitTerm (v : FrameFields e.isFrame SpinorPair) :
    extendedSection.symm ⇑(orbitTerm hn hc v) =
      ⟪spinorField e (contMDiff_spinorSMul (he := e.isFrame) (u := u) hn (contMDiff_const
        (c := Complex.I)) hc.1.2), v⟫ • ((fun y => ‖c.spinor y‖ ^ 2, 0) : Extended Y) := by
  rw [orbitTerm, LinearMap.smulRight_apply, FrameFields.coe_smul, map_smul]
  exact congrArg (_ • ·) (extendedSection.symm_apply_apply _)

/-- **The terms of order zero** in the operators from the extended Hessian of the pair below a point
of the blow-up to the operator of the point. -/
def mixedTerm : End ℝ (FrameFields e.isFrame SpinorPair) :=
  stretch e (spinorField e hc.1.2) (1 - z + z * c.radius)⁻¹ *
    ((1 - z) • pairTerm hn hq (pairSection e.isFrame (isSmoothField_blowDown hc.1)) +
      z • (stretch e (spinorField e hc.1.2) c.radius * pointTerm hn hq hc hr))

theorem mixedTerm_zero : mixedTerm hn hq hc hr 0 =
    pairTerm hn hq (pairSection e.isFrame (isSmoothField_blowDown hc.1)) := by
  simp [mixedTerm, stretch]

theorem mixedTerm_one : mixedTerm hn hq hc hr 1 = pointTerm hn hq hc hr := by
  simp [mixedTerm, ← mul_assoc, stretch_inv_mul_stretch hc hr]

variable {z}

/-- **The operators on the path**, after a stretching. -/
theorem stretch_mul_mixedTerm_sub (hz : 1 - z + z * c.radius ≠ 0) :
    stretch e (spinorField e hc.1.2) (1 - z + z * c.radius) *
      (mixedTerm hn hq hc hr z - freeOperator hn) =
    sliceOperator hn hq (isSmoothField_blowDown hc.1) *
      stretch e (spinorField e hc.1.2) (1 - z + z * c.radius) +
    z • (orbitTerm hn hc - stretchDeriv e (spinorField e hc.1.2)
      (spinorField e (contMDiff_blownGradient hn hq hc hr)) c.radius
        (blownGradient e.isFrame u q c).2.1) := by
  set f := spinorField e hc.1.2
  have h2 : pairTerm hn hq (pairSection e.isFrame (isSmoothField_blowDown hc.1)) =
      sliceOperator hn hq (isSmoothField_blowDown hc.1) + freeOperator hn := by
    rw [← sub_eq_iff_eq_add, ← neg_sub, freeOperator_sub_pairTerm, neg_neg]
  rw [mul_sub, mixedTerm, ← mul_assoc, stretch_mul_stretch_inv hc hz, one_mul, h2, pointTerm,
    mul_add, ← mul_assoc, stretch_mul_stretch_inv hc hr, one_mul, ← smul_one_add_smul_stretch]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
  module

end Point

/-- The factor of a mixed stretching is positive. -/
theorem min_one_le_add_mul (z : I) (r : ℝ) : min 1 r ≤ 1 - z + z * r := by
  have h1 := mul_le_mul_of_nonneg_left (min_le_left 1 r) (sub_nonneg.2 z.2.2)
  have h2 := mul_le_mul_of_nonneg_left (min_le_right 1 r) z.2.1
  linarith

variable [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} (hq : IsTame e.isFrame u q)
  {δ : EReal → BlownUp Y}

include hu hu0

/-- **The operators on the path along converging points** depend continuously on the parameter. -/
theorem IsConvergingPoints.exists_continuous_mixedTerm
    (h : IsConvergingPoints hT hq.isSmoothMap δ) :
    ∃ B : I → ℝ →ᵇ (Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
        Completion (FrameFields e.isFrame SpinorPair)), Continuous B ∧ ∀ z : I,
      IsOrderZero hT (fun t : ℝ => mixedTerm hn hq.isSmoothMap (h.isConfiguration t)
        (h.radius_ne_zero t) z) (B z) ∧
      ∃ B₀ B₁, Tendsto (B z) atBot (𝓝 B₀) ∧ Tendsto (B z) atTop (𝓝 B₁) ∧
        (∀ v : FrameFields e.isFrame SpinorPair, B₀ v = (mixedTerm hn hq.isSmoothMap
          (h.isConfiguration ⊥) (h.radius_ne_zero ⊥) z v : Completion _)) ∧
        ∀ v : FrameFields e.isFrame SpinorPair, B₁ v = (mixedTerm hn hq.isSmoothMap
          (h.isConfiguration ⊤) (h.radius_ne_zero ⊤) z v : Completion _) := by
  obtain ⟨m, hm, hle⟩ := h.exists_le_radius
  have hf := isConvergingFamily_spinorField hu hu0 h.isConfiguration h.pairs
  have hρ (z : I) : IsConverging fun a => 1 - (z : ℝ) + z * (δ a).radius :=
    (IsConverging.const (1 - (z : ℝ))).add (h.radius.map ((z : ℝ) • .id ℝ ℝ))
  have hz (z : I) (a : EReal) : 1 - (z : ℝ) + z * (δ a).radius ≠ 0 :=
    ((lt_min one_pos ((h.isConfiguration a).2.1.lt_of_ne' (h.radius_ne_zero a))).trans_le
      (min_one_le_add_mul z _)).ne'
  let K₀ : convergingTerms hT :=
    ⟨_, pairTerm_mem_convergingTerms hu hu0 h.isConfiguration h.pairs h.radius hq⟩
  let K₁ : convergingTerms hT := ⟨_, h.pointTerm_mem hu hu0 hq⟩
  let R : convergingTerms hT := ⟨_, stretch_mem_convergingTerms hu hu0 hf h.radius⟩
  let P (z : I) : convergingTerms hT := ⟨_, stretch_mem_convergingTerms hu hu0 hf
    ((hρ z).inv (lt_min one_pos hm) fun t =>
      (min_le_min le_rfl (hle t)).trans (min_one_le_add_mul z _))⟩
  let Q (z : I) : convergingTerms hT := (1 - (z : ℝ)) • 1 + (z : ℝ) • R
  let K (z : I) : convergingTerms hT := (1 - (z : ℝ)) • K₀ + (z : ℝ) • (R * K₁)
  have hQ (z : I) (a : EReal) : (Q z).1 a = stretch e (spinorField e (h.isConfiguration a).1.2)
      (1 - z + z * (δ a).radius) := smul_one_add_smul_stretch _ _ _
  have hc : Continuous fun z => termExtension hT (P z * K z) := by
    refine continuous_termExtension_mul (R := Q) (fun z => Subtype.ext (funext fun a => ?_))
      (fun z => Subtype.ext (funext fun a => ?_)) ?_ ?_
    · refine (congrArg ((P z).1 a * ·) (hQ z a)).trans ?_
      simpa using stretch_mul_stretch_inv (h.isConfiguration a) (inv_ne_zero (hz z a))
    · exact (congrArg (· * (P z).1 a) (hQ z a)).trans
        (stretch_mul_stretch_inv (h.isConfiguration a) (hz z a))
    · simp only [Q, map_add, map_smul, map_one]
      fun_prop
    · simp only [K, map_add, map_smul]
      fun_prop
  exact ⟨_, hc, fun z => ⟨isOrderZero_termExtension (P z * K z),
    exists_tendsto_termExtension (P z * K z)⟩⟩

end FurtherProofs.MonopoleKnot
