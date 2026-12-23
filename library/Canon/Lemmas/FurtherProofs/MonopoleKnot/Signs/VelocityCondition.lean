/-
The condition on variations which the velocity of a trajectory gives.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EndGap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.GivenBorders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TimeConditions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.VelocityPath

/-!
# Orientation by the velocity

The product with the velocity of a trajectory at one time is a condition on its variations.  For a
trajectory of index one it makes the linearised monopole equations an isomorphism.  The borders for
which this condition is positive are those which orient the trajectory by translations.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.velocityForm`: the condition.
* `FurtherProofs.MonopoleKnot.SliceDatum.velocityOperator`: the equations with this condition.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isGivenAt_velocityForm_iff`: the borders.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

/-- The values of the only equation of a framing at two solutions. -/
private theorem smul_eq_smul_of_isFraming {X : Type*} [AddCommGroup X] [Module ℝ X]
    {U : Submodule ℝ X} {Q₀ : Set (X → ℝ)} {b : SingularInstanton.Border X X} {P : X → X}
    (hP : IsLinearMap ℝ fun u : U => P u) (hb : b.IsFraming P U U Q₀) (hn : b.n = 1) {v w : U}
    (hv : P v = 0) (hw : P w = 0) (i : Fin b.n) : b.Q w i • v = b.Q v i • w := by
  obtain ⟨-, -, hadd, hsmul, h⟩ := hb
  have h0 : P (0 : U) = 0 := hP.map_zero
  have hQ0 : b.Q (0 : U) = 0 := by simpa using hsmul 0 0 U.zero_mem
  have h1 : P (b.Q w i • v - b.Q v i • w : U) = 0 := by
    refine (hP.map_sub _ _).trans ?_
    rw [hP.map_smul, hP.map_smul, hv, hw, smul_zero, smul_zero, sub_zero]
  have h2 : b.Q (b.Q w i • v - b.Q v i • w : U) = 0 := by
    have h2 : ((b.Q w i • v - b.Q v i • w : U) : X) = b.Q w i • (v : X) + -b.Q v i • (w : X) := by
      simp [sub_eq_add_neg]
    rw [h2, hadd _ (U.smul_mem _ v.2) _ (U.smul_mem _ w.2), hsmul _ _ v.2, hsmul _ _ w.2]
    funext j
    obtain rfl : i = j := by
      have : Subsingleton (Fin b.n) := hn ▸ inferInstance
      exact Subsingleton.elim i j
    simp [mul_comm]
  have h3 (u : U) (hu : P u = 0) (hu' : b.Q u = 0) : SingularInstanton.Border.extend P b.ψ b.Q b.M
      ((u : X), 0) = (0, 0) := by
    simp [SingularInstanton.Border.extend, hu, hu']
  have h4 := (h 0 U.zero_mem 0).unique ⟨(b.Q w i • v - b.Q v i • w).2, h3 _ h1 h2⟩
    ⟨U.zero_mem, h3 0 h0 hQ0⟩
  exact sub_eq_zero.1 (Subtype.ext (congrArg Prod.fst h4))

/-- The linearised equation along a trajectory is linear. -/
private theorem IsFlowLine.isLinearMap_pathOperator {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y} (hz : IsFlowLine he u q x y z)
    (hx : IsMonopole he u q x ∧ IsNondegenerate he u q (blowUp e x))
    (hy : IsMonopole he u q y ∧ IsNondegenerate he u q (blowUp e y)) :
    IsLinearMap ℝ fun v : slowPaths Y 0 =>
      pathOperator he u q (fun t => blowUp e (z t)) (fun _ => 0) v := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hzs := isSmoothField_slice hz.smooth
  obtain ⟨-, K, -, -, -, hK, -⟩ := exists_isGappedTerm_trajectory hu hu0 hq hx.2 hy.2
    (isConfiguration_blowUp he hx.1.smooth hx.1.spinor_ne_zero).2.ne'
    (isConfiguration_blowUp he hy.1.smooth hy.1.spinor_ne_zero).2.ne'
    (solvableOperator_freeOperator hu hu0 (SeibergWitten.contMDiff_direction he u hu hu0))
    (isTrajectory_blowUp hu hu0 hq hz hx.1 hy.1 ⟨hx.1.isCriticalPoint, rfl⟩
      ⟨hy.1.isCriticalPoint, rfl⟩)
    (tendsToPoint_blowUp he hzs hx.1.smooth hx.1.spinor_ne_zero hz.tendsto_atBot)
    (tendsToPoint_blowUp he hzs hy.1.smooth hy.1.spinor_ne_zero hz.tendsto_atTop)
  exact FurtherProofs.MonopoleKnot.isLinearMap_pathOperator hu hu0 hK

namespace SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}

/-- The velocity of a path of pairs as a section over the slice. -/
def velocityField (hz : IsSmoothFamily z) (t : ℝ) : FrameFields D.isLocalFrameOn SpinorPair :=
  .mk _ (extendedSection (0, timeDeriv 1 z t)) (contMDiff_extendedSection
    ⟨contMDiff_const, isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) t⟩)

/-- The product with the velocity at the time `t`. -/
def velocityForm (hz : IsSmoothFamily z) (t : ℝ) :
    Completion (SmoothSection D.pairs) →L[ℝ] Fin 1 → ℝ :=
  .pi fun _ => innerSL ℝ (D.sectionEquiv (velocityField hz t) : Completion (SmoothSection D.pairs))

/-- The linearised equations along a path with this condition. -/
abbrev velocityOperator (hz : IsSmoothFamily z) (t : ℝ) :
    D.spinc.pairs.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × (Fin 1 → ℝ) :=
  withForms (D.operator (D.pathEquiv (0, z))) (velocityForm hz t ∘L D.atTime t)

theorem velocityForm_apply (hz : IsSmoothFamily z) (t : ℝ)
    (v : FrameFields D.isLocalFrameOn SpinorPair) (i : Fin 1) :
    velocityForm hz t (D.sectionEquiv v : Completion (SmoothSection D.pairs)) i =
      fieldInner D.frame (timeDeriv 1 z t) (extendedSection.symm ⇑v).2 := by
  refine (Completion.inner_coe _ _).trans ((D.sectionEquiv.inner_map_map _ _).trans ?_)
  refine (FrameFields.inner_def _ _).trans (integral_congr_ae (ae_of_all _ fun y => ?_))
  have h1 := inner_extendedSection (0, timeDeriv 1 z t) (extendedSection.symm ⇑v) y
  rw [LinearEquiv.apply_symm_apply] at h1
  exact h1.trans (by simp)

section Conditions

variable (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) {t : ℝ}

/-- The velocity is orthogonal to the gauge orbits. -/
private theorem velocityForm_eq_zero {v : FrameFields D.isLocalFrameOn SpinorPair}
    {g : D.Slice → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hv : (extendedSection.symm ⇑v).2 = orbitDirection D.isLocalFrameOn D.field (z t) g) :
    velocityForm hz.smooth t (D.sectionEquiv v : Completion (SmoothSection D.pairs)) = 0 := by
  funext i
  rw [velocityForm_apply, hv, hz.flow, fieldInner_comm, fieldInner_neg_right, fieldInner_comm,
    fieldInner_gradient_orbitDirection hg D.contMDiff_field D.field_ne_zero D.isTame
      (isSmoothField_slice hz.smooth t), neg_zero]
  rfl

/-- The condition is positive on the velocity. -/
theorem velocityForm_velocityField_pos (hz : IsSmoothFamily z) (ht : timeDeriv 1 z t ≠ 0)
    (i : Fin 1) : 0 < velocityForm hz t
      (D.sectionEquiv (velocityField hz t) : Completion (SmoothSection D.pairs)) i := by
  rw [velocityForm_apply, velocityField, FrameFields.coe_mk, LinearEquiv.symm_apply_apply]
  exact (fieldInner_self_nonneg _ _).lt_of_ne' fun h => ht (eq_zero_of_fieldInner_self
    D.isLocalFrameOn (isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) t) h)

/-- The condition is positive on the velocity as a field over the cylinder. -/
theorem velocityForm_atTime_pos (hz : IsSmoothFamily z) (ht : timeDeriv 1 z t ≠ 0)
    {K : D.spinc.pairs.jets} (hK : D.spinc.pairs.IsJet K.1 (D.pathEquiv (0, timeDeriv 1 z)))
    (i : Fin 1) : 0 < velocityForm hz t (D.atTime t K) i := by
  rw [atTime_eq hK (v := velocityField hz t) (extendedSection.symm_apply_apply _)]
  exact velocityForm_velocityField_pos hz ht i

variable (hD : D.HasRegularLines) (hx : D.IsGenerator x) (hy : D.IsGenerator y)
  (h1 : D.flow x y = 1) (ht : timeDeriv 1 z t ≠ 0)

include hD hx hy h1 ht

/-- **The condition vanishes on no solution** along a trajectory of index one. -/
private theorem eq_zero_of_velocityForm (J : D.spinc.pairs.jets)
    (hJ : D.operator (D.pathEquiv (0, z)) J = 0)
    (h0 : velocityForm hz.smooth t (D.atTime t J) = 0) : J = 0 := by
  obtain ⟨K, hK⟩ := exists_isJet_timeDeriv hz (hD.isNondegenerate hx.1) (hD.isNondegenerate hy.1)
  have hm : ∃ s, z s ≠ z 0 := by
    by_contra! hm
    refine ht ?_
    rw [funext hm, timeDeriv_one]
    exact Prod.ext (funext fun y => deriv_const _ _) (funext fun y => deriv_const _ _)
  obtain ⟨c, rfl⟩ := (operator_eq_zero_iff hz hx hy hD h1 hm hK).1 hJ
  have h2 := congrFun h0 0
  rw [map_smul, map_smul, atTime_eq hK (v := velocityField hz.smooth t)
    (extendedSection.symm_apply_apply _)] at h2
  rw [(mul_eq_zero.1 h2).resolve_right (velocityForm_velocityField_pos hz.smooth ht 0).ne',
    zero_smul]

theorem isInvertible_velocityOperator : (D.velocityOperator hz.smooth t).IsInvertible :=
  isInvertible_withForms hD hx hy hz (eq_zero_of_velocityForm hz hD hx hy h1 ht) h1

/-- **The velocity separates the variations** of a trajectory of index one modulo gauge. -/
theorem separatesVariations_velocityForm :
    SeparatesVariations D.isLocalFrameOn D.field D.perturbation x y z t fun v =>
      velocityForm hz.smooth t (D.sectionEquiv v : Completion (SmoothSection D.pairs)) :=
  separatesVariations hD hx hy hz (eq_zero_of_velocityForm hz hD hx hy h1 ht)
    fun _ _ hg hv => velocityForm_eq_zero hz hg hv

variable {b : SingularInstanton.Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}

/-- **The borders** which the velocity orients. -/
theorem isGivenAt_velocityForm_iff :
    D.IsGivenAt z t (velocityForm hz.smooth t) (D.velocityOperator hz.smooth t) b ↔
      IsRigidBorder D.isLocalFrameOn D.field D.perturbation (fun t => blowUp D.frame (z t)) b ∧
        b.m = 0 := by
  obtain ⟨hγ, hc, -, hf, hb⟩ := hz.blowUp_path D.contMDiff_field D.field_ne_zero D.isTame hx.1 hy.1
  have hx' := hD.isNondegenerate hx.1
  have hy' := hD.isNondegenerate hy.1
  have hV := hz.velocity_mem D.contMDiff_field D.field_ne_zero D.isTame hx' hy'
  have hV0 := pathOperator_velocity D.contMDiff_field D.field_ne_zero D.isTame hγ hc hf
  have hVs := spread_velocity D.isLocalFrameOn hγ hc t
  rw [funext hb] at hVs
  constructor
  · intro h
    obtain ⟨w, ⟨hn, hw⟩, hw0, v, hv, hv0⟩ := h.exists_isPositiveOn
    rw [Matrix.det_fin_one] at hw hv0
    refine ⟨⟨h.isFraming, hn, fun i => ?_⟩, h.m_eq⟩
    have h2 := smul_eq_smul_of_isFraming (U := slowPaths D.Slice 0) (v := ⟨_, hV⟩)
      (w := ⟨_, (hw0 0).1⟩) (hz.isLinearMap_pathOperator D.contMDiff_field D.field_ne_zero D.isTame
        hx' hy') h.isFraming hn hV0 (hw0 0).2 i
    have h3 : 0 < b.Q (w 0) i := by
      have : Subsingleton (Fin b.n) := hn ▸ inferInstance
      exact Subsingleton.elim (Fin.cast hn.symm 0) i ▸ hw
    have h4 : b.Q (w 0) i • (0, timeDeriv 1 z t) =
        b.Q (velocity fun t => blowUp D.frame (z t)) i • extendedSection.symm ⇑(v 0) := by
      rw [← hVs, ← hv, LinearEquiv.symm_apply_apply, ← spread_smul, ← spread_smul]
      exact congrArg (fun v => spread D.frame (blowUp D.frame (z t)) (v.1 t)) h2
    have h5 := velocityForm_velocityField_pos (D := D) hz.smooth ht 0
    have h6 : 0 < velocityForm hz.smooth t
      (D.sectionEquiv (v 0) : Completion (SmoothSection D.pairs)) 0 := hv0
    rw [velocityForm_apply, fieldInner_comm] at h5 h6
    rw [velocityField, FrameFields.coe_mk, LinearEquiv.symm_apply_apply] at h5
    have h7 := congrArg (fun w => fieldInner D.frame w.2 (timeDeriv 1 z t)) h4
    simp only [Prod.smul_snd, fieldInner_smul_left] at h7
    exact (mul_pos_iff_of_pos_right h6).1 (h7 ▸ mul_pos h3 h5)
  · rintro ⟨⟨hfr, hn, hpos⟩, hm⟩
    refine ⟨rfl, fun J => rfl, isInvertible_velocityOperator hz hD hx hy h1 ht, hfr, hm,
      fun _ => velocity _, ⟨hn, ?_⟩, fun _ => ⟨hV, hV0⟩, fun _ => velocityField hz.smooth t,
        fun _ => ?_, ?_⟩
    · rw [Matrix.det_fin_one]
      exact hpos _
    · exact congrArg extendedSection hVs
    · rw [Matrix.det_fin_one]
      exact velocityForm_velocityField_pos hz.smooth ht 0

end Conditions

end SliceDatum

end FurtherProofs.MonopoleKnot
