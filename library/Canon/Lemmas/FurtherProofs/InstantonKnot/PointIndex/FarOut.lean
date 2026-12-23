/-
The linearised equation at two connections which are gauge equivalent far out.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Dimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FarOut
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.Conjugate

/-!
# The linearised equation far out

Over a manifold with ends, let a perturbation have the form of a slice term far out, and let a
section of norm one off a compact set carry one connection to another one there.  Then conjugation
by it carries the linearised equations to each other off a compact set.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.deformation_gaugeTransform`: the deformation
  operator at a gauge transform.
* `FurtherProofs.InstantonKnot.Perturbation.toForm_sliceDeriv`: the linearised equation at smooth
  forms.
* `FurtherProofs.InstantonKnot.IsEndSystem.isConjugateFar_sliceDeriv`: gauge transformations far
  out carry the linearised equations to each other.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A B a : M → FormSpace} {w : M → ℍ[ℝ]} {x : M}

namespace QuaternionBundle

/-- **The deformation operator at a gauge transform.** -/
theorem deformation_gaugeTransform (hw : F.IsSmoothAt w x) (h0 : w x ≠ 0)
    (ha : F.forms.IsDiffAt a x) :
    F.deformation (F.gaugeTransform w A) (conjForm w a) x = conjForm w (F.deformation A a) x := by
  refine PiLp.ext (Fin.cases (divergence_conjForm_add ha hw h0) fun i => ?_)
  refine (congrArg₂ (· + ·) (covExtDeriv_gaugeTransform ha hw h0 _ _)
    (covExtDeriv_gaugeTransform ha hw h0 _ _)).trans ?_
  rw [← add_mul, ← mul_add]
  rfl

/-- The deformation operator at a point depends on the connection at the point and on the one-form
near the point. -/
theorem deformation_congr {b : M → FormSpace} (h : A x = B x) (hab : a =ᶠ[𝓝 x] b) :
    F.deformation A a x = F.deformation B b x := by
  rw [deformation_eq, deformation_eq, h, hab.self_of_nhds]
  exact congrArg (· + _) (Finset.sum_congr rfl fun k _ =>
    congrArg _ (MetricBundle.deriv_congr_of_eventuallyEq hab k))

end QuaternionBundle

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {P : Perturbation F} {C : ℝ≥0}

/-- **The linearised equation** at smooth forms. -/
theorem Perturbation.toForm_sliceDeriv (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (hC : F.imaginaryForms.IsEmbedded C) {K : F.imaginaryForms.jets} {u : M → ImaginaryForm 4}
    (hK : F.imaginaryForms.IsJet K.1 u) : ∀ᵐ x ∂T.volume,
      toForm (P.sliceDeriv hA hb hC 0 K x) = F.deformation A (fun y => toForm (u y)) x +
        P.deriv A (fun y => toForm (u y)) x := by
  have h1 : P.sliceDeriv hA hb hC 0 K =
      F.deformationOperator hA hb K + P.valueDeriv hA hC (F.imaginaryForms.jetValue K) := by
    rw [valueDeriv_jetValue]
    simp [sliceDeriv]
  rw [h1]
  filter_upwards [Lp.coeFn_add (F.deformationOperator hA hb K)
    (P.valueDeriv hA hC (F.imaginaryForms.jetValue K)),
    QuaternionBundle.toForm_deformationOperator hA hb hK, P.toForm_valueDeriv hA hC hK]
    with x h2 h3 h4
  rw [h2, Pi.add_apply, map_add, h3, h4]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {τ : M → ℝ} {Φ : κ → F.End J} {R : ℝ}

open QuaternionBundle

/-- **Gauge transformations far out** carry the linearised equations to each other there. -/
theorem IsEndSystem.isConjugateFar_sliceDeriv (h : IsEndSystem τ fun k => (Φ k).toEnd)
    (hP : ∀ k, (Φ k).IsSliceTermAfter P.toFun R) (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hAb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hBb : ∃ K, ∀ x, ‖B x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)
    (hw : F.IsSmooth w) {L : Set M} (hL : IsCompact L) (hwL : ∀ x ∉ L, ‖w x‖ = 1)
    (hwA : ∀ x ∉ L, F.gaugeTransform w A x = B x) :
    F.IsConjugateFar w (P.sliceDeriv hB hBb hC 0) (P.sliceDeriv hA hAb hC 0) := by
  intro S hS
  have hτ := h.isExhaustion.contMDiff.continuous
  obtain ⟨R', hR'⟩ := (hS.union hL).bddAbove_image (f := τ) hτ.continuousOn
  refine ⟨{x | τ x ≤ max (max R 0) R'}, h.isCompact_le _, fun u u' K K' hu hK hK' huu' => ?_⟩
  filter_upwards [P.toForm_sliceDeriv hA hAb hC hK', P.toForm_sliceDeriv hB hBb hC hK,
    P.ae_majorant_toForm_ne_top hK, P.ae_majorant_toForm_ne_top hK'] with x h1 h2 h3 h4 hx
  obtain ⟨hx1, hx2⟩ := max_lt_iff.1 (not_le.1 hx)
  obtain ⟨hxR, hx0⟩ := max_lt_iff.1 hx1
  obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := h.exists_map_eq hx0
  have hfar (z : M) (hz : R' < τ z) : z ∉ S ∧ z ∉ L :=
    ⟨fun hS => hz.not_ge (hR' (mem_image_of_mem τ (.inl hS))),
      fun hL => hz.not_ge (hR' (mem_image_of_mem τ (.inr hL)))⟩
  have hw0 (z : M) (hz : R' < τ z) : w z ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [hwL z (hfar z hz).2]; exact one_ne_zero)
  have hu1 (z : M) (hz : R' < τ z) :
      toForm (u z) = conjForm w (fun y => toForm (u' y)) z := by
    refine PiLp.ext fun i => ?_
    have h5 := congrArg toForm (huu' z (hfar z hz).1)
    rw [toForm_conjugate] at h5
    show _ = (w z)⁻¹ * toForm (u' z) i * w z
    rw [h5, PropertyP.twistForm_apply]
    simp [mul_assoc, hw0 z hz]
  have hnear : ∀ᶠ z in 𝓝 ((Φ k).toEnd.map (t, y)), R' < τ z :=
    (isOpen_Ioi.preimage hτ).mem_nhds hx2
  have e1 : F.deformation B (fun y => toForm (u y)) ((Φ k).toEnd.map (t, y)) =
      conjForm w (F.deformation A fun y => toForm (u' y)) ((Φ k).toEnd.map (t, y)) :=
    (deformation_congr (hwA _ (hfar _ hx2).2).symm (hnear.mono hu1)).trans
      (deformation_gaugeTransform (hw.isSmoothAt _) (hw0 _ hx2)
        ((isParallel_toForm.isSmooth hK'.isSmooth).isDiffAt _))
  have e2 : P.deriv B (fun y => toForm (u y)) ((Φ k).toEnd.map (t, y)) =
      conjForm w (P.deriv A fun y => toForm (u' y)) ((Φ k).toEnd.map (t, y)) := by
    rw [h.apply_map k _ hp] at hx2 hx0 hxR
    have hz (z : (Φ k).toEnd.Slice) : R' < τ ((Φ k).toEnd.map (t, z)) := by
      rwa [h.apply_map k _ (((Φ k).toEnd.mem_source_map (t, z)).2 hx0)]
    have hP' : (Φ k).IsSliceTermAfter P.toFun (max R 0) := fun A hA s z hs =>
      hP k A hA s z ((le_max_left _ _).trans_lt hs)
    have hm := max_lt hxR hx0
    have h5 : (Φ k).slice B t = (Φ k).bundle.gaugeTransform
        (fun z => w ((Φ k).toEnd.map (t, z))) ((Φ k).slice A t) := by
      rw [← (Φ k).slice_gaugeTransform hw A hx0]
      exact funext fun z => PiLp.ext fun i =>
        congrArg (fun v : FormSpace => v i.succ) (hwA _ (hfar _ (hz z)).2).symm
    have h6 : (Φ k).slice (fun y => toForm (u y)) t = conjForm (fun z => w ((Φ k).toEnd.map (t, z)))
        ((Φ k).slice (fun y => toForm (u' y)) t) :=
      funext fun z => PiLp.ext fun i => congrArg (fun v : FormSpace => v i.succ) (hu1 _ (hz z))
    have h7 : (fun z => w ((Φ k).toEnd.map (t, z))) ∈ (Φ k).bundle.gaugeGroup :=
      ⟨MetricBundle.isSmooth_iff.2 fun z => (MetricBundle.isSmoothAt_iff
        (F := (Φ k).bundle.toMetricBundle) ((Φ k).toEnd.frame.cylinder.mem_source_index (t, z))).2
          (ContMDiffAt.comp (f := fun z => (t, z)) z
            (((Φ k).isIdentification.isSmoothAt_comp_iff (((Φ k).toEnd.mem_source_map (t, z)).2
              hx0)).2 (hw.isSmoothAt _)) (contMDiffAt_const.prodMk contMDiffAt_id)),
        fun z => hwL _ (hfar _ (hz z)).2⟩
    refine (hP'.deriv_eq (le_max_right _ _) hB (isConnection_toForm hK.isSmooth) hm h3).trans ?_
    rw [h5, h6, (Φ k).term.deriv_gaugeTransform ((Φ k).isConnection_slice hA hx0)
      ((Φ k).isConnection_slice (isConnection_toForm hK'.isSmooth) hx0) h7]
    have h8 := hP'.deriv_eq (le_max_right _ _) hA (isConnection_toForm hK'.isSmooth) hm h4
    refine PiLp.ext (Fin.cases ?_ fun i => ?_)
    · show (0 : ℍ[ℝ]) = (w _)⁻¹ * P.deriv A (fun y => toForm (u' y)) _ 0 * w _
      rw [h8]
      show (0 : ℍ[ℝ]) = (w _)⁻¹ * 0 * w _
      rw [mul_zero, zero_mul]
    · show _ = (w _)⁻¹ * P.deriv A (fun y => toForm (u' y)) _ i.succ * w _
      rw [h8]
      rfl
  refine toForm.injective ?_
  rw [toForm_conjugate, h1, h2, e1, e2]
  refine PiLp.ext fun i => ?_
  simp [conjForm, PropertyP.twistForm_apply, mul_assoc, hw0 _ hx2]

end FurtherProofs.InstantonKnot
