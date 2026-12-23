/-
Models of bifolds with given fibres over a piece.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LocalIsometry
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PieceFibres
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RegaugeIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ModelSections
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Limits

/-!
# Models with given fibres over a piece

A bifold with cylindrical ends is an orbifold with cylindrical ends after a change of the fibres.
This change is not unique: over a piece away from the ends the fibres may be those of any isomorphic
bundle.

## Main definition

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.regauge`: the same model with other frames and
  fibres.

## Main result

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_isCovered`: given fibres over a piece.
-/

open scoped Manifold Quaternion MeasureTheory
open Set GaugeAnalysis InstantonWeb
open FarTopology.Excision.ParallelFrame (vecPart)
open FurtherProofs.InstantonKnot.Official (re_add_imQuaternion_vecPart)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldEnds.Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type*}
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}

section

variable (m : D.Model ho hA S δ) {B : Bifold A → Matrix (Fin 4) (Fin 4) ℝ}
  (hB : ∀ x, B x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
  (hBm : ∀ i l, Measurable[borel (Bifold A)] fun x => B x i l) {Q : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (hQ : ∀ k p, @Measurable (Over A) ℍ[ℝ] (borel _) (borel ℍ[ℝ]) fun y =>
    m.bundle.cover.turn k y ((Q (proj y)).symm p))
  (hQm : ∀ x p q, Q x (p * q) = Q x p * Q x q) {O : Set (Bifold A)} (hO : IsOpen O)
  (hBQ : ∀ x ∈ O, B x = 1 ∧ Q x = .refl ℝ ℍ[ℝ]) (hends : ∀ e, (m.ends.endAt e).map.target ⊆ O)

/-- **The same model with other frames and fibres**, which are the same on the ends. -/
def regauge : D.Model ho hA S δ :=
  have h1 (e : κ) (p : ℝ × (N e).Slice) (hp : 0 < ε e * p.1) :
      B ((m.ends.endAt e).map p) * m.matrix ((m.ends.endAt e).map p) =
        m.matrix ((m.ends.endAt e).map p) ∧
      (Q ((m.ends.endAt e).map p)).symm.trans (m.turn ((m.ends.endAt e).map p)) =
        m.turn ((m.ends.endAt e).map p) := by
    have h1 := hBQ _ (hends e ((m.ends.endAt e).map.map_source
      (((m.ends.endAt e).mem_source_map p).2 hp)))
    rw [h1.1, h1.2, one_mul]
    exact ⟨rfl, rfl⟩
  { form := m.form
    isConnection := m.isConnection
    isConstantAfter := m.isConstantAfter
    frame := m.frame.regauge B hB hBm
    bundle := m.bundle.regauge hB hBm Q hQ hQm
    isIsometry := by
      have h2 : (m.frame.regauge B hB hBm).IsIsometry m.frame (.refl _) := fun x _ =>
        ⟨_, isLift_refl x, contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn,
          fun y _ => ⟨B (proj y), hB _, fun i => by
            show mfderiv 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) id y _ = _
            rw [mfderiv_id]
            rfl⟩⟩
      have h3 := h2.trans m.isIsometry
      rwa [OpenPartialHomeomorph.refl_trans] at h3
    turn := fun x => (Q x).symm.trans (m.turn x)
    matrix := fun x => B x * m.matrix x
    isBundleMap := by
      have h2 := (m.bundle.isBundleMap_regauge hB hBm hQ hQm).trans m.isBundleMap
      simp only [OpenPartialHomeomorph.refl_trans, Pi.zero_apply, map_zero, add_zero] at h2
      exact h2
    ends :=
      { endAt e :=
          { map := (m.ends.endAt e).map
            mem_source_map := (m.ends.endAt e).mem_source_map
            isIdentification := .of_forall_exists fun p hp => ⟨_,
              (m.ends.endAt e).isIdentification.trans
                (MetricBundle.isIdentification_regauge hO hBQ),
                  ⟨hp, hends e ((m.ends.endAt e).map.map_source hp)⟩, .rfl⟩ }
        sign_mul_self := m.ends.sign_mul_self
        time := m.ends.time
        isEndSystem := ⟨m.ends.isEndSystem.contMDiff, m.ends.isEndSystem.isCompact_le,
          m.ends.isEndSystem.apply_map, m.ends.isEndSystem.iUnion_target,
          m.ends.isEndSystem.disjoint⟩ }
    map_eq := m.map_eq
    turn_toSection := fun e p γ hγ hp => by
      rw [(h1 e p hp).2]
      exact m.turn_toSection e p hγ hp
    formMap_toForm := fun e p b hb hp => by
      rw [(h1 e p hp).1, (h1 e p hp).2]
      exact m.formMap_toForm e p hb hp
    formMap_toValue := fun e p v hv hv' hd hp => by
      rw [(h1 e p hp).1, (h1 e p hp).2]
      exact m.formMap_toValue e p hv hv' hd hp }

end

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' 4} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' (Bifold A)} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Models over a piece.**  A model may be changed so that over a piece of the bifold its fibres
are those of another bundle.  Nothing changes over `O`, where they are so already. -/
theorem exists_isCovered (m : D.Model ho hA S δ) (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F'.toMetricBundle.IsCovered (quaternionBundle g ho hA m.isConnection).toMetricBundle j U)
    {O : Set (Bifold A)} (hO : IsOpen O) (hends : ∀ e, (m.ends.endAt e).map.target ⊆ O)
    (h : F'.toMetricBundle.IsCovered m.bundle.toMetricBundle (j.trans (.ofSet O hO))
      fun _ => .refl ℝ ℍ[ℝ])
    (hs : ∀ γ, P.IsZeroForm γ → ∀ x ∈ j.source, j x ∈ O →
      m.readSection γ (j x) = (U x).symm (toSection γ (j x))) :
    ∃ m₁ : D.Model ho hA S δ,
      F'.toMetricBundle.IsCovered m₁.bundle.toMetricBundle j (fun _ => .refl ℝ ℍ[ℝ]) ∧
      m.bundle.toMetricBundle.AgreesAlong m₁.bundle.toMetricBundle (.ofSet O hO) ∧
      ∀ γ, P.IsZeroForm γ → (∀ x ∈ O, m₁.readSection γ x = m.readSection γ x) ∧
        ∀ x ∈ j.source, m₁.readSection γ (j x) = (U x).symm (toSection γ (j x)) := by
  let V (x : X') : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (U x).trans (m.turn (j x)).symm
  have hV : F'.toMetricBundle.IsCovered m.bundle.toMetricBundle j V := by
    have h1 := hU.trans m.isBundleMap.isCovered.symm
    rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at h1
    exact h1
  have hVm (x : X') (p q : ℍ[ℝ]) : V x (p * q) = V x p * V x q :=
    (m.turn (j x)).injective (by simp [V, hmul, m.isBundleMap.map_mul])
  obtain ⟨Q, hQ, hQm, h1, h2, h3⟩ := QuaternionBundle.exists_isCovered_regauge hVm hV hO h
    fun z hz hzj hzO => by
      obtain ⟨x, hx⟩ : ∃ x, x = proj z := ⟨_, rfl⟩
      rw [← hx] at hzj hzO ⊢
      obtain ⟨e, Y, he⟩ := hU _ hzj
      have h1 : lift (j x) ∈ (regular : Set (Over A)) := by
        rw [← he.apply_lift, he.mem_regular_iff he.lift_mem_source, hx]
        exact lift_mem_regular_iff.2 hz
      refine LinearIsometryEquiv.ext fun p => ?_
      obtain ⟨γ, hγ, hγp⟩ := exists_isZeroForm_apply_eq g ho hA m.isConnection
        (Over.coord_mem (lift (j x) : Over A)) (mem_regular_iff.1 h1) (U x p)
      have h2 : toSection γ (j x) = imQuaternion (vecPart (U x p)) :=
        (congrArg spinValue hγp).trans (spinValue_skewOf _)
      have h3 : V x ((U x).symm (toSection γ (j x))) = (U x).symm (toSection γ (j x)) :=
        (congrArg (m.turn (j x)).symm ((U x).apply_symm_apply _)).trans (hs γ hγ x hzj hzO)
      have h4 {L : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hL : ∀ p q, L (p * q) = L p * L q) : L 1 = 1 :=
        (mul_eq_left₀ (show L 1 ≠ 0 by simp)).1 (by rw [← hL, mul_one])
      have h5 : (U x p).re • 1 + (U x).symm (toSection γ (j x)) = p := (U x).injective (by
        rw [map_add, map_smul, h4 (hmul x), (U x).apply_symm_apply, h2,
          ← Quaternion.coe_mul_eq_smul, mul_one, re_add_imQuaternion_vecPart])
      rw [← h5, map_add, map_smul, h3, h4 (hVm x)]
      rfl
  have h3 (x : Bifold A) (hx : x ∈ O) : (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 ∧ Q x = .refl ℝ ℍ[ℝ] :=
    ⟨rfl, h3 x hx⟩
  let m₁ := m.regauge (fun _ => one_mem _) (fun _ _ => measurable_const) hQ hQm hO h3 hends
  refine ⟨m₁, h1, ?_, fun γ hγ => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · have h4 : m.bundle.toMetricBundle.IsIdentification m₁.bundle.toMetricBundle (.ofSet O hO) :=
      MetricBundle.isIdentification_regauge hO h3
    exact ⟨h4.toIsIdentification.isPositive, h4.isCovered⟩
  · show Q x (m.readSection γ x) = _
    rw [(h3 x hx).2]
    rfl
  · have h4 := (isSmooth_toSection g ho hA m.isConnection hγ).isSmoothAt
    refine MetricBundle.eq_of_regular (f := fun y => Q (j y) (m.readSection γ (j y)))
      (h1.isFibreMap.isSmoothAt hx (m₁.isBundleMap.isSmoothAt_comp
        (mem_univ _) (h4 _))) (hU.isFibreMap.isSmoothAt hx (h4 _)) ?_
    filter_upwards [j.open_source.mem_nhds hx] with y hy hr
    have h5 := h2 (lift y) hr
    rw [proj_lift] at h5
    rw [h5 hy]
    exact congrArg (U y).symm ((m.turn (j y)).apply_symm_apply _)

end FurtherProofs.Orbifold.Official.BifoldEnds.Model
