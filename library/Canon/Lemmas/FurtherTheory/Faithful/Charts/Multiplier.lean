/-
Multiplication operators on the square integrable functions over the cut-off.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.RestrictFamily
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Sobolev

/-!
# Multiplication operators

Continuous functions on the support of the cut-off with values in endomorphisms multiply square
integrable functions over the cut-off, and the operator depends on the function in a linear and
continuous way.

## Main definitions

* `FurtherTheory.Faithful.IsCutoff.mulL`: the multiplication operators.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff ENNReal NNReal MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {χ : ℂ → ℝ}

/-- A continuous function on the support of the cut-off, continued by zero. -/
def continueZero (A : C(tsupport χ, V →L[ℂ] V)) (z : ℂ) : V →L[ℂ] V :=
  open Classical in if h : z ∈ tsupport χ then A ⟨z, h⟩ else 0

/-- The continuation at a point of the support. -/
theorem continueZero_of_mem (A : C(tsupport χ, V →L[ℂ] V)) {z : ℂ} (h : z ∈ tsupport χ) :
    continueZero A z = A ⟨z, h⟩ :=
  dif_pos h

/-- The product of a continuous function on the support with a square integrable one. -/
theorem IsCutoff.memLp_continueZero [CompactSpace (tsupport χ)] (hχ : IsCutoff ι χ)
    (A : C(tsupport χ, V →L[ℂ] V)) (f : Lp V 2 (cutoffMeasure χ)) :
    MemLp (fun z => continueZero A z (f z)) 2 (cutoffMeasure χ) := by
  have hK : MeasurableSet (tsupport χ) := (isClosed_tsupport χ).measurableSet
  have hA : ContinuousOn (continueZero A) (tsupport χ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact A.continuous.congr fun z => (continueZero_of_mem A z.2).symm
  have hac : cutoffMeasure χ ≪ volume.restrict (tsupport χ) := fun s hs =>
    measure_eq_zero_iff_ae_notMem.2 (hχ.ae_cutoffMeasure
      ((ae_restrict_iff' hK).1 (measure_eq_zero_iff_ae_notMem.1 hs)))
  refine MemLp.of_le_mul (c := ‖A‖) (Lp.memLp f) ?_ (hχ.ae_cutoffMeasure
    (Eventually.of_forall fun z hz => ?_))
  · exact (ContinuousLinearMap.id ℂ (V →L[ℂ] V)).aestronglyMeasurable_comp₂
      ((hA.aestronglyMeasurable hK).mono_ac hac) (Lp.aestronglyMeasurable f)
  · rw [continueZero_of_mem A hz]
    exact (A ⟨z, hz⟩).le_of_opNorm_le (A.norm_coe_le_norm _) _

/-- The values of a product with a continuous function on the support. -/
theorem IsCutoff.coeFn_continueZero [CompactSpace (tsupport χ)] (hχ : IsCutoff ι χ)
    (A : C(tsupport χ, V →L[ℂ] V)) (f : Lp V 2 (cutoffMeasure χ)) :
    ∀ᵐ z ∂cutoffMeasure χ, (hχ.memLp_continueZero A f).toLp _ z = continueZero A z (f z) :=
  (hχ.memLp_continueZero A f).coeFn_toLp

/-- **The multiplication operators** on the square integrable functions over the cut-off. -/
def IsCutoff.mulL [CompactSpace (tsupport χ)] (hχ : IsCutoff ι χ) :
    C(tsupport χ, V →L[ℂ] V) →L[ℂ] Lp V 2 (cutoffMeasure χ) →L[ℂ] Lp V 2 (cutoffMeasure χ) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ
    (fun (A : C(tsupport χ, V →L[ℂ] V)) (f : Lp V 2 (cutoffMeasure χ)) =>
      (hχ.memLp_continueZero A f).toLp)
    (fun A B f => by
      rw [← MemLp.toLp_add]
      refine MemLp.toLp_congr _ _ (hχ.ae_cutoffMeasure (Eventually.of_forall fun z hz => ?_))
      simp [continueZero_of_mem _ hz])
    (fun c A f => by
      rw [← MemLp.toLp_const_smul]
      refine MemLp.toLp_congr _ _ (hχ.ae_cutoffMeasure (Eventually.of_forall fun z hz => ?_))
      simp [continueZero_of_mem _ hz])
    (fun A f g => by
      rw [← MemLp.toLp_add]
      refine MemLp.toLp_congr _ _ ?_
      filter_upwards [Lp.coeFn_add f g] with z hz
      exact (congrArg (continueZero A z) hz).trans (map_add _ _ _))
    fun c A f => by
      rw [← MemLp.toLp_const_smul]
      refine MemLp.toLp_congr _ _ ?_
      filter_upwards [Lp.coeFn_smul c f] with z hz
      exact (congrArg (continueZero A z) hz).trans (map_smul _ _ _)) 1
    fun A f => by
      rw [one_mul]
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [hχ.coeFn_continueZero A f, hχ.ae_cutoffMeasure (p := (· ∈ tsupport χ))
        (Eventually.of_forall fun z hz => hz)] with z hz hzK
      rw [LinearMap.mk₂_apply, hz, continueZero_of_mem A hzK]
      exact (A ⟨z, hzK⟩).le_of_opNorm_le (A.norm_coe_le_norm _) _

/-- The product with a function continuous on the half-plane. -/
theorem IsCutoff.mulL_toLp [CompactSpace (tsupport χ)] (hχ : IsCutoff ι χ) {F : ℂ → V →L[ℂ] V}
    (hF : ContinuousOn F upperHalfPlaneSet) {A : C(tsupport χ, V →L[ℂ] V)} (hA : ∀ z, A z = F z)
    {φ : ℂ → V} (hφ : ContinuousOn φ upperHalfPlaneSet) :
    hχ.mulL A ((hχ.memLp hφ).toLp φ) = (hχ.memLp (hF.clm_apply hφ)).toLp fun z => F z (φ z) := by
  refine MemLp.toLp_congr (hχ.memLp_continueZero A _) _ ?_
  filter_upwards [(hχ.memLp hφ).coeFn_toLp, hχ.ae_cutoffMeasure (p := (· ∈ tsupport χ))
    (Eventually.of_forall fun z hz => hz)] with z hz hzK
  rw [hz, continueZero_of_mem A hzK, hA]

/-- The product of two multiplication operators. -/
theorem IsCutoff.mulL_mul [CompactSpace (tsupport χ)] (hχ : IsCutoff ι χ)
    (A B : C(tsupport χ, V →L[ℂ] V)) (f : Lp V 2 (cutoffMeasure χ)) :
    hχ.mulL (A * B) f = hχ.mulL A (hχ.mulL B f) := by
  refine MemLp.toLp_congr (hχ.memLp_continueZero (A * B) f)
    (hχ.memLp_continueZero A (hχ.mulL B f)) ?_
  filter_upwards [hχ.coeFn_continueZero B f, hχ.ae_cutoffMeasure (p := (· ∈ tsupport χ))
    (Eventually.of_forall fun z hz => hz)] with z hz hzK
  rw [continueZero_of_mem _ hzK, continueZero_of_mem _ hzK]
  refine congrArg (A ⟨z, hzK⟩) (Eq.trans ?_ hz.symm)
  rw [continueZero_of_mem _ hzK]
  rfl

/-- A function continuous on the half-plane is one on the support of the cut-off. -/
theorem IsCutoff.exists_continuousMap (hχ : IsCutoff ι χ) {E : Type*} [TopologicalSpace E]
    {F : ℂ → E} (hF : ContinuousOn F upperHalfPlaneSet) : ∃ A : C(tsupport χ, E), ∀ z, A z = F z :=
  ⟨⟨_, (hF.mono hχ.tsupport_subset).domRestrict⟩, fun _ => rfl⟩

end FurtherTheory.Faithful
