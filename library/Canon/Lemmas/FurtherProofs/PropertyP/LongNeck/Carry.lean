/-
Solutions on manifolds with long necks, carried to a half.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Translates
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Approximate
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfLimit

/-!
# Solutions on long necks on the halves

A connection on a manifold with a long neck, cut off near the other end of the neck, is a connection
on the manifold with an infinite end of which a half is a part.  Solutions on manifolds with longer
and longer necks are solutions on growing parts of a half.

## Main definitions

* `FurtherProofs.PropertyP.carry j s T f`: the function carried to a half.

## Main results

* `FurtherProofs.PropertyP.IsNeckHalf.map_restrict`: the volumes agree.
* `FurtherProofs.PropertyP.IsNeckHalf.isGrowingSolution_carry`: longer and longer necks.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : L) → TangentSpace I x}
  {j : OpenPartialHomeomorph L M} {s : L → ℝ} {σ : M → ℝ} {T : ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V} {x : L}

/-- A later start of the time. -/
theorem IsNeckTimeFunction.sub_const (h : IsNeckTimeFunction G e σ) (c : ℝ) :
    IsNeckTimeFunction G e fun x => σ x - c := by
  simpa using (h.const_sub c).neg

/-- The same half, where the neck begins later. -/
theorem IsNeckHalf.sub_const (h : IsNeckHalf G e' e j s σ T) (T' : ℝ) :
    IsNeckHalf G e' e j (fun x => s x - 2 * (T - T')) (fun y => σ y - (T - T')) T' where
  identification := h.identification
  source_eq := by
    rw [h.source_eq]
    ext x
    simp only [mem_ofPred_eq]
    constructor <;> intro hx <;> linarith
  target_eq := by
    rw [h.target_eq]
    ext x
    simp only [mem_ofPred_eq]
    constructor <;> intro hx <;> linarith
  apply_eq x hx := by
    rw [h.apply_eq x (by linarith)]
    ring
  map_smul g x hx := h.map_smul g x (by linarith)

/-- The function `f` carried to a half and cut off near the other end of the neck. -/
def carry (j : OpenPartialHomeomorph L M) (s : L → ℝ) (T : ℝ) (f : M → V) : L → V :=
  toHalf j (fun x => s x - 2 * (T - 2)) 2 f

theorem carry_eq (hx : s x ≤ 2 * T - 1) : carry j s T f x = f (j x) := toHalf_eq (by linarith)

/-- **Connections are carried to connections.** -/
theorem IsNeckHalf.isConnection_carry (h : IsNeckHalf G e' e j s σ T)
    (hs : IsNeckTimeFunction G e' s) {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) :
    IsConnection I q fun i => carry j s T (A i) :=
  (h.sub_const 2).isConnection_toHalf (hs.sub_const _) le_rfl hA

end Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MeasurableSpace L]
  [BorelSpace L]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : L) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
  {j : OpenPartialHomeomorph L M} {s : L → ℝ} {σ : M → ℝ} {T : ℝ} {A : Fin 4 → M → ℍ[ℝ]}

namespace IsNeckHalf

section Pointwise

variable (h : IsNeckHalf G e' e j s σ T)
include h

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace L]
  [BorelSpace L] in
/-- The curvatures agree before the cut. -/
theorem curvature_carry (hs : Continuous s) (hA : IsConnection I q A) {x : L} (hx : s x < 2 * T - 1)
    (m n : Fin 4) :
    curvature he' (fun i => carry j s T (A i)) m n x = curvature he A m n (j x) := by
  have := FiniteDimensional.complete ℝ E
  refine curvature_eq_of_identification h.identification (isOpen_lt hs continuous_const)
    (fun z (hz : s z < 2 * T - 1) => ?_) (fun i => (hA i).1)
    (fun z hz i => (carry_eq (le_of_lt hz)).symm) hx m n
  rw [h.source_eq]
  exact hz.trans (by linarith)

/-- **The equation** before the cut. -/
theorem selfDualCurvature_add_carry (hs : IsNeckTimeFunction G e' s) {P : Perturbation (I := I) e q}
    {P' : Perturbation (I := I) e' q} (hP : P'.IsCarriedBy P (fun x => max 0 (s x)) j)
    (hA : IsConnection I q A) (hT : 1 < T) {x : L} (hx : s x < 2 * T - 1) (i : Fin 3) :
    selfDualCurvature he' (fun i => carry j s T (A i)) i x +
        P'.toFun (fun i => carry j s T (A i)) i x =
      selfDualCurvature he A i (j x) + P.toFun A i (j x) := by
  have h1 := fun m n => h.curvature_carry (he := he) (he' := he') hs.contMDiff.continuous hA hx m n
  rw [hP.toFun_eq i hA (h.isConnection_carry hs hA) (by
    rw [h.source_eq]
    exact hx.trans (by linarith)) fun z hz i => (carry_eq ?_).symm]
  · simp only [selfDualCurvature, selfDual, h1]
  · exact (le_max_right 0 (s z)).trans (hz.trans_le (max_le (by linarith) hx.le))

variable [BoundarylessManifold I L] [SigmaCompactSpace L]

/-- **The volumes agree.** -/
theorem map_restrict (hσ : Measurable σ) {K : Set ℝ} (hK : MeasurableSet K)
    (hKT : K ⊆ Iio (2 * T)) : AEMeasurable j ((frameVolume e').restrict (s ⁻¹' K)) ∧
      ((frameVolume e').restrict (s ⁻¹' K)).map j = (frameVolume e).restrict {y | σ y + T ∈ K} := by
  have h1 : MeasurableSet {y | σ y + T ∈ K} := (hσ.add_const T) hK
  have h2 : s ⁻¹' K = j ⁻¹' {y | σ y + T ∈ K} ∩ j.source := by
    rw [h.source_eq]
    ext x
    constructor
    · intro hx
      refine ⟨?_, hKT hx⟩
      show σ (j x) + T ∈ K
      rwa [h.apply_eq x (hKT hx), sub_add_cancel]
    · rintro ⟨hx', hx⟩
      have h3 : σ (j x) + T ∈ K := hx'
      rwa [h.apply_eq x hx, sub_add_cancel] at h3
  have h3 : {y | σ y + T ∈ K} ∩ j.target = {y | σ y + T ∈ K} := inter_eq_left.2 fun y hy => by
    rw [h.target_eq]
    have h4 : σ y + T < 2 * T := hKT hy
    show σ y < T
    linarith
  have h4 := h.identification.contMDiffOn.continuousOn.aemeasurable j.open_source.measurableSet
    (μ := frameVolume e')
  refine ⟨h4.mono_measure (Measure.restrict_mono (h2.subset.trans inter_subset_right) le_rfl), ?_⟩
  rw [← h3, ← Measure.restrict_restrict h1, ← h.identification.map_restrict,
    Measure.restrict_map_of_aemeasurable h4 h1,
    Measure.restrict_restrict' j.open_source.measurableSet, h2]

/-- **The energy** before the cut. -/
theorem setLIntegral_energyDensity_carry (hs : Continuous s) (hσ : Measurable σ)
    (hA : IsConnection I q A) {K : Set ℝ} (hK : MeasurableSet K) (hKT : K ⊆ Iio (2 * T - 1)) :
    ∫⁻ x in s ⁻¹' K, ENNReal.ofReal (energyDensity he' (fun i => carry j s T (A i)) x)
        ∂frameVolume e' =
      ∫⁻ y in {y | σ y + T ∈ K}, ENNReal.ofReal (energyDensity he A y) ∂frameVolume e := by
  obtain ⟨h1, h2⟩ := h.map_restrict (e := e) (e' := e') hσ hK (hKT.trans (Iio_subset_Iio
    (by linarith)))
  rw [← h2, lintegral_map'
    (hA.continuous_energyDensity (he := he)).measurable.ennreal_ofReal.aemeasurable h1]
  refine setLIntegral_congr_fun (hs.measurable hK) fun x hx => ?_
  simp only [energyDensity, h.curvature_carry (he := he) (he' := he') hs hA (hKT hx)]

/-- **The charge** before the cut. -/
theorem setIntegral_chargeDensity_carry (hs : Continuous s) (hσ : Measurable σ)
    (hA : IsConnection I q A) {K : Set ℝ} (hK : MeasurableSet K) (hKT : K ⊆ Iio (2 * T - 1)) :
    ∫ x in s ⁻¹' K, chargeDensity he' (fun i => carry j s T (A i)) x ∂frameVolume e' =
      ∫ y in {y | σ y + T ∈ K}, chargeDensity he A y ∂frameVolume e := by
  obtain ⟨h1, h2⟩ := h.map_restrict (e := e) (e' := e') hσ hK (hKT.trans (Iio_subset_Iio
    (by linarith)))
  rw [← h2, integral_map h1 (hA.continuous_chargeDensity (he := he)).aestronglyMeasurable]
  refine setIntegral_congr_fun (hs.measurable hK) fun x hx => ?_
  simp only [chargeDensity, h.curvature_carry (he := he) (he' := he') hs hA (hKT hx)]

end Pointwise

/-- **Solutions on longer and longer necks** are solutions on growing parts of a half. -/
theorem isGrowingSolution_carry [BoundarylessManifold I L] [SigmaCompactSpace L]
    (hs : IsNeckTimeFunction G e' s) {κ : Type*} {l : Filter κ} {X : κ → Type*}
    [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace H (X n)] [∀ n, IsManifold I ∞ (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)] [∀ n, MulAction G (X n)]
    {e : ∀ n, Fin 4 → (x : X n) → TangentSpace I x} {he : ∀ n, IsLocalFrameOn I E ∞ (e n) univ}
    {j : ∀ n, OpenPartialHomeomorph L (X n)} {σ : ∀ n, X n → ℝ} {T : κ → ℝ}
    (h : ∀ n, IsNeckHalf G e' (e n) (j n) s (σ n) (T n)) (hσ : ∀ n, Measurable (σ n))
    (hT : Tendsto T l atTop) {P : ∀ n, Perturbation (I := I) (e n) q}
    {P' : Perturbation (I := I) e' q} (hP : ∀ n, P'.IsCarriedBy (P n) (fun x => max 0 (s x)) (j n))
    {A : ∀ n, Fin 4 → X n → ℍ[ℝ]} (hA : ∀ n, IsConnection I q (A n))
    (hA0 : ∀ n i y, selfDualCurvature (he n) (A n) i y + (P n).toFun (A n) i y = 0) {C : ℝ≥0}
    (hC : ∀ n, ∫⁻ y, ENNReal.ofReal (energyDensity (he n) (A n) y) ∂frameVolume (e n) ≤ C) :
    IsGrowingSolution he' P' s l (fun n => 2 * T n - 1) fun n i => carry (j n) s (T n) (A n i) where
  isConnection n := (h n).isConnection_carry hs (hA n)
  tendsto := tendsto_atTop_add_const_right _ _ (hT.const_mul_atTop two_pos)
  selfDualCurvature_add := by
    filter_upwards [hT.eventually_gt_atTop 1] with n hn x hx i
    rw [(h n).selfDualCurvature_add_carry (he := he n) hs (hP n) (hA n) hn hx, hA0]
  exists_energy_le := ⟨C, .of_forall fun n => ((h n).setLIntegral_energyDensity_carry (he := he n)
    hs.contMDiff.continuous (hσ n) (hA n) measurableSet_Iio subset_rfl).trans_le
      ((setLIntegral_le_lintegral _ _).trans (hC n))⟩

end IsNeckHalf

end FurtherProofs.PropertyP
