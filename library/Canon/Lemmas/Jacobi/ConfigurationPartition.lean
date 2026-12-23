/-
Configuration space integrals do not depend on the partition of unity.
-/
import Canon.Jacobi.ConfigurationIntegral
import Canon.Lemmas.Manifold.Integral.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Integrals over configurations and partitions of unity

A form of top degree on configurations of a compact oriented three-manifold, given by its values
on frames of the factors, has exactly one integral over the configurations when it is absolutely
integrable near every point of every product of charts and changes between products of charts by
the products of the Jacobian determinants.

## Main definitions

* `Jacobi.ConfigurationPartition.IsTopForm`: the change between products of charts.
* `Jacobi.ConfigurationPartition.IsLocallyIntegrable`: the local absolute integrability.

## Main results

* `Jacobi.ConfigurationPartition.existsUnique_isIntegralOverConfigurations`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module MeasureTheory Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Jacobi.ConfigurationPartition

open Diagram

/-- Three-space. -/
private abbrev 𝔼 : Type := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The values on coordinate frames change by the products of the Jacobian determinants. -/
def IsTopForm (F : (Fin m → M) → (Fin m × Fin 3 → 𝔼) → ℝ) : Prop :=
  ∀ c d x : Fin m → M, (∀ v, x v ∈ (extChartAt (𝓡 3) (c v)).source) →
    (∀ v, x v ∈ (extChartAt (𝓡 3) (d v)).source) →
      F x (configurationChartFrame c x) =
        (∏ v, (tangentCoordChange (𝓡 3) (c v) (d v) (x v)).det) * F x (configurationChartFrame d x)

/-- The values on coordinate frames are integrable near every point of every product of charts,
over the configurations of distinct points. -/
def IsLocallyIntegrable (F : (Fin m → M) → (Fin m × Fin 3 → 𝔼) → ℝ) : Prop :=
  ∀ (c : Fin m → M) (y₀ : Fin m → 𝔼), (∀ v, y₀ v ∈ (extChartAt (𝓡 3) (c v)).target) →
    ∃ U ∈ 𝓝 y₀, IntegrableOn (fun y => F (fun v => (extChartAt (𝓡 3) (c v)).symm (y v))
      (configurationChartFrame c fun v => (extChartAt (𝓡 3) (c v)).symm (y v)))
      (U ∩ configurationChartDomain c)

/-! ### The signs of coordinate frames -/

/-- The coordinate basis, indexed as an orientation is. -/
def slotBasis : Basis (Fin (finrank ℝ 𝔼)) ℝ 𝔼 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)

theorem slotBasis_apply (i : Fin (finrank ℝ 𝔼)) :
    slotBasis i = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) := by
  simp [slotBasis]

/-- The factor of one point in the sign of a configuration. -/
def coordinateSign (o : Manifold.Orientation (𝓡 3) M) (c x : M) : ℝ :=
  frameSign (o.toFun x) fun i =>
    tangentCoordChange (𝓡 3) c x x (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)

theorem configurationSign_eq (o : Manifold.Orientation (𝓡 3) M) (c x : Fin m → M) :
    configurationSign o c x = ∏ v, coordinateSign o (c v) (x v) := rfl

theorem coordinateSign_eq (o : Manifold.Orientation (𝓡 3) M) {c x : M}
    (hx : x ∈ (extChartAt (𝓡 3) c).source) :
    coordinateSign o c x = SignType.sign (tangentCoordChange (𝓡 3) c x x).det *
      frameSign (o.toFun x) (fun i => (slotBasis i : TangentSpace (𝓡 3) x)) := by
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) := inferInstanceAs (FiniteDimensional ℝ 𝔼)
  let b : Basis (Fin (finrank ℝ 𝔼)) ℝ (TangentSpace (𝓡 3) x) := slotBasis
  have h := frameSign_comp_basis (V := TangentSpace (𝓡 3) x) (o.toFun x) b
    ((tangentCoordChange (𝓡 3) c x x : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼)
    (det_tangentCoordChange_ne_zero (𝓡 3) hx)
  refine Eq.trans ?_ h
  unfold coordinateSign
  congr 1
  funext i
  rw [← slotBasis_apply]
  rfl

/-- The sign changes by the sign of the Jacobian determinant. -/
theorem coordinateSign_change (o : Manifold.Orientation (𝓡 3) M) {c d x : M}
    (hc : x ∈ (extChartAt (𝓡 3) c).source) (hd : x ∈ (extChartAt (𝓡 3) d).source) :
    coordinateSign o c x =
      SignType.sign (tangentCoordChange (𝓡 3) c d x).det * coordinateSign o d x := by
  have h : tangentCoordChange (𝓡 3) c x x =
      (tangentCoordChange (𝓡 3) d x x).comp (tangentCoordChange (𝓡 3) c d x) := by
    ext v : 1
    exact (tangentCoordChange_comp (I := 𝓡 3)
      ⟨⟨hc, hd⟩, mem_extChartAt_source (I := 𝓡 3) x⟩).symm
  rw [coordinateSign_eq o hc, coordinateSign_eq o hd, h, ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, sign_mul, SignType.coe_mul]
  ring

/-- The sign is locally constant on the domain of the chart. -/
theorem coordinateSign_eventuallyEq (o : Manifold.Orientation (𝓡 3) M) {c x₀ : M}
    (hx₀ : x₀ ∈ (extChartAt (𝓡 3) c).source) :
    ∀ᶠ x in 𝓝 x₀, coordinateSign o c x = coordinateSign o c x₀ := by
  let T : 𝔼 ≃ₗ[ℝ] 𝔼 := (finBasis ℝ 𝔼).equiv slotBasis (Equiv.refl _)
  have key : ∀ x ∈ (extChartAt (𝓡 3) c).source, coordinateSign o c x =
      SignType.sign (LinearMap.det (T : 𝔼 →ₗ[ℝ] 𝔼)) *
        frameSign (o.toFun x) (chartFrame (𝓡 3) c x) := by
    intro x hx
    have : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) := inferInstanceAs (FiniteDimensional ℝ 𝔼)
    let b : Basis (Fin (finrank ℝ 𝔼)) ℝ (TangentSpace (𝓡 3) x) := finBasis ℝ 𝔼
    have hA := frameSign_comp_basis (V := TangentSpace (𝓡 3) x) (o.toFun x) b
      ((tangentCoordChange (𝓡 3) c x x : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼)
      (det_tangentCoordChange_ne_zero (𝓡 3) hx)
    have hT := frameSign_comp_basis (V := TangentSpace (𝓡 3) x) (o.toFun x) b (T : 𝔼 →ₗ[ℝ] 𝔼)
      (LinearEquiv.isUnit_det' T).ne_zero
    have hbase : frameSign (o.toFun x) (fun i => (slotBasis i : TangentSpace (𝓡 3) x)) =
        SignType.sign (LinearMap.det (T : 𝔼 →ₗ[ℝ] 𝔼)) *
          frameSign (o.toFun x) (fun i => (b i : TangentSpace (𝓡 3) x)) := by
      refine Eq.trans ?_ hT
      congr 1
      funext i
      exact ((finBasis ℝ 𝔼).equiv_apply i slotBasis (Equiv.refl _)).symm
    have hframe : frameSign (o.toFun x) (chartFrame (𝓡 3) c x) =
        SignType.sign (tangentCoordChange (𝓡 3) c x x).det *
          frameSign (o.toFun x) (fun i => (b i : TangentSpace (𝓡 3) x)) := hA
    rw [coordinateSign_eq o hx, hbase, hframe]
    ring
  filter_upwards [frameSign_chartFrame_eventuallyEq (𝓡 3) o hx₀,
    (isOpen_extChartAt_source (I := 𝓡 3) c).mem_nhds hx₀] with x hx hxs
  rw [key x hxs, key x₀ hx₀, hx]

omit [IsManifold (𝓡 3) ∞ M] in
theorem abs_frameSign_le {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]
    (o : _root_.Orientation ℝ V ι) (v : ι → V) : |frameSign o v| ≤ 1 := by
  unfold frameSign
  split <;> simp

theorem abs_configurationSign_le (o : Manifold.Orientation (𝓡 3) M) (c x : Fin m → M) :
    |configurationSign o c x| ≤ 1 := by
  rw [configurationSign, Finset.abs_prod]
  exact Finset.prod_le_one (fun v _ => abs_nonneg _) fun v _ => abs_frameSign_le _ _

/-! ### Products of charts -/

/-- The product of the targets of the charts. -/
def chartBox (c : Fin m → M) : Set (Fin m → 𝔼) := {y | ∀ v, y v ∈ (extChartAt (𝓡 3) (c v)).target}

omit [IsManifold (𝓡 3) ∞ M] in
theorem isOpen_chartBox (c : Fin m → M) : IsOpen (chartBox c) := by
  simp only [chartBox, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun v =>
    (isOpen_extChartAt_target (I := 𝓡 3) (c v)).preimage (continuous_apply v)

omit [IsManifold (𝓡 3) ∞ M] in
theorem continuousOn_point (c : Fin m → M) (v : Fin m) :
    ContinuousOn (fun y : Fin m → 𝔼 => (extChartAt (𝓡 3) (c v)).symm (y v)) (chartBox c) :=
  (continuousOn_extChartAt_symm (c v)).comp (continuous_apply v).continuousOn fun _ hy => hy v

omit [IsManifold (𝓡 3) ∞ M] in
theorem isOpen_configurationChartDomain [T2Space M] (c : Fin m → M) :
    IsOpen (configurationChartDomain c) := by
  refine isOpen_iff_mem_nhds.2 fun y ⟨hy, hinj⟩ => ?_
  have h : ∀ᶠ z in 𝓝 y, ∀ a b : Fin m, a ≠ b →
      (extChartAt (𝓡 3) (c a)).symm (z a) ≠ (extChartAt (𝓡 3) (c b)).symm (z b) := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun z h => absurd hab h
    · exact ((((continuousOn_point c a).continuousAt ((isOpen_chartBox c).mem_nhds hy)).prodMk
        ((continuousOn_point c b).continuousAt ((isOpen_chartBox c).mem_nhds hy))).eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (hinj.ne hab))).mono
        fun z hz _ => hz
  filter_upwards [(isOpen_chartBox c).mem_nhds hy, h] with z hz hne
  exact ⟨hz, fun a b heq => by_contra fun hab => hne a b hab heq⟩

/-- The sign of a configuration is continuous on a product of charts. -/
theorem continuousOn_configurationSign (o : Manifold.Orientation (𝓡 3) M) (c : Fin m → M) :
    ContinuousOn (fun y => configurationSign o c fun v => (extChartAt (𝓡 3) (c v)).symm (y v))
      (chartBox c) := by
  simp only [configurationSign_eq]
  refine continuousOn_finsetProd _ fun v _ => ?_
  have h : ContinuousOn (coordinateSign o (c v)) (extChartAt (𝓡 3) (c v)).source := fun x hx =>
    (continuousAt_const.congr
      (Filter.EventuallyEq.symm (coordinateSign_eventuallyEq o hx))).continuousWithinAt
  exact h.comp (continuousOn_point c v) fun y hy => (extChartAt (𝓡 3) (c v)).map_target (hy v)

variable [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
  {F : (Fin m → M) → (Fin m × Fin 3 → 𝔼) → ℝ}
  (ρ σ : SmoothPartitionOfUnity M (𝓡 3) M Set.univ)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
theorem abs_prod_weight_le (c x : Fin m → M) : |∏ v, ρ (c v) (x v)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun v _ => abs_nonneg _) fun v _ => by
    rw [abs_of_nonneg (ρ.nonneg _ _)]
    exact ρ.le_one _ _

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
theorem continuousOn_prod_weight (c d : Fin m → M) :
    ContinuousOn (fun y => ∏ v, ρ (d v) ((extChartAt (𝓡 3) (c v)).symm (y v))) (chartBox c) :=
  continuousOn_finsetProd _ fun v _ =>
    (ρ (d v)).contMDiff.continuous.comp_continuousOn (continuousOn_point c v)

/-- The weighted integrand is absolutely integrable. -/
theorem integrableOn_weightedIntegrand (hF : IsLocallyIntegrable F)
    (hρ : ρ.IsSubordinate fun c => (chartAt 𝔼 c).source) (c : Fin m → M) :
    IntegrableOn (weightedIntegrand o F (fun a b => ρ a b) c) (configurationChartDomain c) := by
  let K : Set (Fin m → 𝔼) :=
    Set.univ.pi fun v => extChartAt (𝓡 3) (c v) '' tsupport (ρ (c v))
  have hsub : ∀ v, tsupport (ρ (c v)) ⊆ (extChartAt (𝓡 3) (c v)).source := fun v => by
    rw [extChartAt_source]
    exact hρ (c v)
  have hK : IsCompact K := isCompact_univ_pi fun v =>
    (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (c v)).mono (hsub v))
  have hKbox : ∀ y ∈ K, y ∈ chartBox c := fun y hy v => by
    obtain ⟨x, hx, hxy⟩ := hy v (mem_univ v)
    exact hxy ▸ (extChartAt (𝓡 3) (c v)).map_source (hsub v hx)
  let g : (Fin m → 𝔼) → ℝ := fun y => F (fun v => (extChartAt (𝓡 3) (c v)).symm (y v))
    (configurationChartFrame c fun v => (extChartAt (𝓡 3) (c v)).symm (y v))
  have hg : IntegrableOn g (K ∩ configurationChartDomain c) := by
    refine hK.induction_on
      (p := fun t => IntegrableOn g (t ∩ configurationChartDomain c) volume) (by simp)
      (fun t t' htt h => h.mono_set (inter_subset_inter_left _ htt))
      (fun t t' h h' => by rw [union_inter_distrib_right]; exact h.union h') fun y hy => ?_
    obtain ⟨U, hU, hint⟩ := hF c y (hKbox y hy)
    exact ⟨U, nhdsWithin_le_nhds hU, hint⟩
  have hdom : MeasurableSet (configurationChartDomain c) :=
    (isOpen_configurationChartDomain c).measurableSet
  have hmeas : MeasurableSet (K ∩ configurationChartDomain c) := hK.measurableSet.inter hdom
  have h1 : IntegrableOn (weightedIntegrand o F (fun a b => ρ a b) c)
      (K ∩ configurationChartDomain c) := by
    refine Integrable.bdd_mul (c := 1) hg
      ((((continuousOn_prod_weight ρ c c).mul (continuousOn_configurationSign o c)).mono
        fun y hy => hKbox y hy.1).aestronglyMeasurable hmeas) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (abs_prod_weight_le ρ _ _) (abs_nonneg _) (abs_configurationSign_le _ _ _)
  have h2 : IntegrableOn (weightedIntegrand o F (fun a b => ρ a b) c)
      (configurationChartDomain c \ K) := by
    refine integrableOn_zero.congr_fun (fun y hy => ?_) (hdom.diff hK.measurableSet)
    obtain ⟨v, hv⟩ : ∃ v, y v ∉ extChartAt (𝓡 3) (c v) '' tsupport (ρ (c v)) := by
      by_contra h
      push Not at h
      exact hy.2 fun v _ => h v
    have h0 : ρ (c v) ((extChartAt (𝓡 3) (c v)).symm (y v)) = 0 := by
      by_contra hne
      exact hv ⟨_, subset_tsupport _ hne, (extChartAt (𝓡 3) (c v)).right_inv (hy.1.1 v)⟩
    have hw : ∏ v, ρ (c v) ((extChartAt (𝓡 3) (c v)).symm (y v)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) h0
    simp only [weightedIntegrand, hw, zero_mul]
  refine (h1.union h2).mono_set fun y hy => ?_
  by_cases hyK : y ∈ K
  · exact Or.inl ⟨hyK, hy⟩
  · exact Or.inr ⟨hy, hyK⟩

/-- The integral in the charts at `c` weighted by the functions of `σ` at `d` as well. -/
def pairIntegral (F : (Fin m → M) → (Fin m × Fin 3 → 𝔼) → ℝ) (c d : Fin m → M) : ℝ :=
  ∫ y in configurationChartDomain c,
    (∏ v, σ (d v) ((extChartAt (𝓡 3) (c v)).symm (y v))) *
      weightedIntegrand o F (fun a b => ρ a b) c y

/-- The part of the configurations in the charts at `c` lying in those at `d`. -/
def overlap (c d : Fin m → M) : Set (Fin m → 𝔼) :=
  configurationChartDomain c ∩
    {y | ∀ v, (extChartAt (𝓡 3) (c v)).symm (y v) ∈ (extChartAt (𝓡 3) (d v)).source}

/-- The change from the charts at `c` to those at `d`. -/
def change (c d : Fin m → M) (y : Fin m → 𝔼) : Fin m → 𝔼 :=
  fun v => extChartAt (𝓡 3) (d v) ((extChartAt (𝓡 3) (c v)).symm (y v))

/-- Its derivative. -/
def changeDeriv (c d : Fin m → M) (x : Fin m → M) : (Fin m → 𝔼) →L[ℝ] Fin m → 𝔼 :=
  ContinuousLinearMap.pi fun v =>
    (tangentCoordChange (𝓡 3) (c v) (d v) (x v)).comp (ContinuousLinearMap.proj v)

omit [T2Space M] [CompactSpace M] in
theorem det_changeDeriv (c d x : Fin m → M) :
    (changeDeriv c d x).det = ∏ v, (tangentCoordChange (𝓡 3) (c v) (d v) (x v)).det :=
  LinearMap.det_pi fun v =>
    ((tangentCoordChange (𝓡 3) (c v) (d v) (x v) : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼)

omit [T2Space M] [CompactSpace M] in
/-- The derivative of the change of charts. -/
theorem hasFDerivAt_change {c d : Fin m → M} {y : Fin m → 𝔼} (hy : y ∈ chartBox c)
    (hd : ∀ v, (extChartAt (𝓡 3) (c v)).symm (y v) ∈ (extChartAt (𝓡 3) (d v)).source) :
    HasFDerivAt (change c d) (changeDeriv c d fun v => (extChartAt (𝓡 3) (c v)).symm (y v)) y := by
  refine hasFDerivAt_pi.2 fun v => ?_
  have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 3) (x := c v) (y := d v)
    (z := (extChartAt (𝓡 3) (c v)).symm (y v))
    ⟨(extChartAt (𝓡 3) (c v)).map_target (hy v), hd v⟩
  rw [(extChartAt (𝓡 3) (c v)).right_inv (hy v), modelWithCornersSelf_coe, range_id,
    hasFDerivWithinAt_univ] at h
  exact h.comp y (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => 𝔼) v).hasFDerivAt

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] in
theorem isOpen_overlap (c d : Fin m → M) : IsOpen (overlap c d) := by
  have h : IsOpen (configurationChartDomain c ∩ ⋂ v,
      chartBox c ∩ (fun y => (extChartAt (𝓡 3) (c v)).symm (y v)) ⁻¹'
        (extChartAt (𝓡 3) (d v)).source) :=
    (isOpen_configurationChartDomain c).inter (isOpen_iInter_of_finite fun v =>
      (continuousOn_point c v).isOpen_inter_preimage (isOpen_chartBox c)
        (isOpen_extChartAt_source _))
  refine (?_ : overlap c d = _) ▸ h
  ext y
  simp only [overlap, mem_inter_iff, mem_iInter, mem_preimage, mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun v => ⟨h1.1, h2 v⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun v => (h2 v).2⟩⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
theorem symm_change {c d : Fin m → M} {y : Fin m → 𝔼} (hy : y ∈ overlap c d) :
    (fun v => (extChartAt (𝓡 3) (d v)).symm (change c d y v)) =
      fun v => (extChartAt (𝓡 3) (c v)).symm (y v) :=
  funext fun v => (extChartAt (𝓡 3) (d v)).left_inv (hy.2 v)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
theorem mapsTo_change (c d : Fin m → M) : MapsTo (change c d) (overlap c d) (overlap d c) := by
  intro y hy
  refine ⟨⟨fun v => (extChartAt (𝓡 3) (d v)).map_source (hy.2 v), ?_⟩, fun v => ?_⟩
  · rw [symm_change hy]
    exact hy.1.2
  · rw [congrFun (symm_change hy) v]
    exact (extChartAt (𝓡 3) (c v)).map_target (hy.1.1 v)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
theorem change_change {c d : Fin m → M} {y : Fin m → 𝔼} (hy : y ∈ overlap c d) :
    change d c (change c d y) = y :=
  funext fun v => by
    show extChartAt (𝓡 3) (c v) ((extChartAt (𝓡 3) (d v)).symm (change c d y v)) = y v
    rw [congrFun (symm_change hy) v]
    exact (extChartAt (𝓡 3) (c v)).right_inv (hy.1.1 v)

omit [CompactSpace M] in
/-- Exchanging the two partitions. -/
theorem pairIntegral_comm (hF : IsTopForm F)
    (hρ : ρ.IsSubordinate fun c => (chartAt 𝔼 c).source)
    (hσ : σ.IsSubordinate fun c => (chartAt 𝔼 c).source) (c d : Fin m → M) :
    pairIntegral o ρ σ F c d = pairIntegral o σ ρ F d c := by
  have restrict : ∀ (ρ σ : SmoothPartitionOfUnity M (𝓡 3) M Set.univ),
      σ.IsSubordinate (fun c => (chartAt 𝔼 c).source) → ∀ c d : Fin m → M,
      pairIntegral o ρ σ F c d = ∫ y in overlap c d,
        (∏ v, σ (d v) ((extChartAt (𝓡 3) (c v)).symm (y v))) *
          weightedIntegrand o F (fun a b => ρ a b) c y := by
    intro ρ σ hσ c d
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (isOpen_configurationChartDomain c).measurableSet inter_subset_left fun y hy => ?_
    obtain ⟨v, hv⟩ : ∃ v,
        (extChartAt (𝓡 3) (c v)).symm (y v) ∉ (extChartAt (𝓡 3) (d v)).source := by
      by_contra h
      push Not at h
      exact hy.2 ⟨hy.1, h⟩
    have h0 : σ (d v) ((extChartAt (𝓡 3) (c v)).symm (y v)) = 0 := by
      by_contra hne
      rw [extChartAt_source] at hv
      exact hv (hσ (d v) (subset_tsupport _ hne))
    rw [Finset.prod_eq_zero (Finset.mem_univ v) h0, zero_mul]
  have himg : change c d '' overlap c d = overlap d c :=
    Subset.antisymm (mapsTo_change c d).image_subset
      fun y hy => ⟨change d c y, mapsTo_change d c hy, change_change hy⟩
  have hinj : InjOn (change c d) (overlap c d) := fun y hy y' hy' h => by
    rw [← change_change hy, h, change_change hy']
  rw [restrict ρ σ hσ c d, restrict σ ρ hρ d c, ← himg,
    integral_image_eq_integral_abs_det_fderiv_smul volume (isOpen_overlap c d).measurableSet
      (fun y hy => (hasFDerivAt_change hy.1.1 hy.2).hasFDerivWithinAt) hinj]
  refine setIntegral_congr_fun (isOpen_overlap c d).measurableSet fun y hy => ?_
  set x : Fin m → M := fun v => (extChartAt (𝓡 3) (c v)).symm (y v) with hx
  have hxc : ∀ v, x v ∈ (extChartAt (𝓡 3) (c v)).source := fun v =>
    (extChartAt (𝓡 3) (c v)).map_target (hy.1.1 v)
  have hpt : ∀ v, (extChartAt (𝓡 3) (d v)).symm (change c d y v) = x v :=
    congrFun (symm_change hy)
  have hsign : configurationSign o c x =
      (∏ v, (SignType.sign (tangentCoordChange (𝓡 3) (c v) (d v) (x v)).det : ℝ)) *
        configurationSign o d x := by
    simp only [configurationSign_eq, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => coordinateSign_change o (hxc v) (hy.2 v)
  have habs : (∏ v, (SignType.sign (tangentCoordChange (𝓡 3) (c v) (d v) (x v)).det : ℝ)) *
      (∏ v, (tangentCoordChange (𝓡 3) (c v) (d v) (x v)).det) =
      |∏ v, (tangentCoordChange (𝓡 3) (c v) (d v) (x v)).det| := by
    rw [← Finset.prod_mul_distrib, Finset.abs_prod]
    exact Finset.prod_congr rfl fun v _ => sign_mul_self _
  simp only [weightedIntegrand, hpt, det_changeDeriv, smul_eq_mul, ← hx]
  rw [hsign, hF c d x hxc hy.2, ← habs]
  ring

open Classical in
/-- Inserting a second partition. -/
theorem integral_eq_sum_pairIntegral (hF : IsLocallyIntegrable F)
    (hρ : ρ.IsSubordinate fun c => (chartAt 𝔼 c).source) {S : Finset M}
    (hS : ∀ i z, σ i z ≠ 0 → i ∈ S) (c : Fin m → M) :
    ∫ y in configurationChartDomain c, weightedIntegrand o F (fun a b => ρ a b) c y =
      ∑ d ∈ Fintype.piFinset fun _ : Fin m => S, pairIntegral o ρ σ F c d := by
  have hone : ∀ x : Fin m → M,
      ∑ d ∈ Fintype.piFinset (fun _ : Fin m => S), ∏ v, σ (d v) (x v) = 1 := by
    intro x
    rw [← Finset.prod_univ_sum (fun _ : Fin m => S) fun v i => σ i (x v)]
    refine Finset.prod_eq_one fun v _ => ?_
    rw [← finsum_eq_sum_of_support_subset _ fun i hi => hS i _ hi]
    exact σ.sum_eq_one (mem_univ _)
  unfold pairIntegral
  rw [← integral_finsetSum]
  · simp only [← Finset.sum_mul, hone, one_mul]
  · intro d _
    exact (integrableOn_weightedIntegrand o ρ hF hρ c).bdd_mul (c := 1)
      (((continuousOn_prod_weight σ c d).mono fun y hy => hy.1).aestronglyMeasurable
        (isOpen_configurationChartDomain c).measurableSet)
      (Eventually.of_forall fun y => abs_prod_weight_le σ _ _)

/-- The sum of the integrals does not depend on the partition. -/
theorem finsum_integral_eq (hF : IsTopForm F) (hF' : IsLocallyIntegrable F)
    (hρ : ρ.IsSubordinate fun c => (chartAt 𝔼 c).source)
    (hσ : σ.IsSubordinate fun c => (chartAt 𝔼 c).source) :
    ∑ᶠ c : Fin m → M, ∫ y in configurationChartDomain c,
        weightedIntegrand o F (fun a b => ρ a b) c y =
      ∑ᶠ c : Fin m → M, ∫ y in configurationChartDomain c,
        weightedIntegrand o F (fun a b => σ a b) c y := by
  classical
  have index : ∀ τ : SmoothPartitionOfUnity M (𝓡 3) M Set.univ, ∃ T : Finset M,
      (∀ i z, τ i z ≠ 0 → i ∈ T) ∧
      ∑ᶠ c : Fin m → M, ∫ y in configurationChartDomain c,
          weightedIntegrand o F (fun a b => τ a b) c y =
        ∑ c ∈ Fintype.piFinset fun _ : Fin m => T, ∫ y in configurationChartDomain c,
          weightedIntegrand o F (fun a b => τ a b) c y := by
    intro τ
    have hfin : {i : M | (Function.support (τ i)).Nonempty}.Finite :=
      τ.locallyFinite.finite_nonempty_of_compact
    refine ⟨hfin.toFinset, fun i z hz => hfin.mem_toFinset.2 ⟨z, hz⟩,
      finsum_eq_sum_of_support_subset _ fun c hc => ?_⟩
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun v => hfin.mem_toFinset.2 ?_)
    by_contra hv
    refine hc ?_
    have h0 : ∀ z, τ (c v) z = 0 := fun z => by_contra fun hz => hv ⟨z, hz⟩
    refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
    rw [weightedIntegrand, Finset.prod_eq_zero (Finset.mem_univ v) (h0 _), zero_mul, zero_mul]
  obtain ⟨T, hT, hTsum⟩ := index ρ
  obtain ⟨S, hS, hSsum⟩ := index σ
  rw [hTsum, hSsum, Finset.sum_congr rfl fun c _ =>
      integral_eq_sum_pairIntegral o ρ σ hF' hρ hS c,
    Finset.sum_congr rfl fun c _ => integral_eq_sum_pairIntegral o σ ρ hF' hσ hT c,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ =>
    pairIntegral_comm o ρ σ hF hρ hσ c d

/-- **The integral over configurations exists and is unique.** -/
theorem existsUnique_isIntegralOverConfigurations (hF : IsTopForm F)
    (hF' : IsLocallyIntegrable F) : ∃! r, IsIntegralOverConfigurations o F r := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡 3) M
  exact ⟨_, fun σ hσ => ⟨integrableOn_weightedIntegrand o σ hF' hσ,
      finsum_integral_eq o σ ρ hF hF' hσ hρ⟩, fun r hr => (hr ρ hρ).2.symm⟩

end Jacobi.ConfigurationPartition

end
