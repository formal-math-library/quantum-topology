/-
One-forms with values in isomorphic bundles: the covariant derivatives for two metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Change
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FormMap

/-!
# Change of the metric for one-forms

Let a manifold carry two Riemannian metrics with one orientation and isomorphic bundles, and let
everything agree off a compact set.  Then the one-forms with values in the bundles are isomorphic,
and their covariant derivatives correspond up to a term of order zero.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isChange_of_isJetField`: a criterion for
  isomorphisms of bundles.
* `FurtherProofs.InstantonKnot.MetricBundle.isChange_forms`: the one-forms.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

section Matrix

variable {X : Type*} {n : ℕ} {A B : X → Matrix (Fin n) (Fin n) ℝ}

/-- Products of bounded matrices are bounded. -/
private theorem exists_abs_mul_le {K : Set X} (hA : ∃ C, ∀ x ∈ K, ∀ i l, |A x i l| ≤ C)
    (hB : ∃ C, ∀ x ∈ K, ∀ i l, |B x i l| ≤ C) : ∃ C, ∀ x ∈ K, ∀ i l, |(A x * B x) i l| ≤ C := by
  obtain ⟨C, hC⟩ := hA
  obtain ⟨C', hC'⟩ := hB
  refine ⟨∑ _j : Fin n, |C| * |C'|, fun x hx i l => ?_⟩
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul ((hC x hx i j).trans (le_abs_self C)) ((hC' x hx j l).trans (le_abs_self C'))
    (abs_nonneg _) (abs_nonneg C)

private theorem stronglyMeasurable_mul_apply [MeasurableSpace X]
    (hA : ∀ i l, StronglyMeasurable fun x => A x i l)
    (hB : ∀ i l, StronglyMeasurable fun x => B x i l) (i l : Fin n) :
    StronglyMeasurable fun x => (A x * B x) i l := by
  simp only [Matrix.mul_apply]
  exact Finset.stronglyMeasurable_fun_sum _ fun j _ => (hA i j).mul (hB j l)

end Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {n : ℕ} {T T' : MetricFrame I M n} {K s : Set M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

namespace MetricBundle

/-- **Isomorphic bundles for two metrics** whose covariant derivatives agree off a compact set. -/
theorem isChange_of_isJetField {F : MetricBundle T V} {F' : MetricBundle T' V'}
    {S : M → Matrix (Fin n) (Fin n) ℝ} {Y : M → V →L[ℝ] V'} {Z : M → V' →L[ℝ] V}
    (hS : ∀ i x, T'.frame i x = ∑ l, S x i l • T.frame l x)
    (hSm : ∀ i l, StronglyMeasurable fun x => S x i l)
    (hSb : ∃ C, ∀ x i l, |S x i l| ≤ C) (hYm : StronglyMeasurable Y)
    (hY : ∃ C, IsJetField F F' Y C) (hZ : ∃ C, IsJetField F' F Z C)
    (h1 : ∀ x p, Z x (Y x p) = p) (h2 : ∀ x p, Y x (Z x p) = p) (hK : IsCompact K)
    (h : ∀ x ∉ K, ∀ u, F.IsSmooth u → ∀ i, F'.deriv i (fun y => Y y (u y)) x =
      ∑ l, S x i l • Y x (F.deriv l u x)) :
    IsChange F F' Y Z (fun x => formMap (S x) (Y x)) K := by
  obtain ⟨C, hC⟩ := hSb
  obtain ⟨C', hC'⟩ := hY
  obtain ⟨R, hR, ⟨B, hB⟩, hR0, hR'⟩ := exists_deriv_field_of_isCompact hS hSm
    (fun _ _ => ⟨C, fun x _ => hC x⟩) (fun u hu => hC'.isSmooth hu) hK h
  refine ⟨⟨C', hC'⟩, hZ, h1, h2, stronglyMeasurable_formMap hSm hYm,
    ⟨(√n * (n * (|C| * C'))).toNNReal, fun x => ?_⟩,
    fun x => (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V').symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i => R i x, stronglyMeasurable_toForm hR fun x a i => rfl,
    ⟨(√n * |B|).toNNReal, fun x => ?_⟩, fun x hx => ?_, fun u x hu => ?_⟩
  · rw [Real.coe_toNNReal _ (by positivity)]
    exact norm_formMap_le (abs_nonneg C) (fun i l => (hC x i l).trans (le_abs_self C))
      (hC'.norm_le x)
  · rw [Real.coe_toNNReal _ (by positivity)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
    rw [mul_assoc]
    exact norm_le_of_forall (by positivity) fun i =>
      (R i x).le_of_opNorm_le ((hB x i).trans (le_abs_self B)) a
  · ext a i
    show R i x a = 0
    rw [hR0 x hx, zero_apply]
  · ext i : 1
    rw [PiLp.add_apply, formMap_apply]
    exact hR' x u (hu.isDiffAt x) i

variable {F : MetricBundle T V} {F' : MetricBundle T' V} {S : M → Matrix (Fin n) (Fin n) ℝ}
  {U : M → V ≃ₗᵢ[ℝ] V} {C₀ : ℝ≥0}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] in
/-- The covariant derivatives of one-forms agree where the bundles do. -/
private theorem deriv_formMap_eq (hs : IsOpen s) (hF : F.IsIdentification F' (.ofSet s hs))
    (hU : F.IsCovered F' (.refl M) U) (hS : ∀ i x, T'.frame i x = ∑ l, S x i l • T.frame l x)
    (hS1 : ∀ x ∈ s, S x = 1) (hU1 : ∀ x ∈ s, U x = .refl ℝ V) {x : M} (hx : x ∈ s)
    {a : M → PiLp 2 fun _ : Fin n => V} (ha : F.forms.IsSmooth a) (i : Fin n) :
    F'.forms.deriv i (fun y => formMap (S y) (U y) (a y)) x = F.forms.deriv i a x := by
  have h1 : (fun y => formMap (S y) (U y) (a y)) =ᶠ[𝓝 x] a := by
    filter_upwards [hs.mem_nhds hx] with y hy
    rw [hS1 y hy, hU1 y hy]
    exact congrArg (fun L : _ →L[ℝ] _ => L (a y)) formMap_one_id
  exact (hF.forms.deriv_comp hx ((hU.isSmooth_formMap hS ha).isDiffAt x) i).symm.trans
    (deriv_congr_of_eventuallyEq h1 i)

/-- One-forms of class `L²_1` go to such forms. -/
private theorem exists_isJetField_formMap (hs : IsOpen s) (hK : IsCompact sᶜ)
    (hF : F.IsIdentification F' (.ofSet s hs)) (hU : F.IsCovered F' (.refl M) U)
    (hS : ∀ i x, T'.frame i x = ∑ l, S x i l • T.frame l x)
    (hSm : ∀ i l, StronglyMeasurable fun x => S x i l)
    (hSb : ∀ K, IsCompact K → ∃ C, ∀ x ∈ K, ∀ i l, |S x i l| ≤ C)
    (hS1 : ∀ x ∈ s, S x = 1) (hU1 : ∀ x ∈ s, U x = .refl ℝ V) (hC₀ : 1 ≤ C₀)
    (hν : T'.volume ≤ (C₀ : ℝ≥0∞) • T.volume) :
    ∃ C, IsJetField F.forms F'.forms (fun x => formMap (S x) (U x)) C := by
  obtain ⟨C, hC⟩ := hSb _ hK
  refine exists_isJetField hS hSm hSb (fun a ha => hU.isSmooth_formMap hS ha) hC₀ hν hK
    (B' := √n * (n * (|C| * 1))) (fun x hx => norm_formMap_le (abs_nonneg C)
      (fun i l => (hC x hx i l).trans (le_abs_self C))
      (U x).toLinearIsometry.norm_toContinuousLinearMap_le) fun x hx => ?_
  rw [notMem_compl_iff] at hx
  refine ⟨?_, fun a ha => congrArg norm (PiLp.ext fun i => ?_)⟩
  · rw [hS1 x hx, hU1 x hx]
    exact (congrArg norm formMap_one_id).trans_le ContinuousLinearMap.norm_id_le
  · exact deriv_formMap_eq hs hF hU hS hS1 hU1 hx ha i

/-- One-forms with values in isomorphic bundles, given the bounds of the matrices. -/
private theorem isChange_formMap (hs : IsOpen s) (hK : IsCompact sᶜ)
    (hF : F.IsIdentification F' (.ofSet s hs)) (hU : F.IsCovered F' (.refl M) U)
    (hS : ∀ i x, T'.frame i x = ∑ l, S x i l • T.frame l x)
    (hSm : ∀ i l, StronglyMeasurable fun x => S x i l)
    (hSm' : ∀ i l, StronglyMeasurable fun x => (S x)⁻¹ i l)
    (hSb : ∀ K, IsCompact K → ∃ C, ∀ x ∈ K, ∀ i l, |S x i l| ≤ C)
    (hSb' : ∀ K, IsCompact K → ∃ C, ∀ x ∈ K, ∀ i l, |(S x)⁻¹ i l| ≤ C)
    (hu : ∀ x, IsUnit (S x).det) (hS1 : ∀ x ∈ s, S x = 1) (hU1 : ∀ x ∈ s, U x = .refl ℝ V)
    (hC₀ : 1 ≤ C₀) (hν : T'.volume ≤ (C₀ : ℝ≥0∞) • T.volume)
    (hν' : T.volume ≤ (C₀ : ℝ≥0∞) • T'.volume) :
    IsChange F.forms F'.forms (fun x => formMap (S x) (U x))
      (fun x => formMap (S x)⁻¹ (U x).symm) (fun x => formMap (S x) (formMap (S x) (U x))) sᶜ := by
  have hS' (i : Fin n) (x : M) : T.frame i x = ∑ l, (S x)⁻¹ i l • T'.frame l x := by
    simp only [hS]
    rw [← sum_mul_smul, Matrix.nonsing_inv_mul _ (hu x)]
    simp [Matrix.one_apply]
  have hU' : F'.IsCovered F (.refl M) fun x => (U x).symm := hU.symm contMDiff_id.contMDiffOn
  have hU1' (x) (hx : x ∈ s) : (U x).symm = .refl ℝ V := by rw [hU1 x hx]; rfl
  have hF' : F'.IsIdentification F (.ofSet s hs) := hF.symm
  refine isChange_of_isJetField hS hSm ?_ (stronglyMeasurable_formMap hSm hU.stronglyMeasurable)
    (exists_isJetField_formMap hs hK hF hU hS hSm hSb hS1 hU1 hC₀ hν)
    (exists_isJetField_formMap hs hK hF' hU' hS' hSm' hSb'
      (fun x hx => by rw [hS1 x hx, inv_one]) hU1' hC₀ hν') (fun x a => ?_) (fun x a => ?_) hK
        fun x hx a ha i => ?_
  · obtain ⟨C, hC⟩ := hSb _ hK
    refine ⟨max C 1, fun x i l => ?_⟩
    by_cases hx : x ∈ s
    · rw [hS1 x hx, Matrix.one_apply]
      refine le_trans ?_ (le_max_right C 1)
      split_ifs <;> simp
    · exact (hC x hx i l).trans (le_max_left C 1)
  · rw [formMap_formMap, Matrix.nonsing_inv_mul _ (hu x)]
    simp
  · rw [formMap_formMap, Matrix.mul_nonsing_inv _ (hu x)]
    simp
  · rw [notMem_compl_iff] at hx
    rw [deriv_formMap_eq hs hF hU hS hS1 hU1 hx ha i, hS1 x hx, hU1 x hx]
    simp [Matrix.one_apply]

/-- **One-forms with values in isomorphic bundles**, for two metrics which agree off a compact
set. -/
theorem isChange_forms [BoundarylessManifold I M] (G : T.Stretch)
    {R : M → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ x, R x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hRm : ∀ i l, StronglyMeasurable fun x => R x i l)
    (hT : ∀ i x, T'.frame i x = ∑ l, (R x * G.toFun x) i l • T.frame l x)
    (hU : F.IsCovered F' (.refl M) U) (hs : IsOpen s) (hK : IsCompact sᶜ)
    (hF : F.IsIdentification F' (.ofSet s hs)) (hG1 : ∀ x ∈ s, G.toFun x = 1)
    (hR1 : ∀ x ∈ s, R x = 1) (hU1 : ∀ x ∈ s, U x = .refl ℝ V) :
    IsChange F.forms F'.forms (fun x => formMap (R x * G.toFun x) (U x))
      (fun x => formMap (R x * G.toFun x)⁻¹ (U x).symm)
      (fun x => formMap (R x * G.toFun x) (formMap (R x * G.toFun x) (U x))) sᶜ := by
  have hinv (x : M) : (R x * G.toFun x)⁻¹ = G.inv.toFun x * (R x).transpose := by
    rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv (transpose_mul_of_mem (hR x))]
    rfl
  have hR0 (x : M) (i l) : |R x i l| ≤ 1 :=
    entry_norm_bound_of_unitary (Matrix.mem_specialOrthogonalGroup_iff.1 (hR x)).1 i l
  obtain ⟨C₀, h1, h2, h3⟩ := G.exists_volume_le hK fun x hx => hG1 x (notMem_compl_iff.1 hx)
  have hν : T'.volume = (T.stretch G).volume :=
    MetricFrame.volume_eq_of_rotation hR hRm fun i x => (hT i x).trans (sum_mul_smul _ _ _ i)
  refine isChange_formMap hs hK hF hU hT
    (fun i l => stronglyMeasurable_mul_apply hRm G.stronglyMeasurable_apply i l) (fun i l => ?_)
    (fun L hL => exists_abs_mul_le ⟨1, fun x _ => hR0 x⟩ (G.exists_abs_le hL)) (fun L hL => ?_)
    (fun x => ?_) (fun x hx => by rw [hG1 x hx, hR1 x hx, one_mul]) hU1 h1 (hν.trans_le h2)
      (h3.trans_eq (congrArg ((C₀ : ℝ≥0∞) • ·) hν.symm))
  · simp only [hinv]
    exact stronglyMeasurable_mul_apply G.inv.stronglyMeasurable_apply (fun i l => hRm l i) i l
  · simp only [hinv]
    exact exists_abs_mul_le (G.inv.exists_abs_le hL) ⟨1, fun x _ i l => hR0 x l i⟩
  · rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.1 (hR x)).2, one_mul]
    exact (G.det_pos x).ne'.isUnit

end MetricBundle

end FurtherProofs.InstantonKnot
