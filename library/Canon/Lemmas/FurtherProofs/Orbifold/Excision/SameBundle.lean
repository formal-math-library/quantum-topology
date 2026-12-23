/-
The numbers of a four-orbifold with ends for isomorphic bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Deform
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.InnerPart
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapDeformation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.InnerMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SliceShift
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.BundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Limits

/-!
# Isomorphic bundles have the same index

Let two bundles over a four-orbifold with cylindrical ends be isomorphic, and let the isomorphism be
a gauge transformation of the slices far out.  Then the parts of their numbers which do not depend
on the limits are equal.  For the isomorphism carries the one reference connection to a connection
on the other bundle, which is a gauge transform of the reference connection far out.  Between these
two connections on one bundle the index changes as four times the charge does.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.innerPart_eq_of_isBundleMap`
-/

open scoped Manifold ENNReal NNReal Quaternion Topology
open Set Filter MeasureTheory Module
open FurtherProofs.InstantonKnot (ImaginaryForm IsPathBounded formMap formMap_one_apply
  imaginaryBracket imaginaryPair imaginaryPair_imaginarySymbol imaginaryPair_imaginarySymbol_zero
  imaginaryPart imaginarySymbol inner_pairSymbol isDiracSymbol_imaginarySymbol
  isDiracSymbol_pairSymbol pairSymbol toForm toForm_imaginarySymbol valueSymbol
  valueSymbol_quaternion)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- The Hessian at a gauge transform of the reference connection plus `δ`. -/
private def SliceDatum.movedHessian (N : SliceDatum J) (δ : ℝ) {u : N.Slice → ℍ[ℝ]}
    (hu : u ∈ N.bundle.gaugeGroup) : End ℝ (SmoothSection N.bundle.imaginaryPairs) :=
  (0 : SliceTerm N.bundle).hessian (QuaternionBundle.isConnection_zero.gaugeTransform hu) +
    δ • LinearMap.id

/-- Conjugation carries the Hessian at the reference connection to the one at the transform. -/
private theorem SliceDatum.conjPairs_shiftedHessian (N : SliceDatum J) (δ : ℝ)
    {u : N.Slice → ℍ[ℝ]} (hu : u ∈ N.bundle.gaugeGroup)
    (p : SmoothSection N.bundle.imaginaryPairs) :
    QuaternionBundle.conjPairs hu (N.shiftedHessian δ p) =
      N.movedHessian δ hu (QuaternionBundle.conjPairs hu p) := by
  have hA : N.bundle.IsConnection 0 := QuaternionBundle.isConnection_zero
  have h1 := (0 : SliceTerm N.bundle).hessian_gaugeTransform hA hu p
  have h2 : N.bundle.isParallelSymbol_imaginaryPairs.operator =
      (0 : SliceTerm N.bundle).hessian hA := by
    rw [← QuaternionBundle.hessian_eq_operator hA.1]
    exact (add_eq_left.2 (LinearMap.ext fun v => DFunLike.ext _ _ fun y => rfl)).symm
  simp only [SliceDatum.movedHessian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_add, map_smul, h2]
  exact congrArg (· + _) h1.symm

/-- An isometry carries bounds of paths along. -/
private theorem isPathBounded_map {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {D C : End ℝ S} {c : ℝ} (h : IsPathBounded D D c) (U : S ≃ₗᵢ[ℝ] S)
    (hU : ∀ v, U (D v) = C (U v)) : IsPathBounded C C c := by
  have h1 (v : S) : D (U.symm v) = U.symm (C v) := by
    rw [LinearIsometryEquiv.eq_symm_apply, hU, U.apply_symm_apply]
  have h2 {u u' : ℝ → S} (hu : ∀ t, HasDerivAt u (u' t) t) (t : ℝ) :
      HasDerivAt (fun t => U.symm (u t)) (U.symm (u' t)) t :=
    (U.symm.toContinuousLinearEquiv : S →L[ℝ] S).hasFDerivAt.comp_hasDerivAt t (hu t)
  refine ⟨fun v w => ?_, fun {u u'} hu hu' hDu _ hs => ?_, fun {u u'} hu hu' hDu _ hs => ?_⟩
  · rw [← U.symm.inner_map_map, ← h1, h.inner_eq, h1, U.symm.inner_map_map]
  · have hC : Continuous fun t => D (U.symm (u t)) := by
      simp only [h1]
      exact U.symm.continuous.comp hDu
    have h3 := h.mul_integral_norm_sq_le (h2 hu) (U.symm.continuous.comp hu') hC hC
      (hs.comp_left (map_zero U.symm))
    simpa only [h1, ← map_add, LinearIsometryEquiv.norm_map] using h3
  · have hC : Continuous fun t => D (U.symm (u t)) := by
      simp only [h1]
      exact U.symm.continuous.comp hDu
    have h3 := h.mul_integral_norm_sq_le_adjoint (h2 hu) (U.symm.continuous.comp hu') hC hC
      (hs.comp_left (map_zero U.symm))
    simpa only [h1, ← map_sub, LinearIsometryEquiv.norm_map] using h3

/-- The Hessian at a gauge transform is bounded below if that at the connection is. -/
private theorem SliceDatum.isSliceOperator_movedHessian {N : SliceDatum J} {δ : ℝ}
    {u : N.Slice → ℍ[ℝ]} (hu : u ∈ N.bundle.gaugeGroup) {b : ℝ}
    (h : IsSliceOperator (N.shiftedHessian δ) (N.shiftedHessian δ) b) :
    IsSliceOperator (N.movedHessian δ hu) (N.movedHessian δ hu) b := by
  have hB := (QuaternionBundle.isConnection_zero (F := N.bundle)).gaugeTransform hu
  have hs {v} (hv : N.bundle.imaginaryPairs.cylinder.IsSmooth v) :
      N.bundle.imaginaryPairs.cylinder.IsSmooth fun p => N.movedHessian δ hu (hv.path p.1) p.2 :=
    ((QuaternionBundle.isSmooth_hessian_path hB.1 hv).add
      ((0 : SliceTerm N.bundle).isSmooth_hessianTerm_path hB hv)).add (hv.const_smul δ)
  exact ⟨isPathBounded_map h.toIsPathBounded (QuaternionBundle.conjPairs hu)
    (N.conjPairs_shiftedHessian δ hu), hs, hs⟩

/-- The Hessian at a gauge transform has a part of order zero. -/
private theorem SliceDatum.exists_isExtension_movedHessian (N : SliceDatum J) (δ : ℝ)
    {u : N.Slice → ℍ[ℝ]} (hu : u ∈ N.bundle.gaugeGroup) :
    ∃ L, IsExtension pairSymbol L (N.movedHessian δ hu) := by
  have hB := (QuaternionBundle.isConnection_zero (F := N.bundle)).gaugeTransform hu
  obtain ⟨L, hL⟩ := (0 : SliceTerm N.bundle).exists_isExtension_hessian hB
  have h0 : (0 : SliceTerm N.bundle).hessian hB - (-δ) • LinearMap.id = N.movedHessian δ hu :=
    (congrArg ((0 : SliceTerm N.bundle).hessian hB - ·) (neg_smul δ _)).trans (sub_neg_eq_add _ _)
  rw [← h0]
  exact ⟨_, IsExtension.sub_smul hL (-δ)⟩

/-- There is a flow to the Hessian at a gauge transform. -/
private theorem SliceDatum.exists_isSliceFlow_moved (N : SliceDatum J) (δ : ℝ)
    {u : N.Slice → ℍ[ℝ]} (hu : u ∈ N.bundle.gaugeGroup) :
    ∃ m, IsSliceFlow pairSymbol (N.shiftedHessian δ) (N.movedHessian δ hu) m :=
  ⟨_, _, _, IsParallelSymbol.isExtension_add_smul _ δ,
    (N.exists_isExtension_movedHessian δ hu).choose_spec, rfl⟩

/-- **The flow to the gauge transform** is four times the charge between them. -/
private theorem SliceDatum.exists_isSliceFlow_movedHessian (N : SliceDatum J) (δ : ℝ)
    {u : N.Slice → ℍ[ℝ]} (hu : u ∈ N.bundle.gaugeGroup) : ∃ m : ℤ,
      (m : ℝ) = 4 * N.bundle.chernSimonsDifference 0 (N.bundle.gaugeTransform u 0) ∧
      IsSliceFlow pairSymbol (N.shiftedHessian δ) (N.movedHessian δ hu) m := by
  obtain ⟨m, h1⟩ := N.exists_isSliceFlow_moved δ hu
  have hA := QuaternionBundle.isConnection_zero (F := N.bundle)
  have hB := hA.gaugeTransform hu
  have h2 : IsSliceFlow pairSymbol ((0 : SliceTerm N.bundle).hessian hA)
      ((0 : SliceTerm N.bundle).hessian hB) ((0 : SliceTerm N.bundle).hessianFlow hA hB) :=
    ⟨_, _, ((0 : SliceTerm N.bundle).exists_isExtension_hessian hA).choose_spec,
      ((0 : SliceTerm N.bundle).exists_isExtension_hessian hB).choose_spec, rfl⟩
  have hs {D : End ℝ (SmoothSection N.bundle.imaginaryPairs)} (hD : D.IsSymmetric) :
      (D + δ • LinearMap.id).IsSymmetric := hD.add (LinearMap.IsSymmetric.id.smul (by simp))
  have h3 := h1.eq_of_map N.bundle.isParallelSymbol_imaginaryPairs isDiracSymbol_pairSymbol
    inner_pairSymbol (hs (IsParallelSymbol.isSymmetric_operator _ inner_pairSymbol))
    ((0 : SliceTerm N.bundle).isSymmetric_hessian hA)
    (hs ((0 : SliceTerm N.bundle).isSymmetric_hessian hB))
    ((0 : SliceTerm N.bundle).isSymmetric_hessian hB) h2
    (QuaternionBundle.conjPairs hu) (N.conjPairs_shiftedHessian δ hu)
    fun p => ((0 : SliceTerm N.bundle).hessian_gaugeTransform hA hu p).symm
  exact ⟨_, (congrArg Int.cast h3).trans ((0 : SliceTerm N.bundle).hessianFlow_eq hA hB
    ⟨u, hu, rfl⟩), h1⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

/-- The zero perturbation has no derivative. -/
private theorem valueDeriv_zero {A : M → FormSpace} (hA : F.IsConnection A) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) : (0 : Perturbation F).valueDeriv hA hC = 0 := by
  refine ContinuousLinearMap.ext fun f => F.imaginaryForms.denseRange_jetValue.induction_on f
    (isClosed_eq (ContinuousLinearMap.continuous _) continuous_const) fun K => ?_
  rw [Perturbation.valueDeriv_jetValue]
  have h : ‖(0 : Perturbation F).jetDeriv hA hC 0 K‖ ≤ 0 * ‖F.imaginaryForms.jetValue K‖ :=
    Perturbation.norm_jetDeriv_apply_le hA hC 0 K
  exact norm_le_zero_iff.1 (h.trans_eq (zero_mul _))

/-- **The index at a gauge transform.**  Let the connection `A` be a gauge transform of the
reference connection far out. -/
private theorem QuaternionBundle.Ends.innerPart_eq_index_sub [Finite κ] (W : F.Ends N ε) {δ : ℝ}
    (hδ : ∀ k, (N k).HasGap δ) {φ : M → ℝ} (hφ : T.IsExponent φ)
    (hφδ : HasSlope (fun k => (W.toEnd k).toEnd) φ δ) {u : ∀ k, (N k).Slice → ℍ[ℝ]}
    (hu : ∀ k, u k ∈ (N k).bundle.gaugeGroup) {A : M → FormSpace} (hA : F.IsConnection A)
    (hA' : ∃ K, ∀ x, ‖A x‖ ≤ K) {R : ℝ} (hAu : ∀ k t y, R < ε k * t →
      A ((W.endAt k).map (t, y)) = liftForm ((N k).bundle.gaugeTransform (u k) 0 y))
    (hm : MemLp (fun x => imaginaryBracket (imaginaryPart (A x))) ∞ T.volume) :
    W.innerPart δ = (F.imaginaryForms.diracOperator imaginarySymbol (fieldMulL T.volume _ hm +
      T.weightTerm imaginarySymbol hφ)).toLinearMap.index - 4 * F.charge A := by
  cases nonempty_fintype κ
  rw [W.innerPart_eq hδ hφ hφδ]
  obtain ⟨_, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hS
  let Φ (k : κ) : F.End J := { W.toEnd k with term := 0 }
  have hΦ : IsEndSystem W.time fun k => (Φ k).toEnd := W.isEndSystem
  obtain ⟨R', hR'⟩ := hφδ
  have hR : 0 < max 1 (max R R') ∧ R ≤ max 1 (max R R') ∧ R' ≤ max 1 (max R R') := by simp
  set r := max 1 (max R R')
  have hB (k : κ) := (QuaternionBundle.isConnection_zero (F := (N k).bundle)).gaugeTransform (hu k)
  have h2 := hΦ.isEndOperator_sliceDeriv (Φ := Φ) hR.1 (P := 0)
    (fun k A _ t y _ => PiLp.ext (Fin.cases rfl fun _ => rfl)) hA hC hB hA'
    fun k t y ht => hAu k t y (hR.2.1.trans_lt ht)
  obtain ⟨hm', e⟩ := (0 : Perturbation F).exists_sliceDeriv_eq hA hC hA'
  rw [e, valueDeriv_zero, add_zero] at h2
  have h3 := isEndOperator_weightTerm W.isEndSystem hR.1
    (fun k => (W.toEnd k).isSliceBundle_imaginaryForms) imaginaryPair_imaginarySymbol_zero
    (fun k => (N k).bundle.isParallelSymbol_imaginaryPairs) imaginaryPair_imaginarySymbol hφ
    fun k p hp => hR' k p (hR.2.2.trans_lt hp)
  have h4 := h2.add_weightTerm hR.1 imaginaryPair_imaginarySymbol_zero hφ
    fun k p hp => hR' k p (hR.2.2.trans_lt hp)
  choose m hm' hmf using fun k => (N k).exists_isSliceFlow_movedHessian δ (hu k)
  choose K K' hK hK' hKm using hmf
  choose b hb hb' using hδ
  obtain ⟨c, hc, hc0⟩ := ((Filter.eventually_all.2 fun k => Ioo_mem_nhdsGT (hb k)).and
    self_mem_nhdsWithin).exists
  have h5 := QuaternionBundle.isParallelSymbol_imaginarySymbol.index_sub_index_eq_sum_boundedFlow
    isDiracSymbol_imaginarySymbol W.isEndSystem (fun k => (W.toEnd k).isSliceBundle_imaginaryForms)
      (fun k => (W.toEnd k).isSliceBundle_imaginaryValues) imaginaryPair_imaginarySymbol_zero
      (fun k => (N k).bundle.isParallelSymbol_imaginaryPairs) imaginaryPair_imaginarySymbol
      (T.isLayered_weightTerm hφ imaginarySymbol _)
      ((isLayered_fieldMulL hm _).add (T.isLayered_weightTerm hφ imaginarySymbol _)) h3 h4 hR.1
      (fun k => (hb' k).mono (le_of_lt hc0) (hc k).2.le)
      (fun k => (SliceDatum.isSliceOperator_movedHessian (hu k) (hb' k)).mono (le_of_lt hc0)
        (hc k).2.le) hc0 hK hK'
  have h1 := W.isEndSystem.charge_sub_charge_eq_sum (Φ := W.toEnd) (R := r)
    QuaternionBundle.isConnection_zero hA (fun _ => QuaternionBundle.isConnection_zero) hB
    (fun _ _ _ _ => PiLp.ext (Fin.cases rfl fun _ => rfl))
    fun k t y ht => hAu k t y (hR.2.1.trans_lt ht)
  have h6 : ((F.imaginaryForms.diracOperator imaginarySymbol (fieldMulL T.volume _ hm +
      T.weightTerm imaginarySymbol hφ)).toLinearMap.index - (F.imaginaryForms.diracOperator
        imaginarySymbol (T.weightTerm imaginarySymbol hφ)).toLinearMap.index : ℝ) =
          ∑ k, ε k * m k := by
    rw [← Int.cast_sub, h5]
    exact Finset.sum_congr rfl fun k _ => congrArg (ε k * ·) (congrArg Int.cast (hKm k))
  have h7 : F.charge A - F.charge 0 = ∑ k, ε k * (N k).bundle.chernSimonsDifference 0
    ((N k).bundle.gaugeTransform (u k) 0) := h1
  simp only [hm', mul_left_comm _ (4 : ℝ), ← Finset.mul_sum, ← h7] at h6
  linarith

omit [I.Boundaryless] [T2Space M] in
/-- The linearised equation with a weight. -/
private theorem toForm_diracOperator_add {A : M → FormSpace} (hA : F.IsConnection A)
    (hA' : ∃ C, ∀ x, ‖A x‖ ≤ C) {φ : M → ℝ} (hφ : T.IsExponent φ)
    (hm : MemLp (fun x => imaginaryBracket (imaginaryPart (A x))) ∞ T.volume)
    {K : F.imaginaryForms.jets} {w : M → ImaginaryForm 4} (hK : F.imaginaryForms.IsJet K.1 w) :
    ∀ᵐ x ∂T.volume, toForm (F.imaginaryForms.diracOperator imaginarySymbol
        (fieldMulL T.volume _ hm + T.weightTerm imaginarySymbol hφ) K x) =
      F.deformation A (fun y => toForm (w y)) x +
        ∑ i, T.frameDeriv i φ x • valueSymbol ℍ[ℝ] i (toForm (w x)) := by
  have h1 : F.imaginaryForms.diracOperator imaginarySymbol (fieldMulL T.volume _ hm +
      T.weightTerm imaginarySymbol hφ) K = F.deformationOperator hA hA' K +
        T.weightTerm imaginarySymbol hφ (F.imaginaryForms.jetValue K) := by
    rw [MetricBundle.diracOperator_eq_add, QuaternionBundle.deformationOperator,
      MetricBundle.diracOperator_eq_add (B := fieldMulL T.volume _ _), add_assoc]
    rfl
  rw [h1]
  filter_upwards [F.toForm_deformationOperator hA hA' hK, hK.fst_ae_eq,
    T.coeFn_weightTerm imaginarySymbol hφ (F.imaginaryForms.jetValue K),
    Lp.coeFn_add (F.deformationOperator hA hA' K) (T.weightTerm imaginarySymbol hφ
      (F.imaginaryForms.jetValue K))] with x h1 h2 h3 h4
  rw [h4, Pi.add_apply, map_add, h1, h3, map_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, toForm_imaginarySymbol]
  exact congrArg (fun a => T.frameDeriv i φ x • valueSymbol ℍ[ℝ] i (toForm a)) h2

omit [I.Boundaryless] [T2Space M] in
/-- The linearised equation at the reference connection with a weight. -/
private theorem toForm_diracOperator_weightTerm {φ : M → ℝ} (hφ : T.IsExponent φ)
    {K : F.imaginaryForms.jets} {w : M → ImaginaryForm 4} (hK : F.imaginaryForms.IsJet K.1 w) :
    ∀ᵐ x ∂T.volume, toForm (F.imaginaryForms.diracOperator imaginarySymbol
        (T.weightTerm imaginarySymbol hφ) K x) = F.deformation 0 (fun y => toForm (w y)) x +
      ∑ i, T.frameDeriv i φ x • valueSymbol ℍ[ℝ] i (toForm (w x)) := by
  have hm : MemLp (fun x => imaginaryBracket (imaginaryPart ((0 : M → FormSpace) x))) ∞
      T.volume := by
    simp only [Pi.zero_apply, map_zero]
    exact memLp_top_of_bound aestronglyMeasurable_const 0 (ae_of_all _ fun _ => norm_zero.le)
  have h0 : fieldMulL T.volume _ hm = 0 := ContinuousLinearMap.ext fun g => Lp.ext <| by
    filter_upwards [coeFn_fieldMulL hm g, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h1 h2
    rw [h1]
    refine Eq.trans ?_ h2.symm
    simp
  have h1 := toForm_diracOperator_add QuaternionBundle.isConnection_zero ⟨0, by simp⟩ hφ hm hK
  rwa [h0, zero_add] at h1

variable {T' : MetricFrame I M 4} {F' : QuaternionBundle T'} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : M → FormSpace}

section Transport

variable (h : F'.IsBundleMap F (.refl M) U (fun _ => 1) b) (hT : T'.IsIdentification T (.refl M))
include h hT

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The linearised equations with a weight correspond at smooth forms. -/
private theorem deformation_variation {φ : M → ℝ} (hφ : IsSmoothFunction I φ)
    {w : M → ImaginaryForm 4} (hw : F.imaginaryForms.IsSmooth w) (x : M) :
    F'.deformation b (fun y => toForm (h.variation y (w y))) x +
        ∑ i, T'.frameDeriv i φ x • valueSymbol ℍ[ℝ] i (toForm (h.variation x (w x))) =
      formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (F.deformation 0 (fun y => toForm (w y)) x +
        ∑ i, T.frameDeriv i φ x • valueSymbol ℍ[ℝ] i (toForm (w x))) := by
  have h1 (a : FormSpace) : formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a =
      PropertyP.mapForm ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a := PiLp.ext fun j => formMap_one_apply ..
  have h2 (i : Fin 4) : T'.frameDeriv i φ x = T.frameDeriv i φ x :=
    hT.frameDeriv_comp trivial i (hφ.isDiffFunctionAt x)
  have h3 : F'.deformation b (fun y => toForm (h.variation y (w y))) x =
      formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (F.deformation 0 (fun y => toForm (w y)) x) := by
    have h4 := h.deformation_eq (A := 0) (a := fun y => toForm (w y)) (x := x)
      (fun _ _ => one_mem _) trivial (MetricBundle.isSmooth_zero.isDiffAt x)
      ((F.isConnection_toForm hw).1.isDiffAt x)
    simp only [InstantonKnot.valueTurn_one, Pi.zero_apply, map_zero, zero_add] at h4
    simp only [h.toForm_variation]
    exact h4
  rw [h3, map_add, map_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, h2, h.toForm_variation, valueSymbol_quaternion, h1, h1,
    PropertyP.deformationSymbol_mapForm]

omit [T2Space M] in
/-- **The linearised equations with a weight correspond.** -/
private theorem diracOperator_variation (hb : F'.IsConnection b) (hb' : ∃ C, ∀ x, ‖b x‖ ≤ C)
    {φ : M → ℝ} (hφ : T.IsExponent φ) (hφ' : T'.IsExponent φ)
    (hm : MemLp (fun x => imaginaryBracket (imaginaryPart (b x))) ∞ T'.volume)
    {K : F.imaginaryForms.jets} {K' : F'.imaginaryForms.jets} {w : M → ImaginaryForm 4}
    (hK : F.imaginaryForms.IsJet K.1 w)
    (hK' : F'.imaginaryForms.IsJet K'.1 fun x => h.variation x (w x)) :
    F'.imaginaryForms.diracOperator imaginarySymbol
        (fieldMulL T'.volume _ hm + T'.weightTerm imaginarySymbol hφ') K' =ᵐ[T'.volume]
      fun x => h.variation x (F.imaginaryForms.diracOperator imaginarySymbol
        (T.weightTerm imaginarySymbol hφ) K x) := by
  have hv {p : M → Prop} (hp : ∀ᵐ x ∂T.volume, p x) : ∀ᵐ x ∂T'.volume, p x := by
    rwa [hT.volume_eq]
  filter_upwards [hv (toForm_diracOperator_weightTerm hφ hK),
    toForm_diracOperator_add hb hb' hφ' hm hK'] with x h1 h2
  refine toForm.injective (h2.trans
    ((deformation_variation h hT hφ.contMDiff hK.isSmooth x).trans ?_))
  rw [← h1, h.toForm_variation]

/-- **The linearised equations with a weight have the same index.** -/
private theorem index_variation (hb : F'.IsConnection b) (hb' : ∃ C, ∀ x, ‖b x‖ ≤ C) {φ : M → ℝ}
    (hφ : T.IsExponent φ) (hφ' : T'.IsExponent φ)
    (hm : MemLp (fun x => imaginaryBracket (imaginaryPart (b x))) ∞ T'.volume)
    (hF : (F.imaginaryForms.diracOperator imaginarySymbol
      (T.weightTerm imaginarySymbol hφ)).IsFredholm) :
    (F'.imaginaryForms.diracOperator imaginarySymbol (fieldMulL T'.volume _ hm +
      T'.weightTerm imaginarySymbol hφ')).toLinearMap.index = (F.imaginaryForms.diracOperator
        imaginarySymbol (T.weightTerm imaginarySymbol hφ)).toLinearMap.index := by
  obtain ⟨e, he⟩ := h.exists_jetEquiv hT hb'
  obtain ⟨f, hf⟩ := h.exists_lpEquiv hT
  set D := F.imaginaryForms.diracOperator imaginarySymbol (T.weightTerm imaginarySymbol hφ)
  set D' := F'.imaginaryForms.diracOperator imaginarySymbol (fieldMulL T'.volume _ hm +
    T'.weightTerm imaginarySymbol hφ')
  have h1 (K : F.imaginaryForms.jets) : D' (e K) = f (D K) :=
    MetricBundle.jets_induction (P := fun K => D' (e K) = f (D K))
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun K w _ hK => Lp.ext
        ((diracOperator_variation h hT hb hb' hφ hφ' hm hK ((he K w).2 hK)).trans
          (hf (D K)).symm)) K
  refine Eq.trans ?_ (FloerAnalysis.isFredholm_equiv_comp hF e.symm f).2
  refine congrArg (fun D : F'.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume =>
    D.toLinearMap.index) (ContinuousLinearMap.ext fun K => ?_)
  exact (congrArg D' (e.apply_symm_apply K).symm).trans (h1 (e.symm K))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] hT in
open OrbifoldSpace in
/-- **On an end** the isomorphisms are a gauge transformation of the slice.  Then the reference
connections differ by it. -/
private theorem shift_map {N : SliceDatum J} {j : OpenPartialHomeomorph (ℝ × N.Slice) M}
    (hj : N.bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j)
    (hj' : N.bundle.toMetricBundle.cylinder.IsIdentification F'.toMetricBundle j)
    {u : N.Slice → ℍ[ℝ]} (hu : u ∈ N.bundle.gaugeGroup) {O : Set (ℝ × N.Slice)} (hO : IsOpen O)
    (hOj : O ⊆ j.source) (hOu : ∀ p ∈ O, ∀ q, (U (j p)).symm q = (u p.2)⁻¹ * q * u p.2)
    {p : ℝ × N.Slice} (hp : p ∈ O) : b (j p) = liftForm (N.bundle.gaugeTransform u 0 p.2) := by
  have hu' := QuaternionBundle.static_mem_gaugeGroup hu
  have h0 (p : ℝ × N.Slice) := QuaternionBundle.ne_zero_of_mem_gaugeGroup hu' p
  choose V hV using fun p => exists_forall_eq_mul_mul_inv (hu'.2 p)
  have hV' (p : ℝ × N.Slice) (q : ℍ[ℝ]) : (V p).symm q = (u p.2)⁻¹ * q * u p.2 :=
    (V p).symm_apply_eq.2 (by simp [hV, mul_assoc, h0 p])
  have m₁ := (QuaternionBundle.isBundleMap_of_isIdentification (F := F') (F' := N.bundle.cylinder)
    (hj'.restrOpen hO)).trans h
  have m₂ := (QuaternionBundle.isBundleMap_of_mem_gaugeGroup hu' hV').trans
    (QuaternionBundle.isBundleMap_of_isIdentification (F := F) (hj.restrOpen hO))
  simp only [OpenPartialHomeomorph.trans_refl, OpenPartialHomeomorph.refl_trans, Pi.zero_apply,
    map_zero, zero_add, add_zero] at m₁ m₂
  have hr {q : ℝ × N.Slice} (hq : q ∈ O)
      (hqr : lift q ∈ (regular : Set (Cover (𝓘(ℝ, ℝ).prod J) (ℝ × N.Slice)))) :
      b (j q) = N.bundle.cylinder.gaugeTransform (fun p => u p.2) 0 q := by
    have h1 := (m₁.eq_of_regular ⟨hOj hq, hq⟩ m₂ hqr fun p hp _ => ?_).2
    · exact Eq.trans (PiLp.ext fun i =>
        (formMap_one_apply (LinearIsometryEquiv.refl ℝ ℍ[ℝ]).symm (b (j q)) i).symm) h1
    · refine LinearIsometryEquiv.ext fun q => Eq.symm ((U (j p)).symm_apply_eq.1 ?_)
      exact (hOu p hp.2 _).trans (by simp [hV, mul_assoc, h0 p])
  have hp' : p ∈ j.source := hOj hp
  refine Eq.trans (MetricBundle.eq_of_regular (F := N.bundle.cylinder.forms) (f := b ∘ j)
    ((hj'.forms.isSmoothAt_comp_iff hp').2 (h.isSmoothAt_shift trivial))
    ((QuaternionBundle.isConnection_zero.gaugeTransform hu').1.isSmoothAt p) ?_)
    (QuaternionBundle.gaugeTransform_static hu (fun _ => rfl) p.1 p.2)
  filter_upwards [hO.mem_nhds hp] with q hq using hr hq

end Transport

/-- **Isomorphic bundles have the same index**, less four times the charge.  Far out the isomorphism
is a gauge transformation of the slices. -/
theorem QuaternionBundle.IsRelative.innerPart_eq_of_isBundleMap [Finite κ] {C : Set M}
    (h : F'.IsRelative F C) (hW : ∀ x, 0 < W.time x → x ∈ C)
    (hU : F'.IsBundleMap F (.refl M) U (fun _ => 1) b) {R : ℝ} {u : ∀ k, (N k).Slice → ℍ[ℝ]}
    (hu : ∀ k, u k ∈ (N k).bundle.gaugeGroup)
    (hUu : ∀ k (p : ℝ × (N k).Slice), R < ε k * p.1 → ∀ q,
      U ((W.endAt k).map p) q = (u k p.2)⁻¹ * q * u k p.2) {δ : ℝ}
    (hN : ∀ k, (N k).HasGap δ) : (h.ends W hW).innerPart δ = W.innerPart δ := by
  have hT := h.isIdentification_frame
  set W' := h.ends W hW with hW'
  have hu' (k : κ) := QuaternionBundle.inv_mem_gaugeGroup (hu k)
  -- the reference connections on the ends
  have hb₁ (k : κ) (t : ℝ) (y : (N k).Slice) (ht : max 0 R < ε k * t) :
      b ((W.endAt k).map (t, y)) = liftForm ((N k).bundle.gaugeTransform (u k)⁻¹ 0 y) := by
    refine shift_map hU (W.endAt k).isIdentification (h.isIdentification_endAt W hW k) (hu' k)
      (O := {p | max 0 R < ε k * p.1}) (isOpen_lt continuous_const (by fun_prop))
      (fun p hp => ((W.endAt k).mem_source_map p).2 ((le_max_left _ _).trans_lt hp))
      (fun p hp q => (U _).symm_apply_eq.2 ?_) (p := (t, y)) ht
    have h0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup (hu k) p.2
    simp [hUu k p ((le_max_right _ _).trans_lt hp), mul_assoc, h0]
  have hb : F'.IsConnection b :=
    ⟨MetricBundle.isSmooth_iff.2 fun x => hU.isSmoothAt_shift trivial, hU.re_eq_zero⟩
  have hb' : ∃ K, ∀ x, ‖b x‖ ≤ K := W'.isEndSystem.exists_norm_le_of_isConnection (Φ := W'.toEnd)
    hb (fun k => QuaternionBundle.isConnection_zero.gaugeTransform (hu' k)) hb₁
  have hφ := W.isEndSystem.isExponent_signedTime.const_mul δ
  have hφ' := W'.isEndSystem.isExponent_signedTime.const_mul δ
  have hφδ := W.isEndSystem.hasSlope_const_mul_signedTime δ
  have hφδ' := W'.isEndSystem.hasSlope_const_mul_signedTime δ
  obtain ⟨hm, -⟩ : ∃ hm : MemLp (fun x => imaginaryBracket (imaginaryPart (b x))) ∞ T'.volume,
    F'.deformationOperator hb hb' = F'.imaginaryForms.diracOperator imaginarySymbol
      (fieldMulL T'.volume _ hm) := ⟨_, rfl⟩
  have h1 : F'.charge b = F.charge 0 := by
    have h2 (x : M) : F'.chargeDensity b x = F.chargeDensity 0 x := by
      have h3 := hU.chargeDensity_eq (A := 0) (x := x) (fun _ _ => one_mem _) trivial
        (MetricBundle.isSmooth_zero.isDiffAt x)
      simp only [Pi.zero_apply, map_zero, zero_add] at h3
      exact h3
    simp only [QuaternionBundle.charge, h2, hT.volume_eq]
  rw [W.innerPart_eq hN hφ hφδ, W'.innerPart_eq_index_sub hN hφ' hφδ' hu' hb hb' hb₁ hm, h1]
  exact congrArg (fun a : ℤ => (a : ℝ) - 4 * F.charge 0)
    (index_variation hU hT hb hb' hφ hφ' hm (W.isFredholm_weightTerm hN hφ hφδ))

end FurtherProofs.Orbifold
