/-
The derivative of a tame perturbation along a path of pairs as an operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.TestOperator
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SpinorBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Derivative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineDerivative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineJets

/-!
# The derivative of a tame perturbation on the cylinder

Along a path of pairs whose translates are precompact, the derivative of a tame perturbation acts on
the square-integrable pairs on the cylinder, and on the pairs of class `L²_1`.  If two paths tend to
each other, then the two operators differ by a compact operator on the pairs of class `L²_1`.

## Main definition

* `FurtherProofs.MonopoleKnot.IsSmoothMap.lineDerivative`: the derivative of a smooth map of pairs
  along a path.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.tendsto_pathNormNat_slices`: pairs of class `L²_2` tend
  to zero.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_lineOperator`: the operators.
* `FurtherProofs.MonopoleKnot.SliceDatum.isCompactOperator_lineOperator_sub`: the difference of
  two operators.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory MonopoleFloer Filter
open EllipticFredholm (toCompletion)

noncomputable section

namespace FurtherProofs

namespace InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {w : M → V}

/-- Bounds by a norm in square mean. -/
theorem le_norm_jetValue_of_le_eLpNorm_orderSize {J : F.jets} (hJ : F.IsJet J.1 w) {C : ℝ≥0} {r : ℝ}
    (h : ENNReal.ofReal r ≤ C * eLpNorm (F.orderSize 0 w) 2 T.volume) :
    r ≤ C * ‖F.jetValue J‖ := by
  have h1 : ‖J.1.fst‖ₑ = eLpNorm (F.orderSize 0 w) 2 T.volume := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hJ.fst_ae_eq]
    exact eLpNorm_congr_enorm_ae (ae_of_all _ fun x => rfl)
  rw [← h1, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- Bounds by a norm of class `L²_1`. -/
theorem le_norm_jets_of_le_eLpNorm_orderSize {J : F.jets} (hJ : F.IsJet J.1 w) {C : ℝ≥0} {r : ℝ}
    (h : ENNReal.ofReal r ≤ C * eLpNorm (F.orderSize 1 w) 2 T.volume) :
    r ≤ C * 2 * ‖J‖ := by
  have h1 := h.trans (mul_le_mul' le_rfl hJ.eLpNorm_orderSize_le)
  have h2 : C * (2 * ENNReal.ofReal ‖J.1‖) = ENNReal.ofReal (C * 2 * ‖J.1‖) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
    simp
  rw [← ofReal_norm, h2] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-- Sections of class `L²_2` are near smooth sections with compact support. -/
theorem exists_isSecondJet_sub [BoundarylessManifold I M] [T2Space M] {J : F.secondJets}
    (hJ : F.IsSecondJet J.1 w) {ε : ℝ} (hε : 0 < ε) : ∃ (v : F.testSections) (K : F.secondJets),
      F.IsSecondJet K.1 (fun x => w x - v.1 x) ∧ ‖K‖ < ε := by
  obtain ⟨v, hv⟩ := F.denseRange_testJet.exists_dist_lt J hε
  refine ⟨v, J - F.testJet v, ?_, by rwa [← dist_eq_norm]⟩
  have h := hJ.add ((isSecondJet_testJet v).smul (-1))
  simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h
  exact h

end InstantonKnot.MetricBundle

namespace MonopoleKnot

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

private theorem onLine_apply (hq : IsSmoothMap q) (z : smoothPaths Y) (w : linePaths Y) (t : ℝ) :
    (hq.onLine z ![w] 0).1 t = fieldDerivative q ![w.1 t] (z.1 t) := by
  have h : (fun i => ((![w] : Fin 1 → linePaths Y) i).1 t) = ![w.1 t] :=
    funext fun i => by fin_cases i; rfl
  refine (congrArg _ (fieldDerivative_zero_direction (z.1 t))).trans ((sub_zero _).trans ?_)
  exact congrArg₂ (fieldDerivative q) h (add_zero _)

/-- The derivative of a smooth map of pairs along a path. -/
def IsSmoothMap.lineDerivative (hq : IsSmoothMap q) (z : smoothPaths Y) :
    linePaths Y →ₗ[ℝ] linePaths Y where
  toFun w := hq.onLine z ![w] 0
  map_add' w v := Subtype.ext <| funext fun t => by
    refine (onLine_apply hq z _ t).trans ((hq.fieldDerivative_add (isSmoothField_slice z.2 t)
      (isSmoothField_slice w.2.1 t) (isSmoothField_slice v.2.1 t)).trans ?_)
    exact congrArg₂ (· + ·) (onLine_apply hq z w t).symm (onLine_apply hq z v t).symm
  map_smul' c w := Subtype.ext <| funext fun t => by
    refine (onLine_apply hq z _ t).trans ((hq.fieldDerivative_smul (isSmoothField_slice z.2 t)
      (isSmoothField_slice w.2.1 t) c).trans ?_)
    exact congrArg (c • ·) (onLine_apply hq z w t).symm

theorem IsSmoothMap.lineDerivative_apply (hq : IsSmoothMap q) (z : smoothPaths Y) (w : linePaths Y)
    (t : ℝ) : (hq.lineDerivative z w).1 t = fieldDerivative q ![w.1 t] (z.1 t) :=
  onLine_apply hq z w t

end

namespace SliceDatum

open InstantonKnot InstantonKnot.MetricBundle

private theorem le_mul_of_chain {a b c n C K L : ℝ} (h₁ : a ≤ C * b) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (h₂ : b ≤ K * c) (h₃ : c ≤ L * n) : a ≤ |C| * (K * L) * n :=
  calc a ≤ |C| * b := h₁.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hb)
    _ ≤ |C| * (K * (L * n)) := by gcongr; exact h₂.trans (by gcongr)
    _ = _ := by ring

private theorem sub_apply_eq {A X Y Z : Type*} [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {B B' : X →L[ℝ] Y} {j : Z →L[ℝ] Y} {P : A →ₗ[ℝ] Z}
    {x : X} {a a' : A} (h : B x = j (P a)) (h' : B' x = j (P a')) :
    (B - B') x = j (P (a - a')) := by
  rw [_root_.sub_apply, h, h', map_sub, map_sub]

variable (D : SliceDatum) {p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {z z' : smoothPaths D.Slice}

/-- The norms in square mean of the slices. -/
theorem exists_lineNorm_slicePaths_le_jetValue : ∃ C : ℝ≥0, ∀ w : D.spinc.pairs.testSections,
    lineNorm D.frame 0 (D.slicePaths w).1 ≤
      C * ‖D.spinc.pairs.jetValue (D.spinc.pairs.toJet (D.spinc.pairs.testJet w))‖ :=
  (D.exists_lineNorm_slicePaths_le 0).imp fun _ hC w =>
    le_norm_jetValue_of_le_eLpNorm_orderSize (isSecondJet_testJet w).fst (hC w)

/-- The norms of class `L²_1` of the slices. -/
theorem exists_lineNorm_slicePaths_le_toJet : ∃ C : ℝ≥0, ∀ w : D.spinc.pairs.testSections,
    lineNorm D.frame 1 (D.slicePaths w).1 ≤
      C * ‖D.spinc.pairs.toJet (D.spinc.pairs.testJet w)‖ :=
  (D.exists_lineNorm_slicePaths_le 1).elim fun C hC => ⟨C * 2, fun w =>
    le_norm_jets_of_le_eLpNorm_orderSize (isSecondJet_testJet w).fst (hC w)⟩

variable {D} in
/-- **The slices of a pair of class `L²_2`** tend to zero. -/
theorem tendsto_pathNormNat_slices {J : D.spinc.pairs.secondJets} {v : ℝ × D.Slice → PairSpace}
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) : Tendsto (fun n : ℤ => pathNormNat D.frame 2
      (shiftPath n ⟨_, isSmoothFamily_slices hJ.fst.isSmooth⟩).1) cofinite (𝓝 0) := by
  refine (D.exists_pathNormNat_slices_le 2).elim fun C hC => ?_
  have h1 {J : D.spinc.pairs.secondJets} {v : ℝ × D.Slice → PairSpace}
      (hJ : D.spinc.pairs.IsSecondJet J.1 v) (n : ℤ) : pathNormNat D.frame 2
        (fun t => (D.pathEquiv.symm v).2 (t + n)) ≤ C * 3 * ‖J‖ :=
    le_norm_of_le_eLpNorm_orderSize hJ ((hC v hJ.fst.isSmooth n).trans
      (mul_le_mul' le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self)))
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (Real.sqrt_nonneg _),
    fun ε hε => ?_⟩
  refine (exists_isSecondJet_sub hJ (show 0 < ε / (C * 3 + 1) by positivity)).elim
    fun w hw => hw.elim fun K hK => ?_
  refine (D.slicePaths w).2.2.elim fun N hN => ?_
  have h2 : {n : ℤ | |n| < N + 2}.Finite :=
    (finite_Ioo (-(N + 2 : ℤ)) (N + 2)).subset fun n hn => abs_lt.1 hn
  refine h2.eventually_cofinite_notMem.mono fun n hn => ?_
  have h3 : shiftPath n ⟨_, isSmoothFamily_slices hJ.fst.isSmooth⟩ =
      shiftPath n ⟨_, isSmoothFamily_slices hK.1.fst.isSmooth⟩ + unitPiece n (D.slicePaths w) := by
    refine Subtype.ext (funext fun t => congrFun (congrArg Prod.snd (?_ :
      D.pathLinear.symm v = D.pathLinear.symm (fun x => v x - w.1 x) + D.pathLinear.symm w.1))
        (t + n))
    rw [← map_add]
    exact congrArg D.pathLinear.symm (sub_add_cancel v w.1).symm
  have h4 : pathNormNat D.frame 2 (unitPiece n (D.slicePaths w)).1 = 0 :=
    pathNormNat_eq_zero D.isLocalFrameOn 2 fun t ht => hN (t + n) (by
      have h5 : ((N + 2 : ℤ) : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]
        exact Int.cast_le.2 (not_lt.1 hn)
      push_cast at h5
      have h6 := abs_sub_abs_le_abs_sub (n : ℝ) (-t)
      rw [abs_neg, sub_neg_eq_add, add_comm] at h6
      linarith)
  rw [h3]
  refine (pathNormNat_add_le D.isLocalFrameOn 2 (shiftPath n _).2 (unitPiece n _).2).trans_lt ?_
  rw [h4, add_zero]
  have h5 := (lt_div_iff₀ (by positivity)).1 hK.2
  refine (h1 hK.1 n).trans_lt ?_
  nlinarith [norm_nonneg K]

variable {D} (hp : IsTame D.isLocalFrameOn D.field p)

/-- **The derivative of a tame perturbation** along a path whose translates are precompact. -/
theorem exists_lineOperator (hz : TotallyBounded (toCompletion (pathSeminorm D.isLocalFrameOn 2) ''
      range fun n : ℤ => shiftPath n z)) :
    ∃ (B : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume)
      (β : D.spinc.pairs.jets →L[ℝ] D.spinc.targets.jets),
      (∀ J, D.spinc.targets.jetValue (β J) = B (D.spinc.pairs.jetValue J)) ∧
        ∀ w : D.spinc.pairs.testSections, β (D.spinc.pairs.toJet (D.spinc.pairs.testJet w)) =
          D.pathJet (hp.isSmoothMap.lineDerivative z (D.slicePaths w)) := by
  refine D.exists_lineNorm_slicePaths_le_jetValue.elim fun C h1 => ?_
  refine D.exists_lineNorm_slicePaths_le_toJet.elim fun C' h1' => ?_
  refine D.exists_norm_jetValue_pathJet_le.elim fun C₀ h2 => ?_
  refine (D.exists_norm_pathJet_le le_rfl).elim fun C₁ h3 => ?_
  refine (exists_lineNorm_onLine_le hp le_rfl (Nat.zero_le 2) hz).elim fun K₀ h4 => ?_
  refine (exists_lineNorm_onLine_le hp le_rfl one_le_two hz).elim fun K₁ h5 => ?_
  refine exists_operator (D.pathJet ∘ₗ hp.isSmoothMap.lineDerivative z ∘ₗ D.slicePaths)
    (C := max (|C₀| * (K₀ * C)) (|C₁| * (K₁ * C'))) (fun w => ?_) fun w => ?_
  · exact (le_mul_of_chain (h2 _) (Real.sqrt_nonneg _) h4.1 (h4.2 _) (h1 w)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (le_mul_of_chain (h3 _) (Real.sqrt_nonneg _) h5.1 (h5.2 _) (h1' w)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- **The derivatives along two paths which tend to each other** differ by a compact operator on the
pairs of class `L²_1`. -/
theorem isCompactOperator_lineOperator_sub
    (hz : TotallyBounded (toCompletion (pathSeminorm D.isLocalFrameOn 2) ''
      range fun n : ℤ => shiftPath n z))
    (hz' : TotallyBounded (toCompletion (pathSeminorm D.isLocalFrameOn 2) ''
      range fun n : ℤ => shiftPath n z'))
    (h : Tendsto (fun n : ℤ => pathNormNat D.frame 2 (shiftPath n (z - z')).1) cofinite (𝓝 0))
    {B B' : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (hB : ∀ w, B (D.spinc.pairs.jetValue (D.spinc.pairs.toJet (D.spinc.pairs.testJet w))) =
      D.spinc.targets.jetValue (D.pathJet (hp.isSmoothMap.lineDerivative z (D.slicePaths w))))
    (hB' : ∀ w, B' (D.spinc.pairs.jetValue (D.spinc.pairs.toJet (D.spinc.pairs.testJet w))) =
      D.spinc.targets.jetValue (D.pathJet (hp.isSmoothMap.lineDerivative z' (D.slicePaths w)))) :
    IsCompactOperator ((B - B') ∘L D.spinc.pairs.jetValue) := by
  refine D.metric.exists_isEndSystem_cylinder.elim fun τ hτ => ?_
  refine isCompactOperator_of_testSections D.spinc.pairs hτ.contMDiff hτ.isCompact_le
    fun ε hε => ?_
  refine D.exists_lineNorm_slicePaths_le_jetValue.elim fun C h1 => ?_
  refine D.exists_norm_jetValue_pathJet_le.elim fun C₀ h2 => ?_
  refine (exists_lineNorm_onLine_sub_le hp le_rfl (Nat.zero_le 2) hz hz' h
    (show 0 < ε / (|C₀| * C + 1) by positivity)).elim fun N hN => ?_
  refine ((isCompact_closedBall (0 : ℝ) N).prod isCompact_univ |>.bddAbove_image
    hτ.contMDiff.continuous.continuousOn).elim fun R hR => ⟨R, fun w hw => ?_⟩
  have h3 := hN (D.slicePaths w) fun t ht => (slices_congr (v := w.1) (v' := 0) fun y =>
    hw (t, y) (hR ⟨(t, y), ⟨by simpa using ht, mem_univ y⟩, rfl⟩)).trans
      (congrFun (congrArg Prod.snd (map_zero D.pathLinear.symm)) t)
  refine (congrArg norm (sub_apply_eq (hB w) (hB' w))).trans_le ((le_mul_of_chain (h2 _)
    (Real.sqrt_nonneg _) (by positivity) h3 (h1 w)).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg C₀, C.coe_nonneg]

end SliceDatum

end MonopoleKnot

end FurtherProofs
