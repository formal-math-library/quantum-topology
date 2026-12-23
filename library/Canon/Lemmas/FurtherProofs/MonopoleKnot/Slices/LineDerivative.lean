/-
The derivatives of a tame perturbation along near paths of pairs.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineOperator

/-!
# The derivatives of a tame perturbation along near paths

The derivative of a tame perturbation along a path of pairs on the cylinder acts on the
square-integrable pairs and on those of class `L²_1`.  Near a path which is constant far out these
operators are continuous in the difference of the paths, which is of class `L²_2`.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_continuousOn_lineOperator`: the operators.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory MonopoleFloer Filter
open EllipticFredholm (toCompletion)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Operators which are near each other on a dense set. -/
private theorem norm_sub_le_of_denseRange {A A' X Y Z : Type*} [AddCommGroup A'] [Module ℝ A']
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {i : A → X} (hi : DenseRange i) {j : Z →L[ℝ] Y}
    {p : A' →ₗ[ℝ] Z} {r r' : A → A'} {B B' : X →L[ℝ] Y} (hB : ∀ a, B (i a) = j (p (r a)))
    (hB' : ∀ a, B' (i a) = j (p (r' a))) {n : A → ℝ} {n' : A' → ℝ} {C : ℝ≥0} {C' ε : ℝ}
    (hε : 0 < ε) (h1 : ∀ a, n a ≤ C * ‖i a‖) (hn' : ∀ a, 0 ≤ n' a)
    (h2 : ∀ a, ‖j (p a)‖ ≤ C' * n' a)
    (h3 : ∀ a, n' (r a - r' a) ≤ ε / (|C'| * C + 1) * n a) : ‖B - B'‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun f => hi.induction_on
    (p := fun f => ‖(B - B') f‖ ≤ ε * ‖f‖) f (isClosed_le (by fun_prop) (by fun_prop)) fun a => ?_
  have h4 : (B - B') (i a) = j (p (r a - r' a)) := by
    rw [_root_.sub_apply, hB, hB', map_sub, map_sub]
  rw [h4]
  calc ‖j (p (r a - r' a))‖ ≤ |C'| * n' (r a - r' a) :=
        (h2 _).trans (mul_le_mul_of_nonneg_right (le_abs_self C') (hn' _))
    _ ≤ |C'| * (ε / (|C'| * C + 1) * (C * ‖i a‖)) := by
        gcongr
        exact (h3 a).trans (by gcongr; exact h1 a)
    _ = ε * ((|C'| * C) / (|C'| * C + 1) * ‖i a‖) := by ring
    _ ≤ ε * ‖i a‖ := by
        gcongr
        refine mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).2 ?_)
        linarith

private theorem mul_lt_of_lt_div {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b < δ / (a + 1)) :
    a * b < δ := by
  rw [lt_div_iff₀ (by positivity)] at h
  linarith

/-- Continuity of operators in terms of norms. -/
private theorem continuousOn_of_norm_sub_le {X Y Z : Type*} [SeminormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {B : X → Y →L[ℝ] Z} {S : Set X} (h : ∀ x ∈ S, ∀ ε > 0, ∃ δ > 0, ∀ x' ∈ S,
      ‖x - x'‖ < δ → ‖B x - B x'‖ ≤ ε) : ContinuousOn B S :=
  fun x hx => Metric.continuousWithinAt_iff.2 fun ε hε =>
    (h x hx (ε / 2) (half_pos hε)).imp fun δ hδ => ⟨hδ.1, fun x' hx' hd => by
      rw [dist_comm, dist_eq_norm] at hd ⊢
      exact (hδ.2 x' hx' hd).trans_lt (half_lt_self hε)⟩

namespace SliceDatum

open InstantonKnot InstantonKnot.MetricBundle

variable {D : SliceDatum} {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  (hq : IsTame D.isLocalFrameOn D.field q) {b : ℝ → MonopoleFloer.Field D.Slice}
  (hb : IsSmoothFamily b) {J J' : D.spinc.pairs.secondJets} {v v' : ℝ × D.Slice → PairSpace}

/-- A path near `b`. -/
private def nearPath (hJ : D.spinc.pairs.IsSecondJet J.1 v) : smoothPaths D.Slice :=
  (⟨b, hb⟩ : smoothPaths D.Slice) +
    (⟨(D.pathEquiv.symm v).2, isSmoothFamily_slices hJ.fst.isSmooth⟩ : smoothPaths D.Slice)

/-- The difference of near paths. -/
private theorem shiftPath_sub (hJ : D.spinc.pairs.IsSecondJet J.1 v)
    (hJ' : D.spinc.pairs.IsSecondJet J'.1 v') (n : ℤ) :
    (shiftPath n (nearPath hb hJ - nearPath hb hJ')).1 =
      fun t => (D.pathEquiv.symm (v - v')).2 (t + n) := by
  refine funext fun t => (add_sub_add_left_eq_sub _ _ _).trans ?_
  exact (congrFun (congrArg Prod.snd (map_sub D.pathLinear.symm v v')) (t + n)).symm

/-- The distances of near paths. -/
private theorem exists_pathNormNat_le (D : SliceDatum) {b : ℝ → MonopoleFloer.Field D.Slice}
    (hb : IsSmoothFamily b) : ∃ C : ℝ≥0, ∀ (J J' : D.spinc.pairs.secondJets)
      (v v' : ℝ × D.Slice → PairSpace) (hJ : D.spinc.pairs.IsSecondJet J.1 v)
      (hJ' : D.spinc.pairs.IsSecondJet J'.1 v') (n : ℤ),
        pathNormNat D.frame 2 (shiftPath n (nearPath hb hJ - nearPath hb hJ')).1 ≤
          C * ‖J - J'‖ := by
  refine (D.exists_pathNormNat_slices_le 2).elim fun C hC => ⟨C * 3, fun J J' v v' hJ hJ' n => ?_⟩
  have h1 := hJ.add (hJ'.smul (-1))
  simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h1
  refine (congrArg (pathNormNat D.frame 2) (shiftPath_sub hb hJ hJ' n)).trans_le ?_
  exact le_norm_of_le_eLpNorm_orderSize (J := J - J') h1 ((hC _ h1.fst.isSmooth n).trans
    (mul_le_mul' le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self)))

variable (h₁ : EventuallyConst b atTop) (h₂ : EventuallyConst b atBot)

/-- The operator `B` is the derivative of the perturbation `q` along a path near `b`. -/
private def IsNearDeriv (hJ : D.spinc.pairs.IsSecondJet J.1 v)
    (B : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume) :
    Prop :=
  ∀ w, B (D.spinc.pairs.jetValue (D.spinc.pairs.toJet (D.spinc.pairs.testJet w))) =
    D.spinc.targets.jetValue (D.pathJet (hq.isSmoothMap.lineDerivative (nearPath hb hJ)
      (D.slicePaths w)))

include h₁ h₂ in
/-- **Along near paths** the operators are near each other. -/
private theorem exists_norm_sub_le (hJ : D.spinc.pairs.IsSecondJet J.1 v) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (J' : D.spinc.pairs.secondJets) (v' : ℝ × D.Slice → PairSpace)
      (hJ' : D.spinc.pairs.IsSecondJet J'.1 v'), ‖J - J'‖ < δ → ∀ B B',
        IsNearDeriv hq hb hJ B → IsNearDeriv hq hb hJ' B' → ‖B - B'‖ ≤ ε := by
  refine D.exists_lineNorm_slicePaths_le_jetValue.elim fun C h1 => ?_
  refine D.exists_norm_jetValue_pathJet_le.elim fun C₀ h2 => ?_
  refine (exists_lineNorm_onLine_sub_le_of_near hq le_rfl (Nat.zero_le 2)
    (totallyBounded_range_shiftPath (b := ⟨b, hb⟩) h₁ h₂ (tendsto_pathNormNat_slices hJ))
    (show 0 < ε / (|C₀| * C + 1) by positivity)).elim fun δ hδ => ?_
  refine (exists_pathNormNat_le D hb).elim fun K hK => ?_
  refine ⟨δ / (K + 1), div_pos hδ.1 (by positivity), fun J' v' hJ' hd B B' hB hB' => ?_⟩
  have h3 := hδ.2 (nearPath hb hJ') fun n => (hK J J' v v' hJ hJ' n).trans_lt
    (mul_lt_of_lt_div K.coe_nonneg (norm_nonneg _) hd)
  exact norm_sub_le_of_denseRange (D.spinc.pairs.denseRange_jetValue.comp
    D.spinc.pairs.denseRange_toJet_testJet D.spinc.pairs.jetValue.continuous) hB hB' hε
      h1 (fun z => Real.sqrt_nonneg _) h2 fun w => h3 (D.slicePaths w)

include h₁ h₂ in
/-- The operators exist. -/
private theorem exists_isNearDeriv (J : D.spinc.pairs.secondJets) :
    ∃ B : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume,
      ∀ v (hJ : D.spinc.pairs.IsSecondJet J.1 v), IsNearDeriv hq hb hJ B ∧
        ∃ β : D.spinc.pairs.jets →L[ℝ] D.spinc.targets.jets,
          ∀ K, D.spinc.targets.jetValue (β K) = B (D.spinc.pairs.jetValue K) := by
  by_cases hJ : ∃ v, D.spinc.pairs.IsSecondJet J.1 v
  · refine hJ.elim fun v hJ => ?_
    refine (exists_lineOperator hq (z := nearPath hb hJ) (totallyBounded_range_shiftPath
      (b := ⟨b, hb⟩) h₁ h₂ (tendsto_pathNormNat_slices hJ))).elim fun B hB => ?_
    refine hB.elim fun β hβ => ⟨B, fun v' hJ' => ⟨fun w => ?_, β, hβ.1⟩⟩
    have h := hJ.fst.section_eq hJ'.fst
    subst h
    exact (hβ.1 _).symm.trans (congrArg _ (hβ.2 w))
  · exact ⟨0, fun v hv => (hJ ⟨v, hv⟩).elim⟩

include hq hb h₁ h₂ in
/-- **The derivatives of a tame perturbation** along paths near a path which is constant far out are
continuous in the difference of the paths. -/
theorem exists_continuousOn_lineOperator :
    ∃ B : D.spinc.pairs.secondJets → Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ]
        Lp PairSpace 2 D.metric.cylinder.volume,
      ContinuousOn B {J | ∃ v, D.spinc.pairs.IsSecondJet J.1 v} ∧
      ∀ (J : D.spinc.pairs.secondJets) v, D.spinc.pairs.IsSecondJet J.1 v →
        (∃ β : D.spinc.pairs.jets →L[ℝ] D.spinc.targets.jets,
          ∀ K, D.spinc.targets.jetValue (β K) = B J (D.spinc.pairs.jetValue K)) ∧
        ∀ w : D.spinc.pairs.testSections,
          B J (D.spinc.pairs.jetValue (D.spinc.pairs.toJet (D.spinc.pairs.testJet w)))
            =ᵐ[D.metric.cylinder.volume] D.pathEquiv (0, fun t => fieldDerivative q
              ![(D.pathEquiv.symm w.1).2 t] (b t + (D.pathEquiv.symm v).2 t)) := by
  choose B hB using exists_isNearDeriv hq hb h₁ h₂
  refine ⟨B, continuousOn_of_norm_sub_le fun J hJ ε hε => hJ.elim fun v hJ => ?_,
    fun J v hJ => ⟨(hB J v hJ).2, fun w => ?_⟩⟩
  · exact (exists_norm_sub_le hq hb h₁ h₂ hJ hε).imp fun δ hδ => ⟨hδ.1, fun J' hJ' hd =>
      hJ'.elim fun v' hJ' => hδ.2 J' v' hJ' hd _ _ (hB J v hJ).1 (hB J' v' hJ').1⟩
  · rw [(hB J v hJ).1 w]
    refine (D.isJet_pathJet _).fst_ae_eq.trans (ae_of_all _ fun x => ?_)
    exact congrArg (fun z => D.pathEquiv (0, z) x) (funext fun t =>
      hq.isSmoothMap.lineDerivative_apply _ _ t)

end SliceDatum

end FurtherProofs.MonopoleKnot
