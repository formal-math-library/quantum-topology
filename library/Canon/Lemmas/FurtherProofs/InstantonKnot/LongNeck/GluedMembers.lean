/-
The limits and the dimension of solutions near glued ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OuterLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SolutionPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularVolume

/-!
# Solutions near glued ones

Two matched regular solutions on the halves of longer and longer necks are glued.  In the end the
solutions near the glued connections have the limits of these at the outer ends, and their dimension
is the sum of the dimensions.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.eventually_mem_solutions`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')}
  {P' : Perturbation F'} {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}
  (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
    (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
  {k k' : ℕ} (hW' : W'.IsRegularUpTo P' k) (hW'' : W''.IsRegularUpTo P'' k')
  {u : ∀ k, (K k).CriticalClass} {x : ∀ k, (N k).CriticalClass} {y : ∀ k, (N' k).CriticalClass}
  {a : L → FormSpace} {b : R → FormSpace}
  (ha : ((), a) ∈ P'.problem.solutions (W'.ofDimension P'.problem (Sum.rec u x) k))
  (hb : ((), b) ∈ P''.problem.solutions (W''.ofDimension P''.problem (Sum.rec u y) k'))
  (hab : W'.AreMatched W'' a b)
include h hW' hW'' ha hb hab

/-- **Solutions near glued solutions** have the same limits at the outer ends, and their dimension
is the sum of the dimensions. -/
theorem IsStretching.eventually_mem_solutions {A : ∀ i, M i → FormSpace}
    {v : ∀ i, (F i).imaginaryForms.jets} (hv : Tendsto (fun i => ‖v i‖) l (𝓝 0))
    (hA : ∀ᶠ i in l, (F i).theory.IsTranslate ((), (X i).glue a b) ((), v i) ((), A i) ∧
      (P i).problem.IsSolution ((), A i)) :
    ∀ᶠ i in l, ((), A i) ∈ (P i).problem.solutions
      ((W i).ofDimension (P i).problem (Sum.rec x y) (k + k' : ℕ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  have i₀ := l.nonempty_of_neBot.some
  obtain ⟨B₁, B₁', hB₁, hB₁', hBB₁⟩ := id hab
  obtain ⟨-, B, -, hBu, hB⟩ := QuaternionBundle.Ends.exists_isCritical_of_isSolution
    h.isCylindrical_left h.isCondition_left hW'.isMorse ha.1 ha.2.1 (.refl _) hB₁
  obtain ⟨-, B', -, hBu', hB'⟩ := QuaternionBundle.Ends.exists_isCritical_of_isSolution
    h.isCylindrical_right h.isCondition_right hW''.isMorse hb.1 hb.2.1 (.refl _) hB₁'
  have hxy : (fun k => ⟦outerLimits B B' k⟧) =
      (Sum.rec x y : ∀ k, (Sum.elim N N' k).CriticalClass) :=
    funext (Sum.rec (fun k => congrFun hBu (.inr k)) fun k => congrFun hBu' (.inr k))
  obtain ⟨C', hC'⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨C'', hC''⟩ := W''.isEndSystem.exists_isSobolevPiece_univ
  have hr := h.eventually_isRegularPoint ha.1 hb.1 hab hv (hA.mono fun i hi => ⟨hi.1, hi.2.isField⟩)
    (hW'.isRegularPoint le_rfl ⟨((), a), ha⟩) (hW''.isRegularPoint le_rfl ⟨((), b), hb⟩)
    (X i₀).isNeckTime_left.contMDiff.continuous.measurable
    (X i₀).isNeckTime_right.contMDiff.continuous.measurable (F'.imaginaryForms.isEmbedded hC')
    (F''.imaginaryForms.isEmbedded hC'')
  filter_upwards [hA, hr] with i ⟨⟨w, hw, hwA⟩, hi⟩ ⟨D, hD, hF, hd, _⟩
  refine ⟨hi, hxy ▸ (W i).near_subset _ ((h.hasOuterEnds i).mem_near (h.joinsEnds i) hB hB' ?_),
    D, hD, hF, hd⟩
  obtain ⟨c₁, hc₁⟩ := hi.isField.2
  obtain ⟨c₂, hc₂⟩ := (isField_glue (X i) (h.joinsEnds i).isIdentification_left
    (h.joinsEnds i).isIdentification_right ha.1.isField hb.1.isField).2
  have h1 : (fun p => A i p - (X i).glue a b p) = toForm.toContinuousLinearMap ∘ w := by
    rw [show A i = _ from congrArg Prod.snd hwA]
    exact add_sub_cancel_left _ _
  refine ⟨?_, c₁ + c₂, fun p => norm_sub_le_of_le (hc₁ p) (hc₂ p)⟩
  rw [h1]
  exact toForm.toContinuousLinearMap.comp_memLp' ((Lp.memLp _).ae_eq hw.fst_ae_eq)

end FurtherProofs.InstantonKnot.LongNeck
