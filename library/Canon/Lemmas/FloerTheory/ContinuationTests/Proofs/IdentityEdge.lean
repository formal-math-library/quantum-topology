/-
The continuation map from a generic path to itself is the identity.
-/
import Canon.Lemmas.FloerTheory.ContinuationTests.ConstantFamily
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.FloerTheory.Naturality.ContinuationGenusZero
import Canon.Lemmas.FloerTheory.Naturality.Proofs.ContinuationFamilies
import Canon.Lemmas.FloerAnalysis.GLUA.Proofs.EndsInputs
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Proofs.RegularCounts

/-!
# The identity as a continuation map

A regular path has no disc of index zero that moves, and the family that stays at it is regular.
So the identity is a continuation map from each generic path to itself: the step of functoriality
of continuation that is used for the trivial edges of the system.

## Main results

* `FloerTheory.ContinuationTests.constantInIndexZero_of_isMinusRegular`: no moving disc of index
  zero.
* `FloerTheory.ContinuationTests.isRegularStripFamily_const`: the family that stays is regular.
* `FloerTheory.ContinuationTests.isContinuationMap_id_of_mem_genericPaths`: the identity map.
-/

open scoped Manifold ContDiff ENNReal Polynomial
open Set Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FloerTheory.ContinuationTests

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

section Regular

variable [Fact (1 ≤ (3 : ℝ≥0∞))] (hd : 0 < D.genus + 1 - 1) {J : D.StructurePath}
  (hJ : (data D hd).IsPath J) (hr : (pointed D hd).IsMinusRegular 3 J)

include hJ hr in
/-- At a regular path the discs in the classes of index zero are constant. -/
theorem constantInIndexZero_of_isMinusRegular : ConstantInIndexZero D J := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  intro x y φ hμ u hu c c'
  by_contra hne
  have h1 := GLUA.one_le_index_of_transversality (D := pointed D hd)
    (AnalyticData.moduli_of_isMinusRegular (A := data D hd) hp hp'
      (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs (data D hd))) hJ hr)
    x.2 y.2 hu ⟨c, c', hne⟩ hμ
  omega

include hJ hr in
/-- The family that stays at a regular path is regular. -/
theorem isRegularStripFamily_const :
    IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) fun r _ => J r := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hjoin : Continuation.IsPathJoining (fun _ : ℝ => J) J J 1 :=
    ⟨fun _ => hJ.1, fun _ _ => rfl, fun _ _ => rfl, fun x₀ =>
      ((PathCoefficients.contDiffOn_coefficients hJ.1.2 x₀)).comp contDiff_snd.contDiffOn
        fun _ hb => hb.2⟩
  refine ⟨ContinuationEdge.isTransverseStripFamily (data D hd) hp hp' hjoin (fun _ => hJ)
    (D.isStraightJoining hd hjoin fun _ => hJ) ?_, fun x hx y hy φ hφ => ?_⟩
  · rintro a b φ u ⟨hfam, hw, hφ, hol⟩ ⟨z, z', hne⟩
    exact (data D hd).isRegularDisc_of_isMinusRegular hJ hr (x := a) (y := b) ⟨hw, hol⟩
      ⟨z, z', hne⟩
  · refine Set.Subsingleton.finite fun u hu v hv => ?_
    have key : ∀ w ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) (fun r _ => J r)
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y φ, ∀ c, w c = x := by
      rintro w ⟨hK, hW, hwφ, hsm, heq⟩ c
      exact (constantInIndexZero_of_isMinusRegular hd hJ hr ⟨x, hx⟩ ⟨y, hy⟩ φ hφ w
        ⟨hJ.1, hW, hwφ, hsm, heq⟩ c StripPath.bottomPoint).trans
          (hW.1 StripPath.bottomPoint rfl)
    exact ContinuousMap.ext fun c => (key u hu c).trans (key v hv c).symm

end Regular

variable {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **The identity is a continuation map from a generic path to itself.** -/
theorem isContinuationMap_id_of_mem_genericPaths {J : D.StructurePath}
    (hJ : J ∈ FloerAnalysis.GenericPaths D) :
    IsContinuationMap D univ f s J J LinearMap.id := by
  have hU : ∀ r ∈ Icc (0 : ℝ) 1, IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked
      D.nearDiagonal D.metric (J r) ∧ J r ∈ (univ : Set _) := fun r hr =>
    ⟨⟨D.exists_isNearlySymmetric.choose_spec.1, isNearlySymmetricPathFor_const hJ.1 hr⟩,
      mem_univ _⟩
  rcases Nat.eq_zero_or_pos D.genus with h0 | hg
  · have hd : D.genus + 1 - 1 = 0 := by omega
    refine isContinuationMap_id hJ.1.1 hU
      (ContinuationEdge.isRegularStripFamily_of_eq_zero hd _ _ _)
      (fun x y φ _ u _ c c' => ?_) f s
    have : Subsingleton D.SymProduct := ⟨fun p q => by
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective p
      obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective q
      exact congrArg _ (funext fun k => (Fin.cast hd k).elim0)⟩
    exact Subsingleton.elim _ _
  · have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    have hd : 0 < D.genus + 1 - 1 := by omega
    obtain ⟨hP, hreg⟩ := GenericPaths.isRegular_of_mem hd hJ
    exact isContinuationMap_id hP.1 hU (isRegularStripFamily_const hd hP hreg)
      (constantInIndexZero_of_isMinusRegular hd hP hreg) f s

end FloerTheory.ContinuationTests

end
