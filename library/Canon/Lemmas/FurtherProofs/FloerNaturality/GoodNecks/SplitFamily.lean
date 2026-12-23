/-
The split paths of the paths of a diagram as a family of paths of the model.
-/
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.Stab.ModelData
import Canon.Lemmas.FloerAnalysis.TR.Genericity
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.SplitCoefficients

/-!
# The family of split paths

The paths of the data of a pointed diagram have split paths on the model of its stabilisation.
They are paths of one set of data of the model and depend continuously on the path, and the families
of paths in given directions of perturbation have smooth families of split paths, whose velocity is
linear in the direction.  Where the cut-off is one, the velocity is the product of that of the path
with zero.

## Main definitions

* `FurtherProofs.FloerNaturality.pathVelocity`: the velocity of a path in a direction.

## Main results

* `FurtherProofs.FloerNaturality.exists_splitFamily`: the family of split paths.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients SymmetricProductSpace
open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.TR

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram}

/-- The velocity of the path `J` in the direction `Z`. -/
def pathVelocity
    (J Z : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) :
    EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
  fun s x => (Z s x).comp (J s x) - (J s x).comp (Z s x)

/-- The derivative of the family in given directions at a point. -/
theorem hasDerivAt_directionFamily (A : NearlySymmetricData D) (J : A.PathsOf) {m : ℕ}
    (y : Fin m → A.DirectionOf) (a : EuclideanSpace ℝ (Fin m)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (x : SymmetricProductSpace D.Surface D.d) :
    HasDerivAt (fun r : ℝ => Scaling.modelMap ((A.directionFamily J y (r • a)).1 s x))
      (∑ i, a i • Scaling.modelMap (pathVelocity J.1 (y i).1 s x)) 0 := by
  have h := (A.directionFamily_spec J y).2.2.2.2.2.2 x (s, extChartAt 𝓘(ℝ, Fin D.d → ℂ) x x)
    ⟨hs, mem_extChartAt_target x⟩ a
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r =>
    (coefficients_self (A.directionFamily J y (r • a)).1 s x).symm)).congr_deriv
      (Finset.sum_congr rfl fun i _ => congrArg (a i • ·) ?_)
  exact congrArg₂ (fun K L : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) => K.comp L - L.comp K)
    (coefficients_self (y i).1 s x) (coefficients_self J.1 s x)

/-- Scaling by one does not change the velocity of a nearly symmetric path. -/
theorem fderiv_scaleToI_one (A : AnalyticData D) (J : A.PathsOf) (Z : A.DirectionOf) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (x : SymmetricProductSpace D.Surface D.d) :
    fderiv ℝ (Scaling.scaleToI 1) (Scaling.modelMap (J.1 s x))
        (Scaling.modelMap (pathVelocity J.1 Z.1 s x)) =
      Scaling.modelMap (pathVelocity J.1 Z.1 s x) := by
  set F := fun r : ℝ => A.directionFamily J (fun _ : Fin 1 => Z) (r • EuclideanSpace.single 0 1)
  have h1 : HasDerivAt (fun r => Scaling.modelMap ((F r).1 s x))
      (Scaling.modelMap (pathVelocity J.1 Z.1 s x)) 0 := by
    simpa using hasDerivAt_directionFamily A.toNearlySymmetricData J (fun _ : Fin 1 => Z)
      (EuclideanSpace.single 0 1) hs x
  have h0 : F 0 = J := (congrArg _ (zero_smul ℝ _)).trans (A.directionFamily_spec J _).2.2.1
  have h2 := (differentiableAt_scaleToI A.diagonal_subset A.metric_mul_I (F 0).2 hs
    (right_mem_Icc.2 zero_le_one) x).hasFDerivAt.comp_hasDerivAt 0 h1
  rw [h0] at h2
  have h3 : ∀ r, Scaling.scaleToI 1 (Scaling.modelMap ((F r).1 s x)) =
      Scaling.modelMap ((F r).1 s x) := fun r =>
    Scaling.scaleToI_one (J := Scaling.modelMap ((F r).1 s x))
      (ContinuousLinearMap.ext fun v => (F r).2.1.1 s hs x v)
      (isUnit_scaling A.diagonal_subset A.metric_mul_I (F r).2 hs (right_mem_Icc.2 zero_le_one) x).1
  exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun r => (h3 r).symm)).unique h1

variable (c : BoundaryCoordinates D.Surface 1)
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))

/-- Data of the model for which the split paths are paths, whatever the cut-off. -/
theorem exists_modelData_forall (A : AnalyticData D)
    (hAV : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ oldCore c) →
      x ∈ A.nearDiagonal) :
    ∃ A' : AnalyticData (modelDiagram D c hc hdis), ∀ χ : ModelSurface c → ℝ,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ → (∀ e, χ e ∈ Icc (0 : ℝ) 1) → (∀ e ∉ torusCore c, χ e = 0) →
      ∀ J, A.IsPath J → A'.IsPath
        (splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J) := by
  obtain ⟨A₀, -, -, hn, -⟩ := exists_modelData D c hc hdis A hAV
  obtain ⟨hfh, hfh'⟩ := contMDiffOn_oldPiece c
  have : CompactSpace (ModelSurface c) := (isOfType_modelSurface c D.isOfType).compactSpace
  obtain ⟨g', hg', hgf⟩ := exists_hermitianMetric_agreeing (oldPiece c) hfh hfh' A.metric
    A.metric_mul_I (isCompact_oldCore c hc) (oldCore_subset_source c)
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := A₀.isData
  refine ⟨{ A₀ with metric := g', isData := ⟨h1, h2, h3, h4, h5, h6, hg'⟩ },
    fun χ hχ hχI hχ0 J hJ => ?_⟩
  have h := isNearlySymmetricPathFor_splitPath (oldPiece c) (isOpen_torusBand c)
    (disjoint_oldPiece_torusBand c) hfh hfh' (isCompact_oldCore c hc) (oldCore_subset_source c)
    (isCompact_torusCore c hc) (torusCore_subset_band c hc) A.diagonal_subset hAV A.metric_mul_I hJ
    hχ hχI hχ0 hg' hgf
  rw [← modelNearDiagonal, ← hn] at h
  exact h

/-- **The split paths of the paths of a diagram as a family of paths of the model.** -/
theorem exists_splitFamily (A : AnalyticData D)
    (hAV : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ oldCore c) →
      x ∈ A.nearDiagonal) {χ : ModelSurface c → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ e ∉ torusCore c, χ e = 0) :
    ∃ (A' : AnalyticData (modelDiagram D c hc hdis))
      (hσ : ∀ J : A.PathsOf, A'.IsPath (splitPath (oldPiece c) (isOpen_torusBand c)
        (disjoint_oldPiece_torusBand c) χ J.1))
      (V : A.PathsOf → A.DirectionOf → EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
        (SymmetricProductSpace (ModelSurface c) (D.d + 1))),
      Continuous (fun J : A.PathsOf => (⟨_, hσ J⟩ : A'.PathsOf)) ∧
      (∀ (J : A.PathsOf) {m : ℕ} (y : Fin m → A.DirectionOf),
        ∃ U : Set (EuclideanSpace ℝ (Fin m)), IsOpen U ∧ 0 ∈ U ∧
        ∀ x₀ : SymmetricProductSpace (ModelSurface c) (D.d + 1), ContDiffOn ℝ ∞
          (fun b : EuclideanSpace ℝ (Fin m) × (ℝ × (Fin (D.d + 1) → ℂ)) =>
            coefficients (splitPath (oldPiece c) (isOpen_torusBand c)
              (disjoint_oldPiece_torusBand c) χ (A.directionFamily J y b.1).1) x₀ b.2)
          (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin (D.d + 1) → ℂ) x₀).target))) ∧
      (∀ (J : A.PathsOf) {m : ℕ} (y : Fin m → A.DirectionOf)
        (x₀ : SymmetricProductSpace (ModelSurface c) (D.d + 1)) (q : ℝ × (Fin (D.d + 1) → ℂ)),
        q ∈ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin (D.d + 1) → ℂ) x₀).target →
        ∀ a : EuclideanSpace ℝ (Fin m), HasDerivAt
          (fun r : ℝ => coefficients (splitPath (oldPiece c) (isOpen_torusBand c)
            (disjoint_oldPiece_torusBand c) χ (A.directionFamily J y (r • a)).1) x₀ q)
          (∑ i, a i • coefficients (V J (y i)) x₀ q) 0) ∧
      (∀ (J : A.PathsOf) (Z : A.DirectionOf) (s : ℝ), (∀ x, Z.1 s x = 0) → ∀ x, V J Z s x = 0) ∧
      ∀ (J : A.PathsOf) (Z : A.DirectionOf), ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ q ∈ (splitChart (d := D.d) (oldPiece c) (isOpen_torusBand c)
          (disjoint_oldPiece_torusBand c)).source, χ q.2 = 1 →
        ∀ (v : Fin D.d → ℂ) (τ : ℂ), V J Z s (splitChart (oldPiece c) (isOpen_torusBand c)
            (disjoint_oldPiece_torusBand c) q) (splitDeriv (oldPiece c) (isOpen_torusBand c)
              (disjoint_oldPiece_torusBand c) q (v, τ)) =
          splitDeriv (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) q
            ((Z.1 s q.1 (J.1 s q.1 v) : Fin D.d → ℂ) - J.1 s q.1 (Z.1 s q.1 v), 0) := by
  obtain ⟨A', hA'⟩ := exists_modelData_forall c hc hdis A hAV
  obtain ⟨hfh, hfh'⟩ := contMDiffOn_oldPiece c
  have hσ := fun J : A.PathsOf => hA' χ hχ hχI hχ0 J.1 J.2
  refine ⟨A', hσ, fun J Z => splitVelocity (oldPiece c) (isOpen_torusBand c)
    (disjoint_oldPiece_torusBand c) χ J.1 (pathVelocity J.1 Z.1), ?_, fun J m y =>
      ⟨A.directionDomain J y, (A.directionFamily_spec J y).1, (A.directionFamily_spec J y).2.1,
        fun x₀ => ?_⟩, fun J m y x₀ q hq a => ?_, fun J Z s hZ x => ?_,
      fun J Z s hs q hq hq1 v τ => ?_⟩
  · refine continuous_iff_continuousAt.2 fun J₀ => tendsto_subtype_rng.2 ?_
    exact tendsto_splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) hfh
      hfh' (isCompact_oldCore c hc) (oldCore_subset_source c) (isCompact_torusCore c hc)
      (torusCore_subset_band c hc) A.diagonal_subset hAV A.metric_mul_I hχ hχI hχ0 (fun J => J.2)
      J₀.2 continuous_subtype_val.continuousAt
  · exact contDiffOn_coefficients_splitPath (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c) hfh hfh' (isCompact_oldCore c hc) (oldCore_subset_source c)
      (isCompact_torusCore c hc) (torusCore_subset_band c hc) A.diagonal_subset hAV A.metric_mul_I
      hχ hχI hχ0 (F := fun b => (A.directionFamily J y b).1)
      (fun b _ => (A.directionFamily J y b).2) (A.directionFamily_spec J y).2.2.2.2.1 x₀
  · have h0 : A.directionFamily J y ((0 : ℝ) • a) = J := by
      rw [zero_smul, (A.directionFamily_spec J y).2.2.1]
    have h := hasDerivAt_coefficients_splitPath (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c) A.diagonal_subset A.metric_mul_I hχI
      (F := fun r => (A.directionFamily J y (r • a)).1) (A.directionFamily J y ((0 : ℝ) • a)).2 hq.1
      (hasDerivAt_directionFamily A.toNearlySymmetricData J y a hq.1) x₀ q.2
    simp only [h0] at h
    exact h
  · refine splitVelocity_eq_zero _ _ _ (fun x => ?_) x
    rw [pathVelocity, hZ, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, sub_zero]
  · refine (splitVelocity_splitChart _ _ _ hfh hfh' hq v τ).trans (congrArg _ (Prod.ext ?_ rfl))
    rw [hq1]
    exact ContinuousLinearMap.ext_iff.1 (fderiv_scaleToI_one A J Z hs q.1) v

end FurtherProofs.FloerNaturality
