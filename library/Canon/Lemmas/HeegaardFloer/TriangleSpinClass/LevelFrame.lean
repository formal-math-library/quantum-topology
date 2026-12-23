/-
The frames of the levels of a cylinder in a four-manifold.
-/
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.SheetFrame
import Canon.Lemmas.NegativeDefiniteFilling.LoopSurgery.TubeFrame

/-!
# Frames of the levels of a cylinder

A frame of a three-manifold gives frames of its images in a four-manifold, and of the levels of the
images of its product with the interval.  Where the maps are regular these frames are continuous.

## Main results

* `FloerAnalysis.TriangleSpinClass.mfderiv_level`: the differential of a level.
* `FloerAnalysis.TriangleSpinClass.continuous_sheetFrame`: the frames of a three-manifold.
* `FloerAnalysis.TriangleSpinClass.continuousOn_sheetFrame`: the frames of the levels.
-/

open scoped Manifold ContDiff
open Set Function FloerAnalysis.SpinClass FloerTheory.NegativeDefinite

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {X M : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- The vectors of a frame are continuous. -/
theorem continuous_frameVectorLinear
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (y : ℝ × ℂ) :
    Continuous fun q : M => (⟨q, frameVectorLinear f q y⟩ : TangentBundle (𝓡 3) M) := by
  simp only [frameVectorLinear_apply]
  exact continuousOn_univ.1 (continuousOn_frameVector hf continuousOn_id continuousOn_const)

/-- The frames of a three-manifold in the four-manifold are continuous. -/
theorem continuous_sheetFrame (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    {j : M → X} (hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (y : ℝ × ℂ) :
    Continuous fun q => (⟨j q, sheetFrame f j q y⟩ : TangentBundle (𝓡∂ 4) X) :=
  (hj.continuous_tangentMap (by simp)).comp (continuous_frameVectorLinear hf y)

variable {c : M × unitInterval → X}

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ M] in
/-- The differential of a level of the cylinder. -/
theorem mfderiv_level {q : M} {t : unitInterval}
    (hc : MDifferentiableAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) c (q, t)) :
    mfderiv (𝓡 3) (𝓡∂ 4) (fun p => c (p, t)) q =
      (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) c (q, t)).comp
        (ContinuousLinearMap.inl ℝ (TangentSpace (𝓡 3) q) (TangentSpace (𝓡∂ 1) t)) := by
  rw [← mfderiv_prod_left]
  exact mfderiv_comp q hc (mdifferentiableAt_id.prodMk mdifferentiableAt_const)

/-- The frames of the levels are continuous. -/
theorem continuousOn_sheetFrame (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    {Q : Set (M × unitInterval)}
    (hc : ∀ a ∈ Q, ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) ∞ c a) (y : ℝ × ℂ) :
    ContinuousOn (fun a : M × unitInterval =>
      (⟨c (a.1, a.2), sheetFrame f (fun q => c (q, a.2)) a.1 y⟩ : TangentBundle (𝓡∂ 4) X)) Q := by
  -- the cylinder is smooth on an open set
  have hO : IsOpen {z | ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) 1 c z} :=
    isOpen_iff_mem_nhds.2 fun z hz => (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hz
  -- the vectors of the levels
  have hv : Continuous fun a : M × unitInterval =>
      (⟨(a.1, a.2), (frameVectorLinear f a.1 y, 0)⟩ :
        TangentBundle ((𝓡 3).prod (𝓡∂ 1)) (M × unitInterval)) := by
    have h2 : Continuous fun t : unitInterval => (⟨t, 0⟩ : TangentBundle (𝓡∂ 1) unitInterval) :=
      (Bundle.contMDiff_zeroSection (IB := 𝓡∂ 1) (n := 0) ℝ
        (TangentSpace (𝓡∂ 1) (M := unitInterval))).continuous
    exact (contMDiff_equivTangentBundleProd_symm (n := 0) (I := 𝓡 3) (I' := 𝓡∂ 1)
      (M := M) (M' := unitInterval)).continuous.comp
        (((continuous_frameVectorLinear hf y).comp continuous_fst).prodMk (h2.comp continuous_snd))
  refine fun a ha => ((continuousAt_tangentMap hO (fun _ h => h) (p := ⟨(a.1, a.2),
    (frameVectorLinear f a.1 y, 0)⟩) ((hc a ha).of_le (by simp))).comp_continuousWithinAt
      (f := fun a : M × unitInterval => (⟨(a.1, a.2), (frameVectorLinear f a.1 y, 0)⟩ :
        TangentBundle ((𝓡 3).prod (𝓡∂ 1)) (M × unitInterval)))
      hv.continuousWithinAt).congr_of_mem (fun b hb => ?_) ha
  exact congrArg (Bundle.TotalSpace.mk (c (b.1, b.2))) (DFunLike.congr_fun
    (mfderiv_level ((hc b hb).mdifferentiableAt (by simp))) (frameVectorLinear f b.1 y))

end FloerAnalysis.TriangleSpinClass

end
