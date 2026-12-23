/-
Positive frames of a four-manifold along maps of contractible spaces and along its boundary.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Lift
import Canon.Lemmas.Manifold.FrameBundleTransport
import Canon.Lemmas.NegativeDefiniteFilling.Domain.TubeReading
import Canon.Lemmas.Topology.VectorBundleSum

/-!
# Positive frames along a map

Along a map of a compact contractible space an oriented four-manifold has a positive frame.

## Main results

* `FurtherNotions.QuadraticCorrection.exists_isTubeReading`: the frame.
-/

open Set Module
open FloerAnalysis FloerAnalysis.LoopSurgery Manifold
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherNotions.QuadraticCorrection

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {Z : Type*} [TopologicalSpace Z]

/-- The combinations of the vectors of a frame. -/
def frameRead (q : OrientedFrameBundle oX) : TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) q.1.1 :=
  ∑ i : Fin 4, (LinearMap.toContinuousLinearMap (tubeBasis.coord i)).smulRight
    (q.vec (finCongr finrank_euclideanSpace_fin.symm i))

theorem frameRead_apply (q : OrientedFrameBundle oX) (v : TubeVector) :
    frameRead q v = ∑ i : Fin 4, tubeBasis.repr v i •
      q.vec (finCongr finrank_euclideanSpace_fin.symm i) := by
  simp [frameRead]

/-- A continuous family of positive frames reads tangent vectors. -/
theorem isTubeReading_frameRead (Δ : C(Z, OrientedFrameBundle oX)) :
    IsTubeReading oX (fun z => (Δ z).1.1) fun z => frameRead (Δ z) := by
  have hb : ∀ z, ∃ b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) (Δ z).1.1),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun (Δ z).1.1 ∧
        ∀ i, frameRead (Δ z) (tubeBasis i) = b i := fun z => by
    obtain ⟨b, hb, hv⟩ := (Δ z).2
    refine ⟨b.reindex (finCongr finrank_euclideanSpace_fin), ?_, fun i => ?_⟩
    · rw [← hb]
      congr 1
      ext i
      simp
    · rw [frameRead_apply, Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm]) (by simp),
        Basis.repr_self, Finsupp.single_eq_same, one_smul, Basis.reindex_apply]
      exact congrArg (fun t : TangentBundle (𝓡∂ 4) X => (t.2 : EuclideanSpace ℝ (Fin 4)))
        (hv (finCongr finrank_euclideanSpace_fin.symm i))
  refine ⟨?_, fun z => ?_, fun z B hB => ?_⟩
  · simp only [frameRead_apply]
    refine Bundle.continuous_totalSpace_sum_smul Finset.univ ?_ (fun i _ => ?_) fun i _ => ?_
    · exact continuous_fst.comp (continuous_subtype_val.comp (Δ.continuous.comp continuous_fst))
    · exact (LinearMap.continuous_of_finiteDimensional (tubeBasis.coord i)).comp continuous_snd
    · have h1 : Continuous fun p : Z × TubeVector =>
          (Δ p.1).1.2 (finCongr finrank_euclideanSpace_fin.symm i) :=
        (continuous_apply _).comp (continuous_snd.comp
          (continuous_subtype_val.comp (Δ.continuous.comp continuous_fst)))
      exact h1.congr fun p => (OrientedFrameBundle.totalSpaceMk_vec _ _).symm
  · obtain ⟨b, -, hb⟩ := hb z
    have e : (frameRead (Δ z)).toLinearMap = (tubeBasis.equiv b (Equiv.refl _)).toLinearMap :=
      tubeBasis.ext fun i => by simpa using hb i
    exact (congrArg (fun L : TubeVector →ₗ[ℝ] _ => Function.Bijective L) e).mpr
      (tubeBasis.equiv b (Equiv.refl _)).bijective
  · obtain ⟨b, hbo, hb⟩ := hb z
    rw [Basis.eq_of_apply_eq (b₁ := B) (b₂ := b) fun i => (hB i).trans (hb i), hbo]

/-- **Along a map of a compact contractible space there is a positive frame.** -/
theorem exists_isTubeReading (oX : Manifold.Orientation (𝓡∂ 4) X) [CompactSpace Z] [T2Space Z]
    [ContractibleSpace Z] {f : Z → X} (hf : Continuous f) :
    ∃ A : ∀ z, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (f z), IsTubeReading oX f A := by
  obtain ⟨z₀, ⟨H⟩⟩ := id_nullhomotopic Z
  obtain ⟨q, hq⟩ := OrientedFrameBundle.exists_proj_eq oX (by simp) (f z₀)
  obtain ⟨K, -, hK⟩ := HandleCalculus.exists_lift_homotopy_of_compactSpace
    (OrientedFrameBundle.exists_isOpen_transport oX)
    ⟨fun p : Z × I => f (H.symm (p.2, p.1)), by fun_prop⟩ (ContinuousMap.const Z q)
    fun z => hq.trans (congrArg f (H.symm.apply_zero z).symm)
  have e : (fun z => (K (z, 1)).1.1) = f := funext fun z =>
    (hK (z, 1)).trans (congrArg f (H.symm.apply_one z))
  have h := isTubeReading_frameRead (K.comp ⟨fun z => (z, 1), by fun_prop⟩)
  exact e ▸ ⟨_, h⟩

end FurtherNotions.QuadraticCorrection

end
