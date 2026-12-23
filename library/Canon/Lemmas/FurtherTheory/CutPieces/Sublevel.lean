/-
A regular sublevel set of a closed oriented surface is a bordism.
-/
import Canon.Lemmas.Bordism.CoveringEuler
import Canon.Lemmas.Skein.FiniteGeneration.LevelCollarExists
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Skein.FiniteGeneration.SublevelBordism
import Canon.Lemmas.Surface.ConnectedSublevel

/-!
# Regular sublevel sets

## Main results

* `FurtherTheory.CutPieces.exists_bordism_sublevel`: the sublevel set `f ≤ 0` is a bordism from the
  empty manifold to the level `f = 0`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.CutPieces

/-- On a closed oriented surface the sublevel set `f ≤ 0` of a smooth function with zero as a
regular value is a bordism from the empty manifold to the level `f = 0`. -/
theorem exists_bordism_sublevel {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (o : Manifold.Orientation (𝓡 2) X) {f : X → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ (L : BordismB.ClosedOrientedManifold 1)
      (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) L),
      Nonempty (W.carrier ≃ₜ ↥{x | f x ≤ 0}) ∧ Nonempty (L.carrier ≃ₜ ↥{x | f x = 0}) := by
  obtain ⟨M, _, _, _, o', Φ, -⟩ := Manifold.exists_overHalfSpace (m := 2)
    finrank_euclideanSpace_fin o
  have : T2Space M := Φ.toHomeomorph.t2Space
  have : CompactSpace M := Φ.toHomeomorph.compactSpace
  have : BoundarylessManifold (𝓡∂ 2) M := ⟨fun y =>
    ((Φ.symm.isLocalDiffeomorph y).isInteriorPoint_iff (by simp)).2
      BoundarylessManifold.isInteriorPoint⟩
  let f' : M → ℝ := fun y => f (Φ.symm y)
  have hf' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f' := hf.comp Φ.symm.contMDiff
  have hreg' : ∀ y, f' y = 0 → mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f' y ≠ 0 := fun y hy =>
    Manifold.mfderiv_comp_ne_zero_of_isLocalDiffeomorphAt (by simp) (Φ.symm.isLocalDiffeomorph y)
      (hf.mdifferentiableAt (by simp)) (hreg _ hy)
  have hproper : ∀ a, IsCompact (f' ⁻¹' Iic a) := fun a =>
    (isClosed_Iic.preimage hf'.continuous).isCompact
  obtain ⟨D⟩ := Surface.nonempty_levelCollar o' hf' hproper hreg'
  obtain ⟨W, j, hj, hji, hjr⟩ := D.exists_bordism_preimage_Iic hf'.continuous (hproper 0)
  have hβc : Continuous fun y : D.L.carrier => D.β (0, y) :=
    continuous_iff_continuousAt.2 fun y =>
      (D.continuousAt_β (p := ((0 : ℝ), y)) (by simpa using D.δ_pos)).comp
        (continuousAt_const.prodMk continuousAt_id)
  have hβi : Injective fun y : D.L.carrier => D.β (0, y) := fun y y' h =>
    congrArg Prod.snd (D.injOn_β (x₁ := ((0 : ℝ), y)) (x₂ := ((0 : ℝ), y'))
      (by simpa using D.δ_pos) (by simpa using D.δ_pos) h)
  have hβr : range (fun y : D.L.carrier => D.β (0, y)) = {y | f' y = 0} := by
    ext y
    rw [mem_ofPred_eq, D.eq_iff_mem_image]
    exact ⟨fun ⟨y, hy⟩ => ⟨(0, y), rfl, hy⟩, fun ⟨⟨s, y⟩, hs, hy⟩ => ⟨y, by
      rw [← hy, show s = 0 from hs]⟩⟩
  refine ⟨D.L, W, ⟨?_⟩, ⟨?_⟩⟩
  · exact ((hj.continuous.isClosedEmbedding hji).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hjr)).trans (Φ.symm.toHomeomorph.subtype fun _ => Iff.rfl)
  · exact ((hβc.isClosedEmbedding hβi).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hβr)).trans (Φ.symm.toHomeomorph.subtype fun _ => Iff.rfl)

end FurtherTheory.CutPieces

end
