/-
Level copies seen through a diffeomorphism.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LevelCopy

/-!
# Level copies seen through a diffeomorphism

## Main results

* `HandleCalculus.IsLevelCopy.comp_diffeomorph`
-/

open Set Filter Metric Topology Function Module
open scoped Manifold ContDiff Real
open Canon (ClosedOrientedManifold)

noncomputable section

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- A level copy seen through a diffeomorphism preserving orientation is a level copy. -/
theorem IsLevelCopy.comp_diffeomorph {N : Cerf.Node M} {o : Manifold.Orientation (𝓡 4) M}
    {Y Y' : ClosedOrientedManifold 3} {j : Y'.carrier → M} (h : IsLevelCopy N o Y' j)
    (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.carrier)
    (hφ : (Manifold.Orientation.ofOther Y.orientation).Preserves
      (Manifold.Orientation.ofOther Y'.orientation) φ) :
    IsLevelCopy N o Y (j ∘ φ) := by
  obtain ⟨hj, hemb, hran, hinj, hrk, hor⟩ := h
  have hd : ∀ y v, mfderiv (𝓡 3) (𝓡 4) (j ∘ φ) y v =
      mfderiv (𝓡 3) (𝓡 4) j (φ y) (mfderiv (𝓡 3) (𝓡 3) φ y v) := fun y v => by
    rw [mfderiv_comp y (hj.mdifferentiableAt (by simp)) (φ.contMDiff.mdifferentiableAt (by simp))]
    rfl
  refine ⟨hj.comp φ.contMDiff, hemb.comp φ.toHomeomorph.isEmbedding,
    (φ.toEquiv.surjective.range_comp j).trans hran,
    fun y a a' e' => ?_, hrk, fun y b c hc0 hcs => ?_⟩
  · rw [hd, hd] at e'
    exact (φ.mfderivToContinuousLinearEquiv (by simp) y).injective (hinj (φ y) e')
  obtain ⟨A, hA, hAo⟩ := hφ y
  let A' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
  let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) := b
  have key := hor (φ y) ((b₀.map A').reindex (finCongr A'.finrank_eq)) c hc0 fun i =>
    (hcs i).trans ((hd y (b i)).trans (congrArg (mfderiv (𝓡 3) (𝓡 4) j (φ y))
      ((hA (b i)).symm.trans (by simp [b₀, A']; rfl))))
  refine Iff.trans ?_ key
  let ro : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    (Manifold.Orientation.ofOther Y.orientation).toFun y
  have hAo' : _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A'.finrank_eq)
      (_root_.Orientation.map _ A' ro) =
      (Manifold.Orientation.ofOther Y'.orientation).toFun (φ y) := hAo
  have hb : ((b₀.map A').reindex (finCongr A'.finrank_eq)).orientation =
      _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A'.finrank_eq)
        (_root_.Orientation.map _ A' b₀.orientation) := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex]
  show b₀.orientation = ro ↔ _
  constructor
  · intro he
    exact hb.trans (he ▸ hAo')
  · intro he
    exact (_root_.Orientation.map _ A').injective
      ((_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A'.finrank_eq)).injective
        ((hb.symm.trans he).trans hAo'.symm))

end HandleCalculus

end
