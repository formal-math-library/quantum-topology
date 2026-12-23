/-
Connections on joined marked bundles which do not depend on the time on the ends.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.PartMarked
import Canon.Lemmas.FurtherProofs.FoamMaps.StaticEnds

/-!
# Static connections on joined marked bundles

A marked bundle over a composite of two cobordisms which consists of marked bundles over these has
connections which are static on the ends.

## Main result

* `FurtherProofs.FoamMaps.Composite.IsJoined.exists_isAsymptotic_withForm`
-/

open scoped Manifold ContDiff
open Set InstantonWeb

namespace FurtherProofs.FoamMaps.Composite

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S U w S' U' w' S'' U'' w'' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {d : FloerData (𝓡 3) S'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₁ U₁ w₁}
  {Y : CylinderCobordism b.metric b.perturbation d.metric d.perturbation S₂ U₂ w₂}
  {Z : CylinderCobordism a.metric a.perturbation d.metric d.perturbation S₃ U₃ w₃}
  {h : Composite X Y Z} {c₁ : MarkedConnection X.atlas U₁ w₁} {β : MarkedConnection b.atlas U' w'}
  {c₂ : MarkedConnection Y.atlas U₂ w₂} {c : MarkedConnection Z.atlas U₃ w₃}
  {α : MarkedConnection a.atlas U w} {γ : MarkedConnection d.atlas U'' w''}

/-- **A joined marked bundle** has a connection which is static on the ends. -/
theorem IsJoined.exists_isAsymptotic_withForm (hc : h.IsJoined c₁ β c₂ c)
    (hα : IsMarkedPullBack c₁ α (Iio 0) X.left.index)
    (hγ : IsMarkedPullBack c₂ γ (Ioi 1) Y.right.index) :
    ∃ B, h.IsJoined c₁ β c₂ (c.withForm B) ∧ Z.left.IsAsymptotic (c.withForm B) α (Iic (-1)) ∧
      Z.right.IsAsymptotic (c.withForm B) γ (Ici 2) := by
  obtain ⟨B, h1, h2⟩ := Z.exists_isAsymptotic_withForm (c := c) (α := α) (β := γ)
    (by
      rw [show Z.left.index = fun i => h.index (.inl (X.left.index i)) from funext h.index_left]
      exact hc.isMarkedPart_early.isMarkedPullBack_comp (X.left.isPiece isOpen_Iio) hα)
    (by
      rw [show Z.right.index = fun i => h.index (.inr (.inl (Y.right.index i))) from
        funext h.index_right]
      exact hc.isMarkedPart_late.isMarkedPullBack_comp (Y.right.isPiece isOpen_Ioi) hγ)
  exact ⟨B, ⟨⟨hc.1.1, hc.1.2, hc.1.3⟩, ⟨hc.2.1, hc.2.2, hc.2.3⟩, hc.3, hc.4, hc.5⟩, h1, h2⟩

end FurtherProofs.FoamMaps.Composite
