/-
The vacua at three points with a small representation at one of them.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.GenusZero.ThreePoint
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallFusionLabel

/-!
# The fusion with the small representations

The entries of the small fusion matrices are the dimensions of the spaces of vacua at three points
of a surface of genus zero, with a minuscule representation or that of the highest short root at one
of them.

## Main results

* `LevelVacua.LevelData.exists_finrank_eq_smallFusion`
-/

noncomputable section

open FarTopology.ConformalBlocks QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua.LevelData

/-- **The fusion with the small representations.** -/
theorem exists_finrank_eq_smallFusion (D : LevelData) {C : CartanDatum D.index} (hC : C.IsSimple)
    (hA : ∀ i j, D.datum.gen.A i j = C.cartan j i) (hcm : D.datum.comark = C.comark)
    {A : Matrix (FurtherProofs.LevelVacua.Label C D.level)
      (FurtherProofs.LevelVacua.Label C D.level) ℤ}
    (hA' : A ∈ FurtherProofs.LevelVacua.smallFusion C D.level) :
    ∃ v : D.Label, ∀ (x y : D.Label) (x' y' : FurtherProofs.LevelVacua.Label C D.level),
      (∀ i, x'.1 i = x.1 i) → (∀ i, y'.1 i = y.1 i) →
      ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
        [ConnectedSpace X] (κ : Type) [Fintype κ] [DecidableEq κ] [Unique κ]
        (Q : CFT.InsertionData X (Option (Option κ))), RiemannSurface.holomorphicOneForms X = ⊥ →
        (Module.finrank ℂ (CFT.conformalBlocks Q fun j =>
          D.rep (j.elim v fun j => j.elim (D.dual y) fun _ => x)) : ℤ) = A x' y' := by
  obtain ⟨v, hv⟩ := exists_finrank_fusionForms_eq hC hA hcm hA'
  refine ⟨v, fun x y x' y' hx hy X _ _ _ _ _ κ _ _ _ Q hX => ?_⟩
  rw [finrank_conformalBlocks_three D hX, hv x y x' y' hx hy]

end LevelVacua.LevelData

end
