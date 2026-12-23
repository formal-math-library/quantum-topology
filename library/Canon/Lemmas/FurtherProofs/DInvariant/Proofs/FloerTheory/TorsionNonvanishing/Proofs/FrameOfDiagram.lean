import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.DualStep
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.FrameExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.SlidDiagram

/-!
# A frame of a manifold

Every diagram of positive genus has, after slides of its upper circles, periodic domains adapted to
some of them, so its surface carries a frame for winding all periodic domains whose circles without
turns present the oriented manifold of the diagram (Ozsváth and Szabó, *Holomorphic disks and
three-manifold invariants: properties and applications*, Section 10).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.isRealisedBy_self`: a diagram realises
  its own circles.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_windFrame_of_diagram`: the frame
  on its surface. -/

open scoped Manifold ContDiff

open Set Function HeegaardFloer FloerAnalysis FloerTheory.GradingAgreement
  FurtherProofs.DInvariant.FloerTheory.GradingAgreement Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

omit [CompactSpace Y] in
/-- **A diagram realises its own circles.** -/
theorem isRealisedBy_self (D : AnalyticDiagram o) :
    IsRealisedBy D.lower D.upper D.basepoint 1 D := by
  refine ⟨by omega, Diffeomorph.refl _ _ _, fun x => ?_, rfl, rfl, rfl⟩
  rw [Diffeomorph.coe_refl, mfderiv_id, one_mul]
  simp [ContinuousLinearMap.det]

/-- **The frame of a manifold.**  The surface of a diagram of positive genus carries a frame for
winding all periodic domains whose circles without turns present the same oriented manifold. -/
theorem exists_windFrame_of_diagram (D : AnalyticDiagram o) (hD : 0 < D.genus) :
    ∃ (k : ℕ) (F : WindFrame D.Surface (D.genus + 1 - 1) k)
      (b : Fin (D.genus + 1 - 1) → Circle → D.Surface) (q : D.Surface) (E : AnalyticDiagram o),
      (∀ j, range (F.core j) = range (b j)) ∧ IsRealisedBy F.lower b q 1 E := by
  obtain ⟨hS, ha, hb, -⟩ := isAttachingFamily_diagram D
  have : CompactSpace D.Surface := hS.compactSpace
  obtain ⟨k, idx, b, P, E, hb', -, hab, hE, -, -, hP, hjump, hspan⟩ :=
    exists_adaptedRealisation (by omega) (isRealisedBy_self D) ha hb
  obtain ⟨F, hl, -, -, hcore⟩ := exists_windFrame hS ha hb' hab idx hP hjump hspan
  exact ⟨k, F, b, D.basepoint, E, hcore, hl ▸ hE⟩

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
