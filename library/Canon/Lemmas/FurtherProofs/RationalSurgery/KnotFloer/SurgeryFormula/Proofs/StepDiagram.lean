/-
The diagram of the surgery of a step and its periodic domains.
-/
import Canon.Lemmas.Manifold3.SurgeryRationalHomologySphere
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.DiagramPeriodic
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepCounts

/-!
# The diagram of a step

The lower circles and the family of waves of a curve of a step system are a diagram of the surgery
with the slope of the strands about any basepoint off the four families.  So for a slope `N / q`
with `N ≠ 0` on a knot in a simply connected manifold it has no periodic domain, at the basepoint
`z` in particular when the strands are off the radius of the longitude at `|r| ≤ 1 / 4`.  The
system read in the other direction gives the same for the other curve.

## Main results

* `KnotFloer.SurgeryFormula.IsStepSystem.isDiagramOf_lower`: the diagram.
* `KnotFloer.SurgeryFormula.IsStepSystem.zPoint_notMem`: the basepoint `z`.
* `KnotFloer.SurgeryFormula.IsStepSystem.periodic_null`: no periodic domains.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
  FurtherProofs.RationalSurgery.FloerAnalysis.Diag HeegaardFloer
open FloerAnalysis.Isotopy (wave contDiff_wave periodic_wave)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsStepSystem

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φT : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b' b η : ℝ}
  {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S} {d r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}
  (D : IsStepSystem T φT (level C ∘ Φ) F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂)
  (h : SurfaceCollar oY T φT oX C) (hφ : IsTunnelCharts T.closedTube φT)
  (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φT))
  (hoS : ∀ x, oS.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
  (hΦ : oS.Preserves oX Φ) {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  (hM : IsOrientedDehnSurgery oY T (fun _ => N) (fun _ => (q : ℤ)) oM)

include D h hφ hH hoS hΦ hM

/-- **The diagram** of the lower circles and the family of the lower curve is one of the surgery. -/
theorem isDiagramOf_lower {x : S} (hx : ∀ i, x ∉ circleSet (stepFamilies F v' v γ' γ i)) :
    ((D.quadruple x hx).pair 0 2 (by decide)).IsDiagramOf oM := by
  obtain ⟨H₁, H₂, j, hd⟩ := D.lower.exists_complexDiagram h hφ hH hoS hΦ hM
    (wave := wave v) (contDiff_wave v).continuous (periodic_wave v)
    (isSmoothEmbedding_waveFamily (D.waves.small.trans_lt (by norm_num))
      D.lower.curve.isSmoothEmbedding)
    (D.isCurveFamily 2) D.preconnected (D.crosses 0 2 (by decide))
    (p := x) fun hm => hm.elim (hx 0) (hx 2)
  exact ⟨H₁, H₂, j, hd⟩

omit h hφ hH hoS hΦ hM [T2Space Y] [IsManifold (𝓡 3) ∞ Y] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 2) ∞ X] [RiemannSurface S] [Nonempty S] in
/-- The basepoint `z` is off the four families. -/
theorem zPoint_notMem (hfree' : ∀ j (x : ℝ), |x| ≤ 1 / 4 → F.s₀ ≠ L' j x)
    (hfree : ∀ j (x : ℝ), |x| ≤ 1 / 4 → F.s₀ ≠ L j x) (i : Fin 4) :
    F.zPoint ∉ circleSet (stepFamilies F v' v γ' γ i) := by
  have h : |(1 / 4 : ℝ)| ≤ 1 / 4 := by norm_num
  fin_cases i
  exacts [F.notMem_lower (by norm_num),
    D.upper.segment_notMem_waveFamily D.waves.small' h fun j => hfree' j _ h,
    D.lower.segment_notMem_waveFamily D.waves.small h fun j => hfree j _ h,
    F.notMem_core (by norm_num) (by norm_num)]

/-- **No periodic domain at `z`** for `N ≠ 0` on a knot in a simply connected manifold. -/
theorem periodic_null [CompactSpace Y] [SimplyConnectedSpace Y] (hN : N ≠ 0)
    (hz : T.IsZeroFramed) (hfree' : ∀ j (x : ℝ), |x| ≤ 1 / 4 → F.s₀ ≠ L' j x)
    (hfree : ∀ j (x : ℝ), |x| ≤ 1 / 4 → F.s₀ ≠ L j x) (f : S → ℤ)
    (hf : IsPeriodicDomain univ (circleSet F.lower) (circleSet (waveFamily F v γ))
      (range fun _ : Fin 1 => F.zPoint) f) :
    ∀ u ∉ circleSet F.lower ∪ circleSet (waveFamily F v γ), f u = 0 := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  exact fun u hu => (D.isDiagramOf_lower h hφ hH hoS hΦ hM
    (D.zPoint_notMem hfree' hfree)).eq_zero_of_forall_isNull rfl
      (isNull_of_isRationalHomologySphere (hM.isRationalHomologySphere hz hN)) hf u hu

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsStepSystem
