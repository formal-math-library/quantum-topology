/-
Connections with the same limits at the ends of a cobordism.
-/
import Canon.Lemmas.GaugeAnalysis.ExcisionWeights
import Canon.Lemmas.GaugeAnalysis.WebCobordismIndex.Unique
import Canon.Lemmas.GaugeAnalysis.WebConnection
import Canon.Lemmas.FurtherProofs.Excision.SobolevConnections
import Canon.Lemmas.FurtherProofs.Orbifold.Official.WithForm

/-!
# Connections with the same limits

Two smooth connections on a bundle over a cobordism which tend exponentially to the same connections
at the two ends differ by a one-form of class `L²_k` for all `k`.

## Main result

* `FarTopology.Excision.CobordismData.exists_tendsToInSobolev`
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis.ExcisionWeights

noncomputable section

namespace FarTopology.Excision

section End

variable {W M : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S₄ : Set W} {S : Set M}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {A₃ : BifoldAtlas 3 (𝓡 3) M S} {g : BifoldMetric A}
  {g₃ : BifoldMetric A₃} {collar : ℝ × M → W} {T : Set ℝ}

/-- Connections with the same limit at an end differ by a form which decays exponentially. -/
private theorem decays_sub {T' : Set ℝ} (e : CylindricalEnd g g₃ collar T) (hT : T' ⊆ T)
    {P : BifoldBundle A} {B C : FrameOneForm A} (hB : P.IsConnection B) (hC : P.IsConnection C)
    {P₃ : BifoldBundle A₃} {α : FrameOneForm A₃} (hα : P₃.IsConnection α)
    (hBα : IsExpSmall T' fun t => e.oneFormPath B t - ((0 : FrameZeroForm A₃), α))
    (hCα : IsExpSmall T' fun t => e.oneFormPath C t - ((0 : FrameZeroForm A₃), α)) :
    e.Decays T' 0 (B - C) := by
  have hs {B : FrameOneForm A} (hB : P.IsConnection B) : GaugeAnalysis.WebProductCylinder.IsSmoothPath T
      fun t => e.oneFormPath B t - ((0 : FrameZeroForm A₃), α) := fun i =>
    ⟨((hB.1 (e.index i) 0).comp contDiff_timeCons.contDiffOn (mapsTo_timeCons e i)).sub
        contDiffOn_const, fun μ => ((hB.1 (e.index i) μ.succ).comp contDiff_timeCons.contDiffOn
          (mapsTo_timeCons e i)).sub ((hα.1 i μ).comp contDiffOn_snd fun _ hp => hp.2)⟩
  have h := GaugeAnalysis.WebCobordismIndex.isExpSmall_add_smul (GaugeAnalysis.Excision.isOpen_halfLine e)
    hT (hs hB) (hs hC) hBα hCα (-1)
  have key {V : Type} [AddCommGroup V] [Module ℝ V] (a b c : V) :
      (1 : ℝ) • (a - b) = a - c + (-1 : ℝ) • (b - c) := by module
  refine decays_of_oneFormPath e hT (GaugeAnalysis.isOneForm_sub hB hC) ?_
  convert h using 1
  funext t
  rw [weighted, zero_mul, Real.exp_zero]
  exact key (e.oneFormPath B t) (e.oneFormPath C t) (0, α)

end End

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (X : CobordismData a b left right S₄ w₄ φ₄) {α : MarkedConnection a.atlas univ L.curve}
  {β : MarkedConnection b.atlas univ L'.curve} {c : MarkedConnection X.atlas univ w₄}

/-- **Connections with the same limits** differ by a form of class `L²_k` for all `k`. -/
theorem CobordismData.exists_tendsToInSobolev
    (hc : Supplements.IsBetween X.leftEnd X.rightEnd α β c) {C : {C // c.bundle.IsConnection C}}
    (hC : Supplements.IsBetween X.leftEnd X.rightEnd α β (c.withForm C)) (k : ℕ) :
    ∃ ψ, X.TendsToInSobolev c k ψ (C.1 - c.form) :=
  have h := GaugeAnalysis.isOneForm_sub C.2 c.isConnection
  ⟨fun n i z => endCut left right n (X.atlas.chart i z) • (C.1 - c.form) i z, fun n =>
    ⟨isOneForm_smul (contDiffOn_endCut X.leftEnd X.rightEnd X.isEndPair n) h,
      isCompactlySupported_endCut X.leftEnd X.rightEnd X.isEndPair n (C.1 - c.form)⟩,
    tendsToIn_endCut X.leftEnd X.rightEnd X.isEndPair (contDiffOn_of_isOneForm h)
      (decays_sub X.leftEnd (Iic_subset_Iio.2 (by norm_num)) C.2 c.isConnection α.isConnection
        hC.1.2.2.2 hc.1.2.2.2)
      (decays_sub X.rightEnd (Ici_subset_Ioi.2 (by norm_num)) C.2 c.isConnection β.isConnection
        hC.2.2.2.2 hc.2.2.2.2) k⟩

end FarTopology.Excision
