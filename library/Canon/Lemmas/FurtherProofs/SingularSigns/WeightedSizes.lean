/-
The norms of the weighted spaces of a cobordism of singular instanton homology.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedCobordism

/-!
# The norms of the weighted spaces

The unknowns of the linearised operator of a cobordism with data of singular instanton homology are
of class `L²₅`, and its values are of class `L²₄`.

## Main definitions

* `FarTopology.Excision.CobordismData.IsWeighted.formSize`,
  `FarTopology.Excision.CobordismData.IsWeighted.valueSize`: the norms.
-/

open scoped Manifold ContDiff
open Set MeasureTheory InstantonWeb
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (ImaginaryForm)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision.CobordismData.IsWeighted

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} {c : MarkedConnection E.atlas univ w₄} {κ : Type}
  [Finite κ] {N : κ → BifoldSlice} {ε ρ : κ → ℝ} {Φ : BifoldEnds E.metric c.bundle N ε ρ}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} [MeasurableSpace W] [BorelSpace W]
  [LindelofSpace W] {m : Φ.Model E.isOriented E.isConvex S δ}
  {U : Submodule ℝ (FrameOneForm E.atlas)}
  {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
  {Q : Set (FrameOneForm E.atlas → ℝ)} {η : ℝ}
  {R : Realisation U V Q m.bundle.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 m.frame.volume)}
  (hR : IsWeighted m η R)

/-- The norm of class `L²₅` of the unknowns, with the weight. -/
def formSize : Seminorm ℝ U :=
  (limitSize m.ends.formJet (m.ends.formSize 5)).comp
    (R.emb.codRestrict _ fun u => hR.range_emb ▸ R.emb.mem_range_self u)

/-- The norm of class `L²₄` of the values, with the weight. -/
def valueSize : Seminorm ℝ V :=
  (limitSize m.ends.valueClass (m.ends.valueSize 4)).comp
    (R.tgt.codRestrict _ fun v => hR.range_tgt ▸ R.tgt.mem_range_self v)

end FarTopology.Excision.CobordismData.IsWeighted
