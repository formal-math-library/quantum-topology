/-
The weighted spaces of a cobordism of singular instanton homology over its orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevSizes
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsLinear
import Canon.Lemmas.FurtherProofs.SingularSigns.CobordismNorms
import Canon.Lemmas.FurtherProofs.SingularSigns.Limits

/-!
# The weighted spaces of a cobordism

The weighted Sobolev spaces of a cobordism with data of singular instanton homology, multiplied with
the weight, are spaces of limits of exponentially decaying forms over its orbifold with ends.

## Main definition

* `FarTopology.Excision.CobordismData.IsWeighted`: spaces over the orbifold which are the weighted
  spaces of the cobordism.
-/

open scoped Manifold ContDiff
open Set MeasureTheory InstantonWeb
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryPart)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} {c : MarkedConnection E.atlas univ w₄} {κ : Type}
  [Finite κ] {N : κ → BifoldSlice} {ε ρ : κ → ℝ} {Φ : BifoldEnds E.metric c.bundle N ε ρ}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} [MeasurableSpace W] [BorelSpace W]
  [LindelofSpace W] (m : Φ.Model E.isOriented E.isConvex S δ)
  {U : Submodule ℝ (FrameOneForm E.atlas)}
  {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
  {Q : Set (FrameOneForm E.atlas → ℝ)}

/-- The spaces over the orbifold are those of the cobordism with the weight `η`, multiplied with the
weight: a pair of a section and a self-dual two-form is read with the opposite section and half of
the two-form, as the operators between these spaces have their self-dual summand doubled. -/
structure IsWeighted (η : ℝ) (R : Realisation U V Q m.bundle.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 m.frame.volume)) : Prop where
  areEnds : AreEnds Φ
  coe_left : (U : Set (FrameOneForm E.atlas)) = E.variations c η
  coe_right : (V : Set (FrameZeroForm E.atlas × FrameTwoForm E.atlas)) = E.values c η
  jetValue_emb (u : U) : m.bundle.imaginaryForms.jetValue (R.emb u) =ᵐ[m.frame.volume]
    fun x => Real.exp (η * time left right x) • imaginaryPart (m.read u x)
  tgt_ae_eq (v : V) : R.tgt v =ᵐ[m.frame.volume] fun x =>
    Real.exp (η * time left right x) • imaginaryPart (m.readValue (-v.1.1, (2 : ℝ)⁻¹ • v.1.2) x)
  range_emb : R.emb.range = limitSpace m.ends.formJet (m.ends.formSize 5)
  range_tgt : R.tgt.range = limitSpace m.ends.valueClass (m.ends.valueSize 4)

end FarTopology.Excision.CobordismData
