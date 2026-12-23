import Canon.Lemmas.TopologicalTheories.Excision.DoubledFraming
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CriticalLimit
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DolbeaultParts
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedCobordism

/-!
# The functions among the weighted values

The values of the linearised operator of a cobordism with data of singular instanton homology are
pairs of a section and a self-dual 2-form.  The projection to the section acts on the weighted
spaces.  Over the orbifold with its ends it keeps one of the four components of the values.

## Main results

* `FarTopology.Excision.CobordismData.IsWeighted.exists_functionPart`
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory InstantonWeb
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (ImaginaryForm scalarPart_apply toForm
  toForm_imaginaryPart_apply)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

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
  [LindelofSpace W] {m : Φ.Model E.isOriented E.isConvex S δ}
  {U : Submodule ℝ (FrameOneForm E.atlas)}
  {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
  {Q : Set (FrameOneForm E.atlas → ℝ)} {η : ℝ}
  {R : Realisation U V Q m.bundle.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 m.frame.volume)}

/-- **The projection of the values to the sections.** -/
theorem IsWeighted.exists_functionPart (hR : IsWeighted m η R) (f : V) : ∃ g : V,
    (g : FrameZeroForm E.atlas × FrameTwoForm E.atlas) = (f.1.1, 0) ∧
      R.tgt g = functionPart.compLpL 2 _ (R.tgt f) := by
  have h0 : (f : FrameZeroForm E.atlas × FrameTwoForm E.atlas) ∈ E.values c η :=
    hR.coe_right ▸ f.2
  have h1 : (f.1.1, (0 : FrameTwoForm E.atlas)) ∈
      (V : Set (FrameZeroForm E.atlas × FrameTwoForm E.atlas)) := by
    rw [hR.coe_right]
    exact zero_smul ℝ f.1.2 ▸ scaled_mem_weightedValues h0 0
  refine ⟨⟨_, h1⟩, rfl, Lp.ext ?_⟩
  filter_upwards [hR.tgt_ae_eq ⟨_, h1⟩, hR.tgt_ae_eq f,
    functionPart.coeFn_compLpL (p := 2) (R.tgt f)] with x h2 h3 h4
  rw [h2, h4, h3, map_smul]
  refine congrArg _ (toForm.injective ?_)
  rw [toForm_functionPart, scalarPart_apply]
  refine PiLp.ext (Fin.cases ?_ fun k => (toForm_imaginaryPart_apply _ k.succ).trans ?_)
  · refine (toForm_imaginaryPart_apply _ 0).trans
      (Eq.trans ?_ (toForm_imaginaryPart_apply _ 0).symm)
    rw [m.readValue_apply_zero, m.readValue_apply_zero]
  · have h5 := congrArg (fun w : FormSpace => w k.succ) (congrFun (m.readValue_smul 0 f.1) x)
    rw [Pi.smul_apply, zero_smul] at h5
    have h6 : (2 : ℝ)⁻¹ • (0 : FrameTwoForm E.atlas) = (0 : ℝ) • f.1.2 :=
      funext fun i => funext fun z => funext fun μ => funext fun ν =>
        (smul_zero (A := End3) (2 : ℝ)⁻¹).trans (zero_smul ℝ (f.1.2 i z μ ν)).symm
    refine congrArg Quaternion.im ((m.readValue_apply_succ _ x k).trans
      (Eq.trans ?_ ((m.readValue_apply_succ _ x k).symm.trans h5)))
    rw [h6]
    rfl

end FarTopology.Excision.CobordismData
