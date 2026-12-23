/-
The complex structures on the weighted spaces of a cobordism of singular instanton homology.
-/
import Canon.Lemmas.GaugeAnalysis.ComplexFramingSign.ComplexValues
import Canon.Lemmas.FurtherProofs.Excision.CobordismEquation
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedCobordism

/-!
# Complex structures on the weighted spaces

The almost complex structure of a cobordism with data of singular instanton homology acts on the
weighted spaces.  Over the orbifold with its ends these actions are given by its self-dual two-form.

## Main results

* `FarTopology.Excision.CobordismData.IsWeighted.exists_oneFormI`: **the unknowns.**
* `FarTopology.Excision.CobordismData.IsWeighted.exists_valueI`: **the values.**
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory InstantonWeb
open FloerAnalysis.Orientation (Realisation)
open GaugeAnalysis.ComplexCobordism (oneFormI_mem_variations valueI_mem_values)
open FurtherProofs.InstantonKnot (ImaginaryForm formProduct formProduct_apply imaginaryPart
  imaginaryProduct toForm toForm_imaginaryPart_apply toForm_imaginaryProduct)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FarTopology.Excision.CobordismData

private theorem imaginaryPart_neg_formProduct (w : PiLp 2 fun _ : Fin 4 => ℝ) (a : FormSpace) :
    imaginaryPart (-formProduct ℍ[ℝ] w a) = -imaginaryProduct w (imaginaryPart a) := by
  rw [map_neg, neg_inj]
  refine toForm.injective (Eq.trans (PiLp.ext fun i => ?_) (toForm_imaginaryProduct w _).symm)
  simp only [toForm_imaginaryPart_apply, formProduct_apply, Fin.sum_univ_four]
  ext <;> simp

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
  {w : m.bundle.TwoForm} {ξ : ∀ e, OrbifoldField (N e).metric} (hR : IsWeighted m η R)
  (hw : m.IsFormOf E.complexField ξ w)
include hR hw

/-- **The complex structure of the unknowns.** -/
theorem IsWeighted.exists_oneFormI (u : U) : ∃ v : U,
    (v : FrameOneForm E.atlas) = E.complexField.oneFormI u ∧
      R.emb v = w.jetStructure (R.emb u) := by
  have h1 : E.complexField.oneFormI u ∈ (U : Set (FrameOneForm E.atlas)) := by
    rw [hR.coe_left]
    exact oneFormI_mem_variations E c (hR.coe_left ▸ u.2)
  refine ⟨⟨_, h1⟩, rfl, m.bundle.imaginaryForms.injective_jetValue (Lp.ext ?_)⟩
  rw [w.jetValue_jetStructure]
  filter_upwards [hR.jetValue_emb ⟨_, h1⟩, hR.jetValue_emb u,
    w.coeFn_lpStructure (m.bundle.imaginaryForms.jetValue (R.emb u))] with x h2 h3 h4
  rw [h2, h4, h3, hw.read_oneFormI, imaginaryPart_neg_formProduct, map_smul, smul_neg]

/-- **The complex structure of the values.** -/
theorem IsWeighted.exists_valueI (f : V) : ∃ g : V,
    (g : FrameZeroForm E.atlas × FrameTwoForm E.atlas) = E.complexField.valueI f ∧
      R.tgt g = w.lpStructure (R.tgt f) := by
  have h0 : (f : FrameZeroForm E.atlas × FrameTwoForm E.atlas) ∈ E.values c η :=
    hR.coe_right ▸ f.2
  have h1 : E.complexField.valueI f ∈
      (V : Set (FrameZeroForm E.atlas × FrameTwoForm E.atlas)) := by
    rw [hR.coe_right]
    exact valueI_mem_values E c h0
  refine ⟨⟨_, h1⟩, rfl, Lp.ext ?_⟩
  filter_upwards [hR.tgt_ae_eq ⟨_, h1⟩, hR.tgt_ae_eq f, w.coeFn_lpStructure (R.tgt f)]
    with x h2 h3 h4
  have h5 : m.readPair (E.complexField.valueI f) x = _ :=
    hw.readPair_valueI f (spec_of_mem_weightedValues h0).2.2 x
  rw [h2, h4, h3, map_smul, ← smul_neg, ← imaginaryPart_neg_formProduct]
  exact congrArg (fun a => Real.exp (η * time left right x) • imaginaryPart a) h5

end FarTopology.Excision.CobordismData
