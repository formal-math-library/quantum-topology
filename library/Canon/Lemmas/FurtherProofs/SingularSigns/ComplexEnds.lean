/-
Complex framings of complex linear operators over a cobordism of singular instanton homology.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.ReadComplex
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedEvaluations
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedStructures

/-!
# Complex framings over a cobordism

A homotopy which orients an operator over a cobordism ends at a complex linear operator.  This has
complex framings with the complex sign one, so a property which depends on this sign alone holds for
one of them exactly if it holds for all.

## Main result

* `FarTopology.Excision.CobordismData.IsWeighted.exists_isComplexFraming_and_iff`
-/

open scoped Manifold ContDiff
open Set MeasureTheory InstantonWeb
open FloerAnalysis.Orientation (Realisation)
open GaugeAnalysis (innerEndLeft innerEnd_smul_left innerEnd_smul_right innerEnd_sum_left
  innerEnd_sum_right)
open FurtherProofs.InstantonKnot (ImaginaryForm complexSigns)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄}

/-- The evaluations of the products with the almost complex structure. -/
private theorem neg_comp_oneFormI_mem {q : FrameOneForm E.atlas → ℝ}
    (hq : q ∈ oneFormEvals E.atlas) :
    (fun u => -q (E.complexField.oneFormI u)) ∈ oneFormEvals E.atlas := by
  obtain ⟨i, z, b, hz, rfl⟩ := hq
  refine ⟨i, z, fun ν => ∑ μ, E.complexField.toFun i z ν μ • b μ, hz, funext fun u => ?_⟩
  have h1 (v b : End3) : innerEnd (-v) b = -innerEnd v b := map_neg (innerEndLeft b) v
  simp only [ComplexField.oneFormI, h1, innerEnd_sum_left, innerEnd_sum_right, innerEnd_smul_left,
    innerEnd_smul_right, Finset.sum_neg_distrib, neg_neg]
  exact Finset.sum_comm

variable {c : MarkedConnection E.atlas univ w₄} {κ : Type} [Finite κ] {N : κ → BifoldSlice}
  {ε ρ : κ → ℝ} {Φ : BifoldEnds E.metric c.bundle N ε ρ} {S : ∀ e, SliceTerm (N e).quaternions}
  {δ : ℝ} [MeasurableSpace W] [BorelSpace W] [LindelofSpace W]
  {m : Φ.Model E.isOriented E.isConvex S δ} {U : Submodule ℝ (FrameOneForm E.atlas)}
  {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
  {Q : Set (FrameOneForm E.atlas → ℝ)} {η : ℝ}
  {R : Realisation U V Q m.bundle.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 m.frame.volume)}
  {w : m.bundle.TwoForm} {ξ : ∀ e, OrbifoldField (N e).metric} (hR : IsWeighted m η R)
  (hw : m.IsFormOf E.complexField ξ w)
include hR hw

/-- **Complex framings** of complex linear operators exist and have the complex sign one.  So a
property which is the same for all borders with this sign holds for some complex framing or not. -/
theorem IsWeighted.exists_isComplexFraming_and_iff
    {D : FrameOneForm E.atlas → FrameZeroForm E.atlas × FrameTwoForm E.atlas}
    {C : m.bundle.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 m.frame.volume}
    (hD : R.Realises D C) (hC : C ∘L w.jetStructure = w.lpStructure ∘L C) (hF : C.IsFredholm)
    {p : Border (FrameOneForm E.atlas) (FrameZeroForm E.atlas × FrameTwoForm E.atlas) → Prop}
    {q : Prop} (h : ∀ f, R.HasReadSign C (complexSigns w.jetStructure w.lpStructure) f 1 →
      (∀ i, (fun u => f.Q u i) ∈ oneFormEvals E.atlas) → Even f.m → (p f ↔ q)) :
    (∃ f : Border (FrameOneForm E.atlas) (FrameZeroForm E.atlas × FrameTwoForm E.atlas),
      f.IsComplexFraming D E.complexField.oneFormI E.complexField.valueI (E.variations c η)
        (E.values c η) (oneFormEvals E.atlas) ∧ p f) ↔ q := by
  have h1 {f : Border (FrameOneForm E.atlas) (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
      (hf : f.IsComplexFraming D E.complexField.oneFormI E.complexField.valueI U V
        (oneFormEvals E.atlas)) : p f ↔ q := by
    have h2 := Realisation.hasReadSign_complexSigns w.jetStructure_comp_self
      w.lpStructure_comp_self hC (hR.exists_oneFormI hw) (hR.exists_valueI hw) hD hF hf
    obtain ⟨k, l, ψ, Q, M, rfl, -, hb⟩ := hf
    exact h _ h2 hb.2.1 (even_two.mul_left k)
  rw [← hR.coe_left, ← hR.coe_right]
  refine ⟨fun ⟨f, hf, h2⟩ => (h1 hf).1 h2, fun h2 => ?_⟩
  obtain ⟨f, hf⟩ := Realisation.exists_isComplexFraming w.jetStructure_comp_self
    w.lpStructure_comp_self hC (hR.exists_oneFormI hw) (hR.exists_valueI hw) hD hF
    (Q₁ := oneFormEvals E.atlas)
    (fun q hq => ((isLinearMap_oneFormEvals hq).mk' _ ∘ₗ U.subtype).isLinear)
    (fun u h => Subtype.ext (eq_zero_of_oneFormEvals (hR.coe_left.subset u.2) h))
    fun q hq => neg_comp_oneFormI_mem hq
  exact ⟨f, hf, (h1 hf).2 h2⟩

end FarTopology.Excision.CobordismData

end
