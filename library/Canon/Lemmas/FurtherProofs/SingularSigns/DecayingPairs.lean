/-
Smooth pairs over a cobordism of singular instanton homology which decay faster than a weight.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedSequences
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedSizes

/-!
# Pairs which decay faster than the weight

Smooth pairs of a section and a self-dual two-form over a cobordism with data of singular instanton
homology, which decay exponentially after they are multiplied with the weight, are in the weighted
space of values.

## Main result

* `FarTopology.Excision.CobordismData.IsWeighted.exists_tgt_eq`: their class and their norm.
-/

open scoped Manifold ContDiff
open Set Filter MeasureTheory InstantonWeb
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (ImaginaryForm)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} [Nonempty X.Y] [Nonempty X'.Y]
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ w₄} {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))}
  {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)} {S : ∀ e, SliceTerm (E.slices α β e).quaternions}
  {δ : ℝ} [MeasurableSpace W] [BorelSpace W] [LindelofSpace W]
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex S δ}
  {U : Submodule ℝ (FrameOneForm E.atlas)}
  {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
  {Q : Set (FrameOneForm E.atlas → ℝ)} {η : ℝ}
  {R : Realisation U V Q m.bundle.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 m.frame.volume)}

/-- **Smooth pairs which decay** faster than the weight are in the weighted space. -/
theorem IsWeighted.exists_tgt_eq (hR : IsWeighted m η R) (hδ : 0 ≤ δ)
    (hτ : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas) (time left right))
    {u : FrameZeroForm E.atlas × FrameTwoForm E.atlas} (hu : u ∈ selfDualPairs E.metric c.bundle)
    {w : m.ends.decayingValues} (hw : ∀ x, w.1 x = Real.exp (η * time left right x) •
      m.readValue (-u.1, (2 : ℝ)⁻¹ • u.2) x) :
    ∃ h : u ∈ V, R.tgt ⟨u, h⟩ = m.ends.valueClass w ∧
      hR.valueSize ⟨u, h⟩ ≤ m.ends.valueSize 4 w := by
  have h1 : TendsToBy m.ends.valueClass (m.ends.valueSize 4) (fun _ => w) (m.ends.valueClass w) :=
    ⟨tendsto_const_nhds, by simp⟩
  obtain ⟨f, hf⟩ := hR.range_tgt.ge ⟨_, h1⟩
  have h2 (i : E.atlas.Index) (z : Coord 4) : valueAt u i z = valueAt f i z :=
    tendsto_nhds_unique tendsto_const_nhds <| hR.tendsto_valueAt hδ hτ (f := f) (v := fun _ => u)
      (fun _ => ⟨hu.1, hu.2.1, hu.2.2⟩) (fun _ => hw) (by rwa [hf]) i z
  obtain rfl : u = f := Prod.ext (funext₂ fun i z => congrArg Prod.fst (h2 i z))
    (funext₂ fun i z => congrArg Prod.snd (h2 i z))
  exact ⟨f.2, hf, (congrArg (limitSize m.ends.valueClass (m.ends.valueSize 4))
    (Subtype.ext hf)).trans_le (limitSize_le h1 tendsto_const_nhds)⟩

end FarTopology.Excision.CobordismData
