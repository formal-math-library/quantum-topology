/-
The operator `∂̄ + ∂̄*` of a cobordism of singular instanton homology over its orbifold.
-/
import Canon.Lemmas.TopologicalTheories.Excision.CobordismDolbeault
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DolbeaultParts
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.WeightedDeformation
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedFunctions
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedStructures

/-!
# The operator `∂̄ + ∂̄*` on the weighted spaces

The operator `∂̄ + ∂̄*` of a cobordism with data of singular instanton homology acts on the weighted
spaces.  Over the orbifold with its ends it arises from the linearised equation without
perturbation: it is `TwoForm.dolbeaultPart` of this equation, with the weight.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.TwoForm.dolbeaultPart_withWeight`: the weight.
* `FarTopology.Excision.CobordismData.IsWeighted.exists_dolbeault`: **the operator.**
-/

open scoped Manifold ContDiff
open Set MeasureTheory InstantonWeb
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (ImaginaryForm)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FloerAnalysis.Orientation.Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
  {R : Realisation U0 T0 Q0 W E} {D : U → T} {L : W →L[ℝ] E}

/-- The values of the complex linear part of a map and of a part of the rest. -/
private theorem Realises.exists_complexPart_add (h : R.Realises D L) {I : U → U} {J P : T → T}
    {j : W →L[ℝ] W} {j' p : E →L[ℝ] E}
    (hI : ∀ u : U0, ∃ v : U0, (v : U) = I u ∧ R.emb v = j (R.emb u))
    (hJ : ∀ f : T0, ∃ g : T0, (g : T) = J f ∧ R.tgt g = j' (R.tgt f))
    (hP : ∀ f : T0, ∃ g : T0, (g : T) = P f ∧ R.tgt g = p (R.tgt f)) (u : U0) :
    let C := (2 : ℝ)⁻¹ • (D u - J (D (I u)))
    let L' := FurtherProofs.PropertyP.complexPart j j' L
    ∃ v : T0, (v : T) = C + (P (D u - C) + J (P (J (D u - C)))) ∧
      R.tgt v = (L' + (p + j' ∘L p ∘L j') ∘L (L - L')) (R.emb u) := by
  intro C L'
  obtain ⟨v, hv, hv'⟩ := hI u
  obtain ⟨g, hg, hg'⟩ := hJ ⟨_, h.mapsTo v⟩
  let f : T0 := ⟨_, h.mapsTo u⟩
  let k : T0 := (2 : ℝ)⁻¹ • (f - g)
  obtain ⟨p₁, hp₁, hp₁'⟩ := hP (f - k)
  obtain ⟨j₁, hj₁, hj₁'⟩ := hJ (f - k)
  obtain ⟨p₂, hp₂, hp₂'⟩ := hP j₁
  obtain ⟨j₂, hj₂, hj₂'⟩ := hJ p₂
  have hk : (k : T) = C := by
    rw [Submodule.coe_smul, Submodule.coe_sub, hg]
    exact congrArg (fun x => (2 : ℝ)⁻¹ • (D u - J (D x))) hv
  have hk' : R.tgt k = L' (R.emb u) := by
    rw [map_smul, map_sub, ← h.comm, hg', ← h.comm, hv']
    rfl
  refine ⟨k + (p₁ + j₂), ?_, ?_⟩
  · rw [Submodule.coe_add, Submodule.coe_add, hp₁, hj₂, hp₂, hj₁, Submodule.coe_sub, hk]
  · rw [map_add, map_add, hp₁', hj₂', hp₂', hj₁', map_sub, hk', ← h.comm]
    rfl

end FloerAnalysis.Orientation.Realisation

namespace FurtherProofs.Orbifold.QuaternionBundle.TwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} (w : F.TwoForm)

/-- The operator `∂̄ + ∂̄*` with a weight. -/
theorem dolbeaultPart_withWeight {φ : M → ℝ} (hφ : T.IsExponent φ)
    (L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :
    w.dolbeaultPart (F.withWeight hφ L) = F.withWeight hφ (w.dolbeaultPart L) := by
  have h : F.withWeight hφ L - F.withWeight hφ (w.complexPart L) = L - w.complexPart L := by
    rw [withWeight, withWeight, sub_sub_sub_cancel_right]
  rw [dolbeaultPart_eq, complexPart_withWeight, h, withWeight, withWeight, dolbeaultPart_eq,
    sub_add_eq_add_sub]

end FurtherProofs.Orbifold.QuaternionBundle.TwoForm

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
  {w : m.bundle.TwoForm} {ξ : ∀ e, OrbifoldField (N e).metric}

variable (hR : IsWeighted m η R) (hw : m.IsFormOf E.complexField ξ w)
  {L : m.bundle.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 m.frame.volume}
include hR hw

/-- The complex linear part of an operator and the part along functions and the Kähler form of the
rest. -/
private theorem IsWeighted.exists_complexPart_add
    {D : FrameOneForm E.atlas → FrameZeroForm E.atlas × FrameTwoForm E.atlas}
    (hD : R.Realises D L) (u : U) :
    ∃ f : V, (f : FrameZeroForm E.atlas × FrameTwoForm E.atlas) =
        E.complexField.complexPart D u +
          E.complexField.kaehlerPart (D u - E.complexField.complexPart D u) ∧
      R.tgt f = w.dolbeaultPart L (R.emb u) := by
  obtain ⟨f, hf, hf'⟩ := hD.exists_complexPart_add (P := fun f => (f.1, 0))
    (hR.exists_oneFormI hw) (hR.exists_valueI hw) hR.exists_functionPart u
  refine ⟨f, hf, ?_⟩
  rw [w.dolbeaultPart_eq]
  exact hf'

/-- **The operator `∂̄ + ∂̄*`** over the orbifold, for an operator `L` which is the linearised
equation without perturbation. -/
theorem IsWeighted.exists_dolbeault {c' : MarkedConnection E.atlas univ w₄} {φ : Bifold E.atlas → ℝ}
    (hφ : m.frame.IsExponent φ) (hL : R.Realises
      (fun u => deformed.doubled (linearised.operator E.metric c'.form (fun _ => 0) u))
      (m.bundle.withWeight hφ L)) (u : U) :
    ∃ f : V, (f : FrameZeroForm E.atlas × FrameTwoForm E.atlas) = E.dolbeault c' u ∧
      R.tgt f = m.bundle.withWeight hφ (w.dolbeaultPart L) (R.emb u) := by
  obtain ⟨f, hf, hf'⟩ := hR.exists_complexPart_add hw hL u
  rw [w.dolbeaultPart_withWeight] at hf'
  exact ⟨f, hf.trans (E.dolbeault_eq_complexPart_add c' u).symm, hf'⟩

end FarTopology.Excision.CobordismData
