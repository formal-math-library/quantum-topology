/-
Limits in the weighted spaces of a cobordism of singular instanton homology, in the charts.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ExtendForms
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedExistence

/-!
# Limits in the weighted spaces of a cobordism

The weighted Sobolev spaces of a cobordism with data of singular instanton homology are spaces of
limits over its orbifold with its ends.  Smooth forms with such a limit have it in the charts, too.

## Main results

* `FarTopology.Excision.CobordismData.IsWeighted.tendsToC1`: one-forms.
* `FarTopology.Excision.CobordismData.IsWeighted.tendsto_valueAt`: sections and two-forms.
-/

open scoped Manifold ContDiff Topology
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
  {E : CobordismData a b left right S₄ w₄ φ₄} {c : MarkedConnection E.atlas univ w₄} {κ : Type}
  [Finite κ] {N : κ → BifoldSlice} {ε ρ : κ → ℝ} {Φ : BifoldEnds E.metric c.bundle N ε ρ}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} [MeasurableSpace W] [BorelSpace W]
  [LindelofSpace W] {m : Φ.Model E.isOriented E.isConvex S δ}
  {U : Submodule ℝ (FrameOneForm E.atlas)}
  {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
  {Q : Set (FrameOneForm E.atlas → ℝ)} {η : ℝ}
  {R : Realisation U V Q m.bundle.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 m.frame.volume)}

/-- **Sequences which tend to an unknown** over the orbifold do so in the charts with their first
derivatives. -/
theorem IsWeighted.tendsToC1 (hR : IsWeighted m η R) (hδ : 0 ≤ δ)
    (hτ : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas) (time left right)) {u : U}
    {v : ℕ → FrameOneForm E.atlas} (hv : ∀ n, c.bundle.IsOneForm (v n))
    {w : ℕ → m.ends.decayingForms}
    (hw : ∀ n x, (w n).1 x = Real.exp (η * time left right x) • m.read (v n) x)
    (h : TendsToBy m.ends.formJet (m.ends.formSize 5) w (R.emb u)) : TendsToC1 v u := by
  obtain ⟨e, -, he, -, h1⟩ := exists_formMap (m := m) hR.areEnds hδ hτ hR.coe_left
  have h2 : R.emb u = e u := MetricBundle.injective_jetValue _
    (Lp.ext ((hR.jetValue_emb u).trans (he u).symm))
  have h3 := h1 u v w hv hw (h2 ▸ h)
  exact fun i C hC hc => SobolevLimits.tendstoUniformlyOn (E.atlas.isOpen_domain i)
    (fun n => contDiffOn_of_isOneForm (hv n) i) (fun z _ => h3.1 i z) (h3.2.1 i) hC hc

/-- **Sequences which tend to a value** over the orbifold do so at every point of the charts. -/
theorem IsWeighted.tendsto_valueAt (hR : IsWeighted m η R) (hδ : 0 ≤ δ)
    (hτ : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas) (time left right)) {f : V}
    {v : ℕ → FrameZeroForm E.atlas × FrameTwoForm E.atlas}
    (hv : ∀ n, c.bundle.IsZeroForm (v n).1 ∧ c.bundle.IsTwoForm (v n).2 ∧
      ∀ i, ∀ z ∈ E.atlas.domain i, ∀ μ ν, selfDual E.metric (v n).2 i z μ ν = (v n).2 i z μ ν)
    {w : ℕ → m.ends.decayingValues} (hw : ∀ n x, (w n).1 x = Real.exp (η * time left right x) •
      m.readValue (-(v n).1, (2 : ℝ)⁻¹ • (v n).2) x)
    (h : TendsToBy m.ends.valueClass (m.ends.valueSize 4) w (R.tgt f)) (i : E.atlas.Index)
    (z : Coord 4) : Tendsto (fun n => valueAt (v n) i z) atTop (𝓝 (valueAt f i z)) := by
  obtain ⟨e, -, he, -, h1⟩ := exists_valueMap (m := m) hR.areEnds hδ hτ hR.coe_right
  have h2 : R.tgt f = e f := Lp.ext ((hR.tgt_ae_eq f).trans (he f).symm)
  exact (h1 f v w hv hw (h2 ▸ h)).1 i z

end FarTopology.Excision.CobordismData
