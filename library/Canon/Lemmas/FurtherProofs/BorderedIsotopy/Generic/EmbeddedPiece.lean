/-
The piece of a model that gives charts of a space of twisted curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.EmbeddedPiece
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.ModelPiece

/-!
# The piece of a twisted model with a chart

In a model at a solution let the equation have, in the sections, a Fredholm derivative, let
directions of perturbation complete it, and let the small zeros map continuously and injectively
onto the solutions nearby, for all nearby structures.  Then, as without a twist, a piece of those
zeros, where all of it is regular, gives the nearby solutions a chart in the space of dimension the
index plus the number of parameters.

## Main results

* `BorderedFloer.Isotopy.CurveModel.exists_piece_of_lifts`: the piece, for a property that follows
  from the chart and from the lifting of nearby solutions to zeros near a regular one.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover Function
open ContinuousLinearMap (IsFredholm)

open private exists_piece_of_index from Canon.Lemmas.BorderedFloer.Strips.Generic.EmbeddedPiece

noncomputable section

namespace BorderedFloer.Isotopy.CurveModel

open Strips Strips.Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) (hv : IsStripMap v Pm Pp)
  (hL : M.cover.IsFrame (M.cover.frameChange M.centre))
  {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
  (hL' : M.cover.IsFrame L') {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  (ℓ : Q →L[ℝ] M.data.Parameter)

/-- **The piece of a property.**  For any property that follows, at a zero
near `w₀` with derivative onto, from a chart of the solutions at its value and from the lifting
of nearby solutions of nearby structures to zeros near it. -/
theorem exists_piece_of_lifts (hp : 2 < p) (K₀ : H.structuresSplitOver V)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [FirstCountableTopology Y] {w : Y}
    {w₀ : Q × (M.cover.system hv hL).sections p}
    (hw₀ : w₀ ∈ M.structureDomain hv hL ℓ)
    {T : (M.cover.system hv hL).sections p →L[ℝ] (M.cover.system hv hL').values p}
    (hT : (M.structureDeriv hv hL hL' hp' ℓ K₀ w₀).comp
      (ContinuousLinearMap.inr ℝ Q ((M.cover.system hv hL).sections p)) = T)
    (hF : IsFredholm T) {n : ℕ} (hindex : T.toLinearMap.index + Module.finrank ℝ Q = n)
    {m₀ : ℕ} (Y₀ : Fin m₀ → DirectionOf H.1 V)
    (hsurj : ∀ l, ∃ (c : Fin m₀ → ℝ) (ξ : Q × (M.cover.system hv hL).sections p),
      M.structureDeriv hv hL hL' hp' ℓ K₀ w₀ ξ +
        ∑ i, c i • M.structureDirection hv hL hL' hp' ℓ (Y₀ i) K₀ w₀ = l)
    (Sol : H.structuresSplitOver V → Set Y) (Φ : Q × (M.cover.system hv hL).sections p → Y)
    {O : Set (Q × (M.cover.system hv hL).sections p)} (hO : O ∈ 𝓝 w₀) (hΦ : ContinuousOn Φ O)
    {N' : Set (H.structuresSplitOver V)} (hN' : N' ∈ 𝓝 K₀)
    (hinj : ∀ K ∈ N', InjOn Φ {η ∈ O | M.structureEquation hv hL hL' hp' ℓ K η = 0})
    (hmem : ∀ᶠ a : H.structuresSplitOver V × (Q × (M.cover.system hv hL).sections p) in
      𝓝 (K₀, w₀), M.structureEquation hv hL hL' hp' ℓ a.1 a.2 = 0 → Φ a.2 ∈ Sol a.1)
    (hcover : ∀ r > (0 : ℝ), ∀ᶠ q : H.structuresSplitOver V × Y in 𝓝 (K₀, w),
      q.2 ∈ Sol q.1 → ∃ η ∈ closedBall w₀ r,
        M.structureEquation hv hL hL' hp' ℓ q.1 η = 0 ∧ Φ η = q.2)
    {Good : H.structuresSplitOver V → Y → Prop}
    (hgood : ∀ K, ∀ η ∈ O, M.structureEquation hv hL hL' hp' ℓ K η = 0 →
      Surjective (M.structureDeriv hv hL hL' hp' ℓ K η) →
      FiniteDimensional ℝ (M.structureDeriv hv hL hL' hp' ℓ K η).ker →
      (∀ᶠ a : H.structuresSplitOver V × (Q × (M.cover.system hv hL).sections p) in 𝓝 (K, η),
        M.structureEquation hv hL hL' hp' ℓ a.1 a.2 = 0 → Φ a.2 ∈ Sol a.1) →
      (∀ ε > (0 : ℝ), ∀ᶠ q : H.structuresSplitOver V × Y in 𝓝 (K, Φ η), q.2 ∈ Sol q.1 →
        ∃ z, dist z η < ε ∧ M.structureEquation hv hL hL' hp' ℓ q.1 z = 0 ∧ Φ z = q.2) →
      ∀ hS : Φ η ∈ Sol K, (∃ e : OpenPartialHomeomorph (Sol K) (EuclideanSpace ℝ (Fin n)),
        ⟨Φ η, hS⟩ ∈ e.source) → Good K (Φ η)) :
    ∃ (W' : Type) (_ : TopologicalSpace W') (_ : SecondCountableTopology W') (_ : RegularSpace W')
      (_ : T0Space W') (piece : H.structuresSplitOver V → Set W')
      (Reg : H.structuresSplitOver V → W' → Prop),
      TR.IsSeqCompactFamily piece ∧ TR.IsRegularityOpen piece Reg ∧
      (∀ K, ∀ η ∈ piece K, ∃ Ys : Finset (DirectionOf H.1 V), ∃ N₀ ∈ 𝓝 η,
        ∀ {m : ℕ} (Y : Fin m → DirectionOf H.1 V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece K ∩ N₀,
          TR.IsNullSingularAt piece Reg (directionFamily K Y) η') ∧
      ∀ᶠ q : H.structuresSplitOver V × Y in 𝓝 (K₀, w), q.2 ∈ Sol q.1 →
        (∀ η ∈ piece q.1, Reg q.1 η) → Good q.1 q.2 := by
  have : SecondCountableTopology (Q × (M.cover.system hv hL).sections p) :=
    secondCountableTopology_parameters_sections hp' _
  have := regularSpace_structuresSplitOver (H := H.1) (V := V)
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  have := (M.cover.system hv hL).completeSpace_sections hp hp'
  obtain ⟨hfin, hrange, -⟩ := ker_range_of_comp_inr hT hF
  obtain ⟨N, hN, δ, hδ, hδU, hpiece⟩ := M.exists_modelPiece (hp' := hp') (ℓ := ℓ) hp K₀ hw₀ hrange
    Y₀ hsurj
  obtain ⟨r₀, hr₀, -, -, hcont⟩ := exists_ball_sectionMap (hp := hp) (hp' := hp')
    (hG := M.cover.isProduct_glue hv hL') (ℓ := ℓ) isOpen_univ M.isOpen_params.2.2.1
    M.isContinuousStripFamily_structures hw₀
  have := (M.cover.system hv hL').completeSpace_values (p := p) hp'
  exact exists_piece_of_index (S := (M.cover.system hv hL).sections p)
    (L := (M.cover.system hv hL').values p)
    (F := fun K => M.structureEquation hv hL hL' hp' ℓ K)
    (D := fun K η => M.structureDeriv hv hL hL' hp' ℓ K η)
    (U := M.structureDomain hv hL ℓ) K₀ (M.isOpen_structureDomain (ℓ := ℓ) hp hp')
    (fun K => (M.contDiffOn_structureEquation hp K).of_le (by simp))
    (fun K η hη => M.hasFDerivAt_structureEquation hp K hη)
    (hcont K₀ (mem_univ _) w₀ (mem_ball_self hr₀)) hT hF hindex hN hδ hδU hpiece Sol Φ hO hΦ hN'
    hinj hmem hcover hgood

end BorderedFloer.Isotopy.CurveModel
