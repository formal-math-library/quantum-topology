/-
The piece of a model that empties a stratum of twisted curves of small index.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.StratumPiece
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.Avoidance
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.Exclusion
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.ModelPiece

/-!
# The piece of a twisted model on a stratum

In a model at a member of a stratum let the equation have, in the sections, a Fredholm derivative
whose index plus the number of parameters is negative, or zero if the twist does not depend on the
height, let directions of perturbation complete it and let the members of the stratum near it be
small zeros.  Then a piece of those zeros, where all of it is regular, has no member of the stratum
near it.

## Main results

* `BorderedFloer.Isotopy.CurveModel.exists_stratumPiece`: the piece.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover Function
open ContinuousLinearMap (IsFredholm)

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

/-- **The piece of a stratum**, of index below zero, or below one if the twist does not depend on
the height. -/
theorem exists_stratumPiece (hp : 2 < p) (t : StratumType H.1) (K₀ : H.structuresSplitOver V)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {w₀ : Q × (M.cover.system hv hL).sections p}
    (hw₀ : w₀ ∈ M.structureDomain hv hL ℓ)
    {T : (M.cover.system hv hL).sections p →L[ℝ] (M.cover.system hv hL').values p}
    (hT : (M.structureDeriv hv hL hL' hp' ℓ K₀ w₀).comp
      (ContinuousLinearMap.inr ℝ Q ((M.cover.system hv hL).sections p)) = T)
    (hF : IsFredholm T) {c : ℤ}
    (hc : c = 0 ∨ c = 1 ∧ ∀ z a, ∀ r : ℝ, H.twist (z + r * Complex.I) a = H.twist z a)
    (hindex : T.toLinearMap.index + Module.finrank ℝ Q < c)
    {m₀ : ℕ} (Y₀ : Fin m₀ → DirectionOf H.1 V)
    (hsurj : ∀ l, ∃ (c : Fin m₀ → ℝ) (ξ : Q × (M.cover.system hv hL).sections p),
      M.structureDeriv hv hL hL' hp' ℓ K₀ w₀ ξ +
        ∑ i, c i • M.structureDirection hv hL hL' hp' ℓ (Y₀ i) K₀ w₀ = l)
    (Φ : Q × (M.cover.system hv hL).sections p →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
    (hcover : ∀ r > (0 : ℝ), ∀ᶠ q : H.structuresSplitOver V ×
        C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) in 𝓝 (K₀, w),
      q.2 ∈ stratumMaps H t (q.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) →
        ∃ η ∈ closedBall w₀ r,
          M.structureEquation hv hL hL' hp' ℓ q.1 η = 0 ∧ Φ η = q.2) :
    ∃ (W' : Type) (_ : TopologicalSpace W') (_ : SecondCountableTopology W') (_ : RegularSpace W')
      (_ : T0Space W') (piece : H.structuresSplitOver V → Set W')
      (Reg : H.structuresSplitOver V → W' → Prop),
      TR.IsSeqCompactFamily piece ∧ TR.IsRegularityOpen piece Reg ∧
      (∀ K, ∀ η ∈ piece K, ∃ Ys : Finset (DirectionOf H.1 V), ∃ N' ∈ 𝓝 η,
        ∀ {m : ℕ} (Y : Fin m → DirectionOf H.1 V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece K ∩ N',
          TR.IsNullSingularAt piece Reg (directionFamily K Y) η') ∧
      ∀ᶠ q : H.structuresSplitOver V ×
          C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) in 𝓝 (K₀, w),
        (∀ η ∈ piece q.1, Reg q.1 η) →
          q.2 ∉ stratumMaps H t (q.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) := by
  have : SecondCountableTopology (Q × (M.cover.system hv hL).sections p) :=
    secondCountableTopology_parameters_sections hp' _
  have := regularSpace_structuresSplitOver (H := H.1) (V := V)
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  have := (M.cover.system hv hL).completeSpace_sections hp hp'
  have := (M.cover.system hv hL').completeSpace_values (p := p) hp'
  have : CompleteSpace Q := FiniteDimensional.complete ℝ Q
  obtain ⟨hfin, hrange, -⟩ := ker_range_of_comp_inr hT hF
  obtain ⟨N, hN, δ, hδ, hδU, hpiece⟩ := M.exists_modelPiece (hp' := hp') (ℓ := ℓ) hp K₀ hw₀ hrange
    Y₀ hsurj
  obtain ⟨r₀, hr₀, -, -, hcont⟩ := exists_ball_sectionMap (hp := hp) (hp' := hp')
    (hG := M.cover.isProduct_glue hv hL') (ℓ := ℓ) isOpen_univ M.isOpen_params.2.2.1
    M.isContinuousStripFamily_structures hw₀
  have hD : ContinuousAt (fun a : H.structuresSplitOver V × (Q × (M.cover.system hv hL).sections p)
      => M.structureDeriv hv hL hL' hp' ℓ a.1 a.2) (K₀, w₀) :=
    hcont K₀ (mem_univ _) w₀ (mem_ball_self hr₀)
  subst hT
  rcases hc with rfl | ⟨rfl, hH⟩
  · exact exists_piece_avoiding (W := Q × (M.cover.system hv hL).sections p)
      (L := (M.cover.system hv hL').values p)
      (F := fun K => M.structureEquation hv hL hL' hp' ℓ K)
      (D := fun K η => M.structureDeriv hv hL hL' hp' ℓ K η)
      (fun K => stratumMaps H t (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)) K₀ hN hδ
      (fun piece h => (hpiece piece h).2) (eventually_not_surjective hD hF hindex)
      fun r hr => (hcover r hr).mono fun q hq h =>
        (hq h).imp fun η hη => ⟨hη.1, hη.2.1⟩
  · exact exists_piece_avoiding_of_infinite (W := Q × (M.cover.system hv hL).sections p)
      (L := (M.cover.system hv hL').values p)
      (F := fun K => M.structureEquation hv hL hL' hp' ℓ K)
      (D := fun K η => M.structureDeriv hv hL hL' hp' ℓ K η)
      (fun K => stratumMaps H t (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface))
      (fun K w hw S hS => not_finite_cover_stratum hH hw hS) K₀
      (M.isOpen_structureDomain (ℓ := ℓ) hp hp')
      (fun K => (M.contDiffOn_structureEquation hp K).of_le (by simp))
      (fun K η hη => M.hasFDerivAt_structureEquation hp K hη) hN hδ hδU hpiece
      (eventually_bijective_of_surjective hD hF (Int.lt_add_one_iff.1 hindex)) Φ hcover

end BorderedFloer.Isotopy.CurveModel
