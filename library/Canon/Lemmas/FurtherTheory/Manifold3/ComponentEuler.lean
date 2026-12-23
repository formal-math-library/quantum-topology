/-
The Euler characteristics of the components of a characteristic submanifold and of its guts.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.ProductRegions
import Canon.Lemmas.SkeinStructure.Guts.PieceMonotone

/-!
# Euler characteristics of the pieces

Let every boundary component of the manifold carry a loop of infinite order, as in a handlebody of
positive genus.  Then every component of a characteristic submanifold has Euler characteristic at
most zero, and less than zero only if it is an interval bundle.  The manifold is the union of the
characteristic submanifold and the closure of its complement, which meet in annuli, so their Euler
characteristics add up.  Among the complements of fibred submanifolds, the guts have the least
negative Euler characteristic.

## Main results

* `FurtherTheory.eulerCharacteristic_component`.
* `FurtherTheory.eulerCharacteristic_add_compl`.
* `FurtherTheory.negEulerCharacteristic_guts_le`.
* `FurtherTheory.negEulerCharacteristic_guts_book`.
-/

open Set Topology AlgebraicTopology TopManifold Manifold3 SkeinStructure.Guts
open scoped unitInterval Manifold

namespace FurtherTheory

variable {X : Type} [TopologicalSpace X] {P C : Set X}

/-- A component of a characteristic submanifold has Euler characteristic at most zero, and exactly
zero unless it is an interval bundle. -/
theorem eulerCharacteristic_component (hC : IsCharacteristicSubmanifold P C)
    (hloop : ∀ x : boundary 3 X, ∃ y ∈ connectedComponent x,
      ∃ γ : FundamentalGroup (boundary 3 X) y,
        ¬ IsOfFinOrder (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ y γ))
    {x : X} (hx : x ∈ C) :
    eulerCharacteristic ↥(connectedComponentIn C x) ≤ 0 ∧
      (eulerCharacteristic ↥(connectedComponentIn C x) < 0 →
        IsIntervalBundlePiece P (connectedComponentIn C x)) := by
  obtain ⟨⟨hX, hXc, ⟨o⟩, -⟩, hfib, -⟩ := id hC
  have := hX.t2Space
  obtain ⟨μ⟩ := o.nonempty_rOrientation
  obtain ⟨k, c, hc, hinj⟩ := exists_isCollaredPiece_of_isFibredSubmanifold hfib
  have hK := isTopologicalManifold_fin_prod (isTopologicalManifold_circle.prod_one
    isTopologicalManifold_unitInterval) k
  have hY := hc.isTopologicalManifold (n := 2) hX hK
  have : CompactSpace ↥C := isCompact_iff_compactSpace.1 hc.isClosed.isCompact
  choose e he using hY.exists_halfSpace_chart
  let : ChartedSpace (EuclideanHalfSpace 3) ↥C :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) ↥C
  let Z : Set ↥C := ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk ⟨x, hx⟩}
  have hZ : IsClopen Z := (isClopen_discrete _).preimage ConnectedComponents.continuous_coe
  have hχ : eulerCharacteristic ↥Z = eulerCharacteristic ↥(connectedComponentIn C x) :=
    eulerCharacteristic_connectedComponents _
  refine ⟨hχ ▸ eulerCharacteristic_nonpos_of_isCollaredPiece hX μ hc hinj hloop hZ, fun hneg => ?_⟩
  refine (hfib.2.2.1 x hx).resolve_right fun ⟨F, _⟩ => hneg.ne ?_
  let ψ : ↥Z ≃ₜ ↥(connectedComponentIn C x) :=
    (IsEmbedding.subtypeVal.homeomorphImage Z).trans (Homeomorph.setCongr (by
      simp only [Z, connectedComponents_preimage_singleton, connectedComponentIn_eq_image hx]))
  have : CompactSpace ↥Z := isCompact_iff_compactSpace.1 hZ.1.isCompact
  have := ψ.compactSpace
  obtain ⟨ν⟩ := hc.nonempty_rOrientation (n := 2) hK μ hZ.2
  have hb : (boundary 3 ↥Z)ᶜ = ψ ⁻¹' (boundary 3 ↥(connectedComponentIn C x))ᶜ := by
    rw [preimage_compl, preimage_boundary ψ]
  obtain ⟨ν'⟩ := ROrientation.nonempty_of_homeomorph
    ((Homeomorph.setCongr hb).trans (ψ.sets rfl)) ν
  exact eulerCharacteristic_eq_zero_of_seifertFibration F
    ((hY.of_isOpen hZ.2).of_homeomorph ψ) ν'

/-- **The Euler characteristics add up.**  A manifold has the Euler characteristic of the interval
bundles in a fibred submanifold plus that of the closure of its complement, and `χ₋` of the latter
is `-χ`. -/
theorem eulerCharacteristic_add_compl (hP : IsIncompressiblePair P) (hC : IsFibredSubmanifold P C)
    (hloop : ∀ x : boundary 3 X, ∃ y ∈ connectedComponent x,
      ∃ γ : FundamentalGroup (boundary 3 X) y,
        ¬ IsOfFinOrder (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ y γ)) :
    eulerCharacteristic X =
        eulerCharacteristic ↥(closure Cᶜ) + eulerCharacteristic ↥(intervalBundlePart P C) ∧
      (negEulerCharacteristic ↥(closure Cᶜ) : ℤ) = -eulerCharacteristic ↥(closure Cᶜ) := by
  obtain ⟨hX, hXc, ⟨o⟩, -⟩ := hP
  have := hX.t2Space
  obtain ⟨μ⟩ := o.nonempty_rOrientation
  obtain ⟨k, c, hc, hinj⟩ := exists_isCollaredPiece_of_isFibredSubmanifold hC
  have hK := isTopologicalManifold_fin_prod (isTopologicalManifold_circle.prod_one
    isTopologicalManifold_unitInterval) k
  obtain ⟨N₁, f₁⟩ := hX.exists_isHomologyFinite
  obtain ⟨N₂, f₂⟩ := hK.exists_isHomologyFinite
  have hadd := hc.eulerCharacteristic_add (f₁.mono (le_max_left N₁ N₂))
    (f₂.mono (le_max_right N₁ N₂))
  rw [eulerCharacteristic_fin_prod_circle_prod isTopologicalManifold_unitInterval k, sub_zero,
    ← eulerCharacteristic_intervalBundlePart_eq hX μ hc hC.2.2.1] at hadd
  refine ⟨hadd.trans (add_comm _ _), ?_⟩
  have hflip : ∀ i, IsPi1Injective (range fun p => c ((i, p), -(0 : ℝ))) := by simpa using hinj
  have hG := hc.flip.isTopologicalManifold (n := 2) hX hK
  have : CompactSpace ↥(closure Cᶜ) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  choose e he using hG.exists_halfSpace_chart
  let : ChartedSpace (EuclideanHalfSpace 3) ↥(closure Cᶜ) :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) ↥(closure Cᶜ)
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_components (𝓡∂ 3) ↥(closure Cᶜ)
  exact negEulerCharacteristic_eq_neg fun a => ⟨hN a,
    eulerCharacteristic_nonpos_of_isCollaredPiece hX μ hc.flip hflip hloop
      ((isClopen_discrete _).preimage ConnectedComponents.continuous_coe)⟩

/-- **The guts are least.**  No fibred submanifold leaves over less, as measured by `χ₋`, than a
characteristic one. -/
theorem negEulerCharacteristic_guts_le (hC : IsCharacteristicSubmanifold P C)
    (hloop : ∀ x : boundary 3 X, ∃ y ∈ connectedComponent x,
      ∃ γ : FundamentalGroup (boundary 3 X) y,
        ¬ IsOfFinOrder (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ y γ))
    {B : Set X} (hB : IsFibredSubmanifold P B) :
    negEulerCharacteristic ↥(guts hC) ≤ negEulerCharacteristic ↥(closure Bᶜ) := by
  have h1 := eulerCharacteristic_add_compl hC.1 hC.2.1 hloop
  have h2 := eulerCharacteristic_add_compl hC.1 hB hloop
  have h3 := eulerCharacteristic_intervalBundlePart_le hC hloop hB
  change negEulerCharacteristic ↥(closure Cᶜ) ≤ _
  omega

/-- **A book of interval bundles has no guts**, as far as `χ₋` can tell: if a fibred submanifold and
its product regions fill the manifold, then `χ₋` of the guts is zero. -/
theorem negEulerCharacteristic_guts_book (hC : IsCharacteristicSubmanifold P C)
    (hloop : ∀ x : boundary 3 X, ∃ y ∈ connectedComponent x,
      ∃ γ : FundamentalGroup (boundary 3 X) y,
        ¬ IsOfFinOrder (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ y γ))
    {B : Set X} (hB : IsFibredSubmanifold P B) (h : B ∪ ⋃₀ {R | IsProductRegion P B R} = univ) :
    negEulerCharacteristic ↥(guts hC) = 0 := by
  refine Nat.le_zero.1 ((negEulerCharacteristic_guts_le hC hloop hB).trans_eq ?_)
  rw [← negEulerCharacteristic_union_products hC.1 hB, h, compl_univ, closure_empty]
  have : IsEmpty (ConnectedComponents ↥(∅ : Set X)) :=
    ⟨fun c => (ConnectedComponents.surjective_coe c).elim fun x _ => x.2⟩
  exact finsum_of_isEmpty _

end FurtherTheory
