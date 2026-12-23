/-
The map of a flat piece with a still diagram beside it.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.MoveBeside

/-!
# Flat pieces beside a still diagram

A flat piece in a disc right of the axis, put between two products, is the piece of a flat map
with a still diagram left of the axis, if that map acts on joins by the map of the piece on the
right factor.  The new piece has the points of the old one with changed heights.

## Main results

* `FurtherProofs.SplitProduct.Beside.exists_isFlatMap`: **the flat map beside a still diagram.**
-/

noncomputable section

open GlFoam FoamCat Set FloerLinks.TangleMaps

namespace FurtherProofs.SplitProduct.Beside

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D₁ E₁ : DrawnDiagram} {U : Set (ℝ × ℝ)}

/-- **A flat piece beside a still diagram.**  One height of the bands serves every such
diagram. -/
theorem exists_isFlatMap (hright : U ⊆ {p | 0 < p.1}) {d : ℤ} {T : LocalTerm N}
    {f : GradedChainMap N D₁ E₁ d} (hf : IsFlatMap U T f) :
    ∃ δ₀ ∈ Ioo (0 : ℝ) (1 / 8), ∀ {D D₂ E₂ : DrawnDiagram} (B : Beside D D₁ D₂)
      (B' : Beside D E₁ E₂) (g : GradedChainMap N D₂ E₂ d),
      (∀ (r u : D.State) r' u', u ≠ r → g.component (B.joint (r, r')) (B'.joint (u, u')) = 0) →
      (∀ (r : D.State) r' u x y,
        g.component (B.joint (r, r')) (B'.joint (r, u))
            (joinMap (B.webUnion r r') (D.hasIntegralSplitting_resolution N r)
              (D₁.hasIntegralSplitting_resolution N r') x y) =
          joinMap (B'.webUnion r u) (D.hasIntegralSplitting_resolution N r)
            (E₁.hasIntegralSplitting_resolution N u) x (f.component r' u y)) →
      ∃ T' : LocalTerm N, IsFlatMap U T' g ∧
        ∀ δ (hδ : δ ∈ Ioo (0 : ℝ) (1 / 8)), δ ≤ δ₀ →
          T'.support = sandwichHomeo hδ ⁻¹' T.support := by
  obtain ⟨m, hA, hm, hm', hc, hd, hone, hcomp⟩ := hf
  let r₀ : D₁.State := fun _ => 0
  let u₀ : E₁.State := fun _ => 0
  have hinD : ∀ (r : D₁.State) i, innerState D₁ m r i = innerState D₁ m r₀ i := fun r i => by
    simp [innerState, hm]
  have hinE : ∀ (u : E₁.State) i, innerState E₁ m u i = innerState E₁ m u₀ i := fun u i => by
    simp [innerState, hm']
  obtain ⟨W₀, hW₀, -⟩ := (hcomp r₀ u₀).2 fun _ _ _ _ => rfl
  obtain ⟨hc₀, hc₀', hout₀⟩ := resolution_facts hA r₀ u₀
  obtain ⟨δ₀, hδ₀, hsupp⟩ :=
    exists_support_sandwichTerm hA.1 hc₀ hc₀' (hout₀ fun _ _ _ _ => rfl) hW₀
  refine ⟨δ₀, hδ₀, fun {D D₂ E₂} B B' g zero comp => ?_⟩
  have hn : ∀ {F₁ F₂ : DrawnDiagram}, Beside D F₁ F₂ →
      F₂.numCrossings = D.numCrossings + F₁.numCrossings := fun C => by
    simpa using (Fintype.card_congr C.cross).symm
  refine ⟨sandwichTerm U (D₁.resolution r₀) (E₁.resolution u₀) (innerTerm U T),
    ⟨D.numCrossings + m, B.agreeOutside B' hright hA, by rw [hn B, hm], by rw [hn B', hm'],
      (sandwichTerm_coeff _).trans hc, ?_, ?_, fun t v => ?_⟩, hsupp⟩
  · simp only [LocalTerm.dots] at hd
    simp [sandwichTerm, FloerLinks.stackTerm, productTerm, innerTerm, LocalTerm.dots, hd]
  · obtain ⟨hU, -, hne, hu₁, hu₂, hfit, hfit', -⟩ := id hA
    have hthin : ∀ (F : DrawnDiagram), F.IsUncoloured → FitsDisc F U m → F.numCrossings = m →
        ∀ r, ∀ p ∈ localPieces U (FloerLinks.productFoam (F.resolution r)), p.2 = 1 :=
      fun F hu hF hFm r => FloerLinks.thickness_localPieces_productFoam
        (isClearOutside_resolution hU.convex hne hF (hasClearSegments_of_strictConvex hU hF) r)
        fun e => FloerLinks.thickness_of_inner hU.convex hne hu (hFm.symm ▸ hF) r e
    intro p hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, rfl⟩
    · exact hthin D₁ hu₁ hfit hm r₀ q hq
    · exact hone a ha
    · exact hthin E₁ hu₂ hfit' hm' u₀ a ha
  obtain ⟨⟨r, r'⟩, rfl⟩ := B.joint.surjective t
  obtain ⟨⟨u, u'⟩, rfl⟩ := B'.joint.surjective v
  refine ⟨fun hno => ?_, fun hso => ?_⟩
  · by_cases hru : u = r
    · subst hru
      have hf0 : f.component r' u' = 0 :=
        (hcomp r' u').1 fun h => hno ((B.sameOuter_joint_iff B' u u r' u').2 ⟨rfl, h⟩)
      refine linearMap_ext_joinMap (B.webUnion u r') (D.hasIntegralSplitting_resolution N u)
        (D₁.hasIntegralSplitting_resolution N r') fun x y => ?_
      rw [comp, hf0]
      simp
    · exact zero r u r' u' hru
  obtain ⟨rfl, hso'⟩ := (B.sameOuter_joint_iff B' r u r' u').1 hso
  obtain ⟨W, hW, ef⟩ := (hcomp r' u').2 hso'
  obtain ⟨hcl, hcl', hout⟩ := resolution_facts hA r' u'
  obtain ⟨M, hM, hjoin⟩ := exists_isRealizedBy_beside hright hA.1 hcl hcl' (hout hso')
    (B.webUnion r r') (B'.webUnion r u') hW
  rw [sandwichTerm_resolution_congr hA _ (hinD r') (hinE u')] at hM
  refine ⟨M, hM, linearMap_ext_joinMap (B.webUnion r r') (D.hasIntegralSplitting_resolution N r)
    (D₁.hasIntegralSplitting_resolution N r') fun x y => ?_⟩
  rw [comp, ef, hjoin]

end FurtherProofs.SplitProduct.Beside

end
