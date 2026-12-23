/-
The flat map of the product piece over a disc.
-/
import Canon.Lemmas.FloerLinks.FlatMap.FlatUnique
import Canon.Lemmas.FloerLinks.FlatMap.Levels
import Canon.Lemmas.FloerLinks.Window.OutsideLinear

/-!
# Products over a disc

The identity of the complex of a diagram without crossings in a disc is the flat map of the
product of the segments in the disc with the interval.

## Main results

* `FloerLinks.FlatMap.exists_isFlatMap_product`: the product piece and its map.
-/

noncomputable section

open GlFoam FoamCat Set

namespace FloerLinks.FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}

/-- A diagram that fits the disc agrees outside it with itself. -/
theorem agreeOutside_refl (hU : StrictConvex ℝ U) (hUc : IsCompact U)
    (hint : (interior U).Nonempty) (hDu : D.IsUncoloured) (hD : FitsDisc D U m) :
    AgreeOutside D D U m :=
  ⟨hU, hUc, hint, hDu, hDu, hD, hD, rfl, fun c c' e _ => by
    obtain rfl : c = c' := Fin.ext e
    exact ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **The product over the segments in a disc is the flat piece of the identity.** -/
theorem exists_isFlatMap_product (N : ℕ) (hU : StrictConvex ℝ U) (hUc : IsCompact U)
    (hint : (interior U).Nonempty) (hDu : D.IsUncoloured) (hD : FitsDisc D U m)
    (hm : D.numCrossings = m) :
    ∃ T : LocalTerm N, IsFlatMap U T (FoamKom.identity N D) ∧
      T.support = discSupport D U ×ˢ Icc (0 : ℝ) 1 := by
  classical
  subst hm
  have hself : SameInside D D U D.numCrossings D.numCrossings :=
    ⟨rfl, rfl, fun c c' hc _ => absurd c.isLt (not_lt.2 hc)⟩
  have hclear := fun r => isClearOutside_resolution hU.convex hint hD
    (hasClearSegments_of_strictConvex hU hD) r
  have hinner := fun r t : D.State => innerSegments_resolution_congr hU.convex hint hDu hDu hself hD
    hD r t fun i => by simp [innerState]
  let r₀ : D.State := fun _ => 0
  let T : LocalTerm N := (1, localPieces U (productFoam (D.resolution r₀)), [])
  have hT : ∀ r, T.pieces = localPieces U (productFoam (D.resolution r)) := fun r =>
    localPieces_productFoam_congr (hclear r₀) (hclear r) (hinner r₀ r)
  have hW := fun r => isWallsOutside_productFoam hU.convex (hclear r)
  refine ⟨T, ⟨D.numCrossings, agreeOutside_refl hU hUc hint hDu hD, rfl, rfl, rfl, rfl,
    thickness_localPieces_productFoam (hclear r₀)
      (fun e => thickness_of_inner hU.convex hint hDu hD r₀ e), fun r r' => ⟨fun hne => ?_,
      fun h => ?_⟩⟩, ?_⟩
  · rw [Window.component_identity, dif_neg]
    rintro rfl
    exact hne fun c c' e _ => by rw [Fin.ext e]
  · obtain rfl : r = r' := state_eq_of_sameOuter rfl le_rfl
      (fun c c' e _ => by rw [Fin.ext e]) h
    exact ⟨productFoam (D.resolution r), isRealizedBy_of_localPieces T rfl (hT r) (hW r)
      (isUndecorated_productFoam _), by
        rw [Window.component_identity, dif_pos rfl, foamMap_productFoam]⟩
  rw [support_eq_closure hU (hW r₀) (hT r₀), foamSupport_productFoam]
  set Γ := D.resolution r₀
  have hback : ∀ q ∈ interior U, q ∈ webSupport Γ → q ∈ discSupport D U := fun q hq hw => by
    obtain ⟨e, he⟩ := mem_iUnion.1 hw
    rcases hclear r₀ e with hin | hout
    · exact mem_iUnion₂.2
        ⟨_, mem_discSegments_of_resolution hU.convex hint hD r₀ e hin.1 hin.2, he⟩
    · exact absurd ⟨he, hq⟩ (Set.eq_empty_iff_forall_notMem.1 hout.1 q)
  refine Subset.antisymm (closure_minimal (fun x hx => ⟨hback _ hx.2.1 hx.1.1, hx.1.2⟩) ?_) ?_
  · refine IsClosed.prod ?_ isClosed_Icc
    exact Set.Finite.isClosed_biUnion ((Set.finite_range fun e => (D.tail e, D.head e)).subset
      fun x ⟨e, _, hx⟩ => ⟨e, hx.symm⟩) fun s _ => by
        rw [← convexHull_pair]
        exact ((finite_singleton _).insert _).isClosed_convexHull (𝕜 := ℝ)
  · rintro ⟨q, z⟩ ⟨hq, hz⟩
    obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.1 hq
    obtain ⟨e, he₁, he₂⟩ := exists_resolution_of_discSegments hU.convex hint hDu hD r₀ hs
    have hopen : openSegment ℝ s.1 s.2 ×ˢ {z} ⊆
        webSupport Γ ×ˢ Icc (0 : ℝ) 1 ∩ interior U ×ˢ univ := by
      rintro ⟨p, w⟩ ⟨hp, rfl⟩
      obtain ⟨g, ⟨ht, hh⟩, rfl⟩ := hs
      exact ⟨⟨mem_iUnion.2 ⟨e, by rw [he₁, he₂]; exact openSegment_subset_segment ℝ _ _ hp⟩, hz⟩,
        hU.openSegment_subset ht hh (D.tail_ne_head g) hp, trivial⟩
    refine closure_mono hopen ?_
    rw [closure_prod_eq, closure_openSegment, closure_singleton]
    exact ⟨hqs, rfl⟩

end FloerLinks.FlatMap
