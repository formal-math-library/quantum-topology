/-
Closed sets between the components of a link, in the circle closures of the link.
-/
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CircleClosure

/-!
# A sphere between the components of a link does not separate a circle closure

A sphere between the components of a link separates the 3-sphere.  In a circle closure of the link
it no longer does, not even together with the surface: both sides reach the part on which the circle
acts.

## Main statement

* `InstantonKnot.IsCircleClosure.isPathConnected_diff`: the circle closure less the surface and the
  sphere is path connected.
-/

open scoped Manifold
open Set Knot

namespace FurtherProofs.InstantonKnot

/-- A sphere `S` between the components of a link does not separate a circle closure, nor does it
together with the surface. -/
theorem IsCircleClosure.isPathConnected_diff {n : ℕ}
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L} {A : Marked}
    {incl : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → A.Y} {act : Circle → A.Y → A.Y}
    (h : IsCircleClosure (Manifold.sphereOrientation 3) T A incl act)
    {S U V : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hS : IsClosed S)
    (hST : S ⊆ interior T.exterior) (hUV : U ∪ V = Sᶜ) (hUc : IsPreconnected U)
    (hVc : IsPreconnected V) (hUL : (U ∩ L.carrier).Nonempty) (hVL : (V ∩ L.carrier).Nonempty) :
    IsPathConnected ({y | A.surface y ≠ 1} \ incl '' S) := by
  have hc := h.isConnected_diff
  set W := (incl '' T.exterior)ᶜ \ {y | A.surface y = 1}
  set X := {y | A.surface y ≠ 1} \ incl '' S
  have hL : ∀ x ∈ L.carrier, x ∉ T.exterior := fun x hx hxT => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact hxT (mem_iUnion.2 ⟨i, (t, 0), ⟨mem_univ _, by simp⟩, T.core i t⟩)
  have hSL : ∀ x ∈ S, x ∉ L.carrier := fun x hx hxL => hL x hxL (interior_subset (hST hx))
  have hLo : IsOpen L.carrierᶜ := L.isClosed_carrier.isOpen_compl
  have hi : ContinuousOn incl L.carrierᶜ := fun x hx =>
    (h.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hs : IsOpen {y | A.surface y ≠ 1} :=
    isOpen_ne_fun A.contMDiff_surface.continuous continuous_const
  have hX : IsOpen X := hs.sdiff (hS.isCompact.image_of_continuousOn (hi.mono hSL)).isClosed
  have hWX : W ⊆ X := fun y hy =>
    ⟨hy.2, fun hyS => hy.1 (image_mono (hST.trans interior_subset) hyS)⟩
  have hmem : ∀ x ∉ S, x ∉ L.carrier → A.surface (incl x) ≠ 1 → incl x ∈ X := by
    refine fun x hx hxL hx1 => ⟨hx1, ?_⟩
    rintro ⟨x', hx', he⟩
    exact hx (h.injOn (hSL x' hx') hxL he ▸ hx')
  -- an open and closed part of `X` that contains `W` is all of `X`
  have key : ∀ O O' : Set A.Y, IsOpen O → IsOpen O' → X ⊆ O ∪ O' → X ∩ (O ∩ O') = ∅ → W ⊆ O →
      X ⊆ O := by
    intro O O' hO hO' hsub hdis hWO
    have hside : ∀ B ⊆ Sᶜ, IsPreconnected B → (B ∩ L.carrier).Nonempty → ∀ x ∈ B, x ∈ T.exterior →
        incl x ∈ O := by
      intro B hBS hB hBL x hxB hxT
      by_contra hxO
      have hB' : ∀ z ∈ B, z ∈ T.exterior → incl z ∈ O ∪ O' ∧ A.surface (incl z) ≠ 1 := by
        intro z hz hzT
        have hz1 : A.surface (incl z) ≠ 1 := by
          rw [h.surface_incl z hzT]
          norm_num
        exact ⟨hsub (hmem z (hBS hz) (fun hzL => hL z hzL hzT) hz1), hz1⟩
      obtain ⟨z, hz, hzO, hzL, hzO', hz1⟩ := hB (T.openTube ∪ L.carrierᶜ ∩ incl ⁻¹' O)
        (L.carrierᶜ ∩ incl ⁻¹' (O' ∩ {y | A.surface y ≠ 1}))
        (T.isOpen_openTube.union (hi.isOpen_inter_preimage hLo hO))
        (hi.isOpen_inter_preimage hLo (hO'.inter hs))
        (fun z hz => by
          by_cases hzT : z ∈ T.exterior
          · have hzL : z ∈ L.carrierᶜ := fun hzL => hL z hzL hzT
            obtain ⟨hzO | hzO, hz1⟩ := hB' z hz hzT
            exacts [Or.inl (Or.inr ⟨hzL, hzO⟩), Or.inr ⟨hzL, hzO, hz1⟩]
          · exact Or.inl (Or.inl (not_not.1 hzT)))
        (hBL.mono fun z hz => ⟨hz.1, Or.inl (not_not.1 (hL z hz.2))⟩)
        ⟨x, hxB, fun hxL => hL x hxL hxT, (hB' x hxB hxT).1.resolve_left hxO, (hB' x hxB hxT).2⟩
      refine hdis.subset ⟨hmem z (hBS hz) hzL hz1, ?_, hzO'⟩
      obtain hzT | hzO := hzO
      · refine hWO ⟨?_, hz1⟩
        rintro ⟨z', hz', he⟩
        exact (h.injOn (fun hL' => hL z' hL' hz') hzL he ▸ hz') hzT
      · exact hzO.2
    rintro y ⟨hy1, hyS⟩
    by_cases hy : y ∈ incl '' T.exterior
    · obtain ⟨x, hxT, rfl⟩ := hy
      obtain hx | hx : x ∈ U ∪ V := hUV ▸ fun hxS => hyS ⟨x, hxS, rfl⟩
      · exact hside U (hUV ▸ subset_union_left) hUc hUL x hx hxT
      · exact hside V (hUV ▸ subset_union_right) hVc hVL x hx hxT
    · exact hWO ⟨hy, hy1⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) A.Y
  refine hX.isConnected_iff_isPathConnected.1 ⟨hc.nonempty.mono hWX,
    isPreconnected_iff_subset_of_disjoint.2 fun O O' hO hO' hsub hdis => ?_⟩
  obtain hWO | hWO := isPreconnected_iff_subset_of_disjoint.1 hc.isPreconnected O O' hO hO'
    (hWX.trans hsub) (subset_eq_empty (inter_subset_inter_left _ hWX) hdis)
  · exact Or.inl (key O O' hO hO' hsub hdis hWO)
  · exact Or.inr (key O' O hO' hO (by rwa [union_comm]) (by rwa [inter_comm O' O]) hWO)

end FurtherProofs.InstantonKnot
