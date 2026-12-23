/-
A homeomorphism of compact surfaces made smooth away from a closed set.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.SurfaceSmoothing
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Relative smoothing of homeomorphisms of surfaces

A homeomorphism of compact surfaces that is a local diffeomorphism at the points of a closed set
agrees near this set with a diffeomorphism.

Route: on the complement of the set the homeomorphism is made regular by a motion with compact
support, `BorderedFloer.exists_compact_motion_localDiffeomorphAt`.

## Main results

* `FurtherProofs.exists_diffeomorph_eventuallyEq`.
-/

open Set Function Filter Topology BorderedFloer
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E2 X]
  [IsManifold (𝓡 2) ∞ X] [TopologicalSpace Y] [ChartedSpace E2 Y] [IsManifold (𝓡 2) ∞ Y]

/-- **Relative smoothing.** -/
theorem exists_diffeomorph_eventuallyEq (b : X ≃ₜ Y) {K : Set X} (hK : IsClosed K)
    (hreg : ∀ x ∈ K, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ b x) :
    ∃ g : X ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y, ∀ᶠ x in 𝓝ˢ K, g x = b x := by
  have : T2Space Y := b.t2Space
  have hR : IsOpen {x | IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ b x} :=
    isOpen_iff_mem_nhds.2 fun x ⟨Φ, hx, hΦ⟩ =>
      mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  obtain ⟨N, hN, hKN, hNR⟩ := exists_compact_between hK.isCompact hR hreg
  -- the rest of the surface
  let U : TopologicalSpace.Opens X := ⟨Kᶜ, hK.isOpen_compl⟩
  let W : TopologicalSpace.Opens Y := ⟨b.symm ⁻¹' Kᶜ, hK.isOpen_compl.preimage b.symm.continuous⟩
  have : LocallyCompactSpace U := U.2.locallyCompactSpace
  let b' : U ≃ₜ W := b.subtype fun x => by
    show x ∈ Kᶜ ↔ b.symm (b x) ∈ Kᶜ
    rw [b.symm_apply_apply]
  have hval : ∀ x : U, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (Subtype.val : U → X) x :=
    Manifold.isLocalDiffeomorph_subtype_val U
  obtain ⟨T, Q, hQ, hT, hTb, hT0, hTQ, hTd⟩ :=
    exists_compact_motion_localDiffeomorphAt (J := 𝓡 2) b' (K := Subtype.val ⁻¹' N)
      (C := Subtype.val ⁻¹' (interior N)ᶜ) (hN.isClosed.preimage continuous_subtype_val)
      (fun x hx => Manifold.isLocalDiffeomorphAt_of_comp_left (j := (Subtype.val : W → Y))
        Subtype.val_injective (Manifold.isLocalDiffeomorph_subtype_val W _)
        ((hval x).comp (K := 𝓡 2) (P := Y) (hNR hx)))
      (IsEmbedding.subtypeVal.isCompact_iff.2 (by
        rw [image_preimage_eq_of_subset fun x hx => ⟨⟨x, fun h => hx (hKN h)⟩, rfl⟩]
        exact isOpen_interior.isClosed_compl.isCompact))
      (fun x _ => by
        obtain ⟨c, hc⟩ := Port.exists_complexChart x
        obtain ⟨V, hV, -, hVc⟩ := local_compact_nhds (c.open_source.mem_nhds hc)
        let e := c.toOpenPartialHomeomorph.restrOpen (interior V) isOpen_interior
        exact ⟨{ toPartialEquiv := e.toPartialEquiv
                 open_source := e.open_source
                 open_target := e.open_target
                 contMDiffOn_toFun := c.contMDiffOn_toFun.mono fun _ h => h.1
                 contMDiffOn_invFun := c.contMDiffOn_invFun.mono fun _ h => h.1 },
          ⟨hc, mem_interior_iff_mem_nhds.2 hV⟩,
          hVc.of_isClosed_subset isClosed_closure (closure_minimal
            (fun _ h => interior_subset h.2) hVc.isClosed)⟩)
      fun x _ => Port.exists_complexChart (b' x)
  obtain ⟨H, hH, hHg, hHout⟩ := exists_motion_extend U.2.isOpenEmbedding_subtypeVal hT hTb hQ hTQ
  have hfix : ∀ᶠ x in 𝓝ˢ K, H 1 x = x :=
    mem_of_superset ((hQ.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhdsSet.2
      fun x hx => by rintro ⟨y, -, rfl⟩; exact y.2 hx) fun x hx => hHout 1 x hx
  have hloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ((H 1).trans b) := fun x => by
    by_cases hx : x ∈ K
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hreg x hx) ?_
      filter_upwards [hfix.filter_mono (nhds_le_nhdsSet hx)] with y hy
      exact (congrArg b hy).symm
    · refine Manifold.isLocalDiffeomorphAt_of_comp_right (hval ⟨x, hx⟩) ?_
      have h := (hTd ⟨x, hx⟩ ((em (x ∈ N)).imp id fun h h' => h (interior_subset h'))).comp
        (K := 𝓡 2) (P := Y) (Manifold.isLocalDiffeomorph_subtype_val W _)
      exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h
        (Eventually.of_forall fun y => congrArg b (hHg 1 y).symm)
  exact ⟨hloc.diffeomorphOfBijective ((H 1).trans b).bijective, hfix.mono fun x hx => congrArg b hx⟩

end FurtherProofs

end
