/-
Hyperbolic structures without boundary as atlases of half-space charts.
-/
import Canon.Hyperbolic.Completion
import Canon.Hyperbolic.GeodesicBoundary.PathMetric
import Canon.Lemmas.GeodesicBoundary.Planes
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Topology.Variation.LocalIsometry

/-!
# Hyperbolic 3-manifolds without boundary

A hyperbolic structure on a 3-manifold without boundary is a structure with totally geodesic
boundary whose boundary is empty: its charts, restricted until their images lie in half-spaces, are
half-space charts.  A developing map of the structure is one of this atlas, and the two path
distances agree.

## Main results

* `ComparisonTheorems.GeodesicBoundary.exists_atlas_of_hyperbolicStructure`: the atlas.
* `ComparisonTheorems.GeodesicBoundary.exists_atlas_of_developingPair`: its developing maps and distance.
-/

open Set Filter Topology Hyperbolic

namespace ComparisonTheorems.GeodesicBoundary

variable {X : Type*} [TopologicalSpace X]

/-- **A hyperbolic structure without boundary** is given by half-space charts: there is an atlas of
half-space charts with empty boundary, each a restriction of a chart of the structure. -/
theorem exists_atlas_of_hyperbolicStructure (H : HyperbolicStructure X) :
    ∃ S : Atlas X, S.boundary = ∅ ∧
      ∀ ψ ∈ S.atlas, ∃ φ ∈ H.atlas, ψ.source ⊆ φ.source ∧ ∀ x, ψ x = φ x := by
  -- the restriction of a chart to the part that it maps into the interior of a half-space
  let r (φ : OpenPartialHomeomorph X UpperHalfSpace) (g : H3 ≃ᵢ H3) :
      OpenPartialHomeomorph X UpperHalfSpace :=
    (φ.symm.restrOpen (interior (g '' side)) isOpen_interior).symm
  have ht (φ g) : (r φ g).target = φ.target ∩ interior (g '' side) := rfl
  have hs (φ g) : (r φ g).source ⊆ φ.source := fun x hx => hx.1
  have hr (φ g) : ⇑(r φ g) = φ := rfl
  have hsub (φ g) : (r φ g).target ⊆ g '' side := fun x hx => interior_subset hx.2
  let S : Atlas X :=
    { atlas := {ψ | ∃ φ ∈ H.atlas, ∃ g, ψ = (r φ g).toPartialEquiv}
      isOpen_source := by
        rintro _ ⟨φ, -, g, rfl⟩
        exact (r φ g).open_source
      continuousOn := by
        rintro _ ⟨φ, -, g, rfl⟩
        exact (r φ g).continuousOn
      continuousOn_symm := by
        rintro _ ⟨φ, -, g, rfl⟩
        exact (r φ g).continuousOn_symm
      exists_mem_source := fun x => by
        obtain ⟨φ, hφ, hx⟩ := H.exists_mem_atlas x
        obtain ⟨s, hs, b, hg⟩ := UpperHalfSpace.exists_similarity_apply_eq
          (UpperHalfSpace.mk 1 1 one_pos) (φ x)
        set g := UpperHalfSpace.similarity (LinearIsometryEquiv.refl ℝ ℂ) s hs b
        refine ⟨_, ⟨φ, hφ, g, rfl⟩, hx, mem_interior_iff_mem_nhds.2 ?_⟩
        change g '' side ∈ 𝓝 (φ x)
        rw [← hg]
        exact g.toHomeomorph.isOpenMap.image_mem_nhds
          (side_mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp))
      transition := by
        rintro _ ⟨φ, hφ, g, rfl⟩ _ ⟨φ', hφ', g', rfl⟩ x hx
        exact H.compatible φ hφ φ' hφ' x ⟨hs φ g hx.1, hs φ' g' hx.2⟩
      exists_halfSpace := by
        rintro _ ⟨φ, -, g, rfl⟩
        exact ⟨g '' side, ⟨g, rfl⟩, (r φ g).target, (r φ g).open_target,
          (inter_eq_self_of_subset_left (hsub φ g)).symm⟩ }
  refine ⟨S, eq_empty_of_forall_notMem ?_, ?_⟩
  · rintro x ⟨_, ⟨φ, -, g, rfl⟩, hx, P, -, ⟨U, -, hU⟩, hf⟩
    refine hf.2 (mem_interior_iff_mem_nhds.2 (mem_of_superset
      ((r φ g).open_target.mem_nhds ((r φ g).map_source hx)) ?_))
    exact hU.subset.trans inter_subset_right
  · rintro _ ⟨φ, hφ, g, rfl⟩
    exact ⟨φ, hφ, hs φ g, fun x => rfl⟩

variable {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- **Hyperbolic 3-manifolds without boundary.** A hyperbolic structure with a developing map is an
atlas of half-space charts with empty boundary, which has the same developing map and the same
distance. -/
theorem exists_atlas_of_developingPair (P : DevelopingPair e) :
    ∃ S : Atlas X, S.boundary = ∅ ∧
      S.IsDevelopment ⟨fun p => e.symm (Quotient.mk _ p),
        P.isQuotientCoveringMap_proj.continuous⟩ P.dev ∧
      ∀ x y, S.pathEDist (.id X) x y = P.hyperbolicEDist x y := by
  obtain ⟨S, hS, hH⟩ := exists_atlas_of_hyperbolicStructure P.toHyperbolicStructure
  have hdev : S.IsDevelopment ⟨fun p => e.symm (Quotient.mk _ p),
      P.isQuotientCoveringMap_proj.continuous⟩ P.dev := by
    intro p ψ hψ hp
    obtain ⟨φ, hφ, hsub, h⟩ := hH ψ hψ
    obtain ⟨g, hg⟩ := P.dev_eventuallyEq φ hφ p (hsub hp)
    refine ⟨g, hg.mono fun q hq => hq.trans ?_⟩
    rw [← h]
    rfl
  refine ⟨S, hS, hdev, fun x y => le_antisymm ?_ ?_⟩
  · refine le_iInf fun a => le_iInf fun h0 => le_iInf fun h1 => ?_
    let γ : Path x y := ⟨⟨fun t => e.symm (Quotient.mk _ (a t)),
      P.isQuotientCoveringMap_proj.continuous.comp a.continuous⟩, h0, h1⟩
    refine iInf_le_of_le γ (iInf_le_of_le (fun t => P.dev (a t)) (iInf_le _ fun t ψ hψ ht => ?_))
    obtain ⟨g, hg⟩ := hdev (a t) ψ hψ ht
    exact ⟨g, a.continuous.continuousAt.eventually hg⟩
  · refine le_iInf fun γ => le_iInf fun δ => le_iInf fun hδ => ?_
    have hπ := P.isQuotientCoveringMap_proj
    obtain ⟨p, hp⟩ := hπ.surjective x
    -- both the development and the developed lift are charts after the path, up to isometries
    let c := hπ.isCoveringMap.liftPath γ p (γ.source.trans hp.symm)
    have hc (t) : e.symm (Quotient.mk _ (c t)) = γ t :=
      congrFun (hπ.isCoveringMap.liftPath_lifts γ p (γ.source.trans hp.symm)) t
    refine (iInf_le_of_le c (iInf_le_of_le ((hc 0).trans γ.source)
      (iInf_le _ ((hc 1).trans γ.target)))).trans
      (eVariationOn_univ_le_of_eventually_edist_le fun t => ?_)
    obtain ⟨ψ, hψ, ht⟩ := S.exists_mem_source (γ t)
    obtain ⟨g, hg⟩ := hδ t ψ hψ ht
    obtain ⟨g', hg'⟩ := hdev (c t) ψ hψ (show e.symm (Quotient.mk _ (c t)) ∈ _ from hc t ▸ ht)
    refine ⟨_, inter_mem hg (c.continuous.continuousAt.eventually hg'), fun s hs s' hs' => ?_⟩
    have h (s) (hs : P.dev (c s) = g' • ψ (e.symm (Quotient.mk _ (c s)))) :
        P.dev (c s) = g' (ψ (γ s)) := hs.trans (by rw [hc]; rfl)
    have k (s) (hs : δ s = g • ψ (γ s)) : δ s = g (ψ (γ s)) := hs
    rw [h s hs.2, h s' hs'.2, k s hs.1, k s' hs'.1, g.edist_eq, g'.edist_eq]

end ComparisonTheorems.GeodesicBoundary
