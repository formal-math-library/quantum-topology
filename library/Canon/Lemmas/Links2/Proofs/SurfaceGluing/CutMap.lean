/-
Surface gluings are cut maps.
-/
import Canon.Lemmas.Links2.Proofs.SurfaceGluing.Edges
import Canon.Lemmas.Skein.Cut.Basic

/-!
# The projection of a surface gluing is a cut map

The pieces of a surface gluing are obtained from the surface by cutting it along the cuts, in the
sense of the library.

## Main results

* `Published2.Links.SurfaceGluing.isCutMap`: the projection of the pieces is a cut map.
-/

noncomputable section

open Set Function Canon FieldTheoryResults.RTDefect
open scoped Manifold ContDiff Topology

namespace Published2.Links.SurfaceGluing

variable {S : MarkedSurface} (G : SurfaceGluing S)

theorem isLocalDiffeomorph_sheet (k : Fin G.numPieces) :
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (sheet G k) :=
  isLocalDiffeomorph_sigmaMk (fun k => (G.piece k).punctured) (𝓡∂ 2) k

variable {G}

theorem mem_boundary_sheet_iff {k : Fin G.numPieces} {x : (G.piece k).punctured} :
    sheet G k x ∈ (𝓡∂ 2).boundary (Sheets G) ↔ x ∈ (𝓡∂ 2).boundary (G.piece k).punctured :=
  ((isLocalDiffeomorph_sheet G k x).isBoundaryPoint_iff (by simp)).symm

theorem contMDiff_sheetsProj : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (sheetsProj G) := by
  rintro ⟨k, x⟩
  have h := isLocalDiffeomorph_sheet G k x
  refine ContMDiffAt.congr_of_eventuallyEq
    (((G.proj_contMDiff k) (h.localInverse (sheet G k x))).comp _ h.localInverse_contMDiffAt) ?_
  filter_upwards [h.localInverse_eventuallyEq_right] with z hz
  exact (congrArg (sheetsProj G) hz).symm

theorem mfderiv_sheetsProj (k : Fin G.numPieces) (x : (G.piece k).punctured) :
    Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (sheetsProj G) (sheet G k x)) := by
  have h := isLocalDiffeomorph_sheet G k x
  have hcomp : mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.proj k) x =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (sheetsProj G) (sheet G k x)).comp
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (sheet G k) x) :=
    mfderiv_comp x (contMDiff_sheetsProj.mdifferentiableAt (by simp))
      (h.mdifferentiableAt (by simp))
  have h1 : Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.proj k) x) := (G.proj_orientation k x).bijective
  rw [hcomp] at h1
  exact (Bijective.of_comp_iff _ (h.mfderivToContinuousLinearEquiv (by simp)).bijective).1 h1

/-- Over a cut lie boundary points. -/
theorem mem_boundary_of_notMem_offCut {x : Sheets G} (hx : sheetsProj G x ∉ G.offCut) :
    x ∈ (𝓡∂ 2).boundary (Sheets G) := by
  obtain ⟨k, x⟩ := x
  obtain ⟨c, hc⟩ : ∃ c, (G.proj k x : S.carrier) ∈ (G.cutArc c).inner := not_forall_not.1 hx
  exact mem_boundary_sheet_iff.2 ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
    ((G.fibre_cut (G.proj k x) ⟨c, hc⟩).2 ⟨k, x⟩ rfl))

/-- The cuts consist of interior points. -/
theorem notMem_boundary_of_notMem_offCut {y : S.punctured} (hy : y ∉ G.offCut) :
    y ∉ (𝓡∂ 2).boundary S.punctured := by
  obtain ⟨c, hc⟩ : ∃ c, (y : S.carrier) ∈ (G.cutArc c).inner := not_forall_not.1 hy
  exact fun h => (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (G.cutArc_isInterior c hc)
    ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 h)

variable (G)

/-- **The projection of a surface gluing is a cut map.** -/
theorem isCutMap : Skein.IsCutMap (sheetsProj G) G.offCutᶜ where
  contMDiff := contMDiff_sheetsProj
  injective_mfderiv := fun ⟨k, x⟩ => (mfderiv_sheetsProj k x).injective
  surjective := G.isQuotientMap.surjective
  isClosedMap := G.isClosedMap_proj
  isClosed_wall := G.isOpen_offCut.isClosed_compl
  mem_wall_iff := fun ⟨k, x⟩ => by
    refine ⟨fun h => ⟨mem_boundary_of_notMem_offCut h, notMem_boundary_of_notMem_offCut h⟩,
      fun ⟨h, h'⟩ hx => h' ?_⟩
    exact SurfaceGluing.isBoundaryPoint_proj (mem_boundary_sheet_iff.1 h) hx
  mem_boundary := fun ⟨k, x⟩ h => by
    by_contra hn
    have h1 := G.isInteriorPoint_proj (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2
      fun hb => hn (mem_boundary_sheet_iff.2 hb))
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 h1 h
  eq_of_eq := fun x y h => by
    by_cases hx : sheetsProj G x ∈ G.offCut
    · exact .inl (SurfaceGluing.eq_of_proj_eq h hx)
    · exact .inr hx
  fibre_le_two := fun x y z hxy hyz => by
    by_cases hx : sheetsProj G x ∈ G.offCut
    · exact .inl (SurfaceGluing.eq_of_proj_eq hxy hx)
    obtain ⟨c, hc⟩ : ∃ c, (sheetsProj G x : S.carrier) ∈ (G.cutArc c).inner := not_forall_not.1 hx
    obtain ⟨γ, σ, hγ, hr, -, hσγ, -, hσ⟩ := exists_edges G c
    have hxγ : sheetsProj G x ∈ range γ := hr ▸ hc
    obtain ⟨ε₁, s₁, rfl⟩ := hσ x hxγ
    obtain ⟨ε₂, s₂, rfl⟩ := hσ y (hxy ▸ hxγ :)
    obtain ⟨ε₃, s₃, rfl⟩ := hσ z (hyz ▸ hxy ▸ hxγ :)
    obtain rfl : s₁ = s₂ := hγ.injective ((hσγ _ _).symm.trans (hxy.trans (hσγ _ _)))
    obtain rfl : s₁ = s₃ := hγ.injective ((hσγ _ _).symm.trans (hyz.trans (hσγ _ _)))
    cases ε₁ <;> cases ε₂ <;> cases ε₃ <;> simp
  eq_of_mem_component := fun x y h hy => by
    by_cases hx : sheetsProj G x ∈ G.offCut
    · exact SurfaceGluing.eq_of_proj_eq h hx
    obtain ⟨c, hc⟩ : ∃ c, (sheetsProj G x : S.carrier) ∈ (G.cutArc c).inner := not_forall_not.1 hx
    obtain ⟨γ, σ, hγ, hr, hσc, hσγ, hne, hσ⟩ := exists_edges G c
    have hmem : ∀ z, z ∈ range γ ↔ (z : S.carrier) ∈ (G.cutArc c).inner := fun z => by rw [hr]; rfl
    -- the boundary component lies over the cut
    set C := connectedComponentIn ((𝓡∂ 2).boundary (Sheets G)) x with hC
    have hxB : x ∈ (𝓡∂ 2).boundary (Sheets G) := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
    have hCB : C ⊆ (𝓡∂ 2).boundary (Sheets G) := connectedComponentIn_subset _ _
    have hpc : IsPreconnected C := isPreconnected_connectedComponentIn
    have hcont := (contMDiff_sheetsProj (G := G)).continuous
    have hγcl : IsClosed (range γ) := hr ▸ G.isClosed_preimage_inner c
    have hCγ : ∀ z ∈ C, sheetsProj G z ∈ range γ := by
      intro z hz
      by_contra hzγ
      let D : Set S.punctured := (𝓡∂ 2).boundary S.punctured ∪
        ⋃ d ∈ ({c}ᶜ : Set (Fin G.numCuts)), Subtype.val ⁻¹' (G.cutArc d).inner
      have hD : IsClosed D := ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).union
        ((toFinite _).isClosed_biUnion fun d _ => G.isClosed_preimage_inner d)
      have hCD : ∀ w ∈ C, sheetsProj G w ∈ range γ ∨ sheetsProj G w ∈ D := by
        rintro ⟨k, w⟩ hw
        by_cases hwo : sheetsProj G ⟨k, w⟩ ∈ G.offCut
        · exact .inr (.inl (SurfaceGluing.isBoundaryPoint_proj (mem_boundary_sheet_iff.1 (hCB hw))
            hwo))
        obtain ⟨d, hd⟩ := not_forall_not.1 hwo
        by_cases hdc : d = c
        · subst hdc
          exact .inl ((hmem _).2 hd)
        · exact .inr (.inr (mem_iUnion₂.2 ⟨d, hdc, hd⟩))
      obtain ⟨w, -, hw₁, hw₂⟩ := isPreconnected_closed_iff.1 hpc _ _ (hγcl.preimage hcont)
        (hD.preimage hcont) hCD ⟨x, mem_connectedComponentIn hxB, (hmem _).2 hc⟩
        ⟨z, hz, (hCD z hz).resolve_left hzγ⟩
      rcases hw₂ with h₂ | h₂
      · exact notMem_boundary_of_notMem_offCut (fun h => h c ((hmem _).1 hw₁)) h₂
      · obtain ⟨d, hd, hwd⟩ := mem_iUnion₂.1 h₂
        exact (G.cutArc_disjoint hd).notMem_of_mem_left hwd ((hmem _).1 hw₁)
    -- the two edges are closed and disjoint
    have hcl : ∀ ε, IsClosed (range (σ ε)) := fun ε =>
      (isProperMap_of_comp_of_t2 (hσc ε) hcont (by
        rw [show sheetsProj G ∘ σ ε = γ from funext (hσγ ε)]
        exact Topology.IsClosedEmbedding.isProperMap ⟨hγ, hγcl⟩)).isClosedMap.isClosed_range
    have hdis : Disjoint (range (σ false)) (range (σ true)) := by
      rw [disjoint_left]
      rintro _ ⟨s, rfl⟩ ⟨s', hs⟩
      obtain rfl : s' = s := hγ.injective ((hσγ _ _).symm.trans ((congrArg _ hs).trans (hσγ _ _)))
      exact hne _ hs.symm
    obtain ⟨ε, hε⟩ : ∃ ε, C ⊆ range (σ ε) := by
      refine (isPreconnected_iff_subset_of_disjoint_closed.1 hpc _ _ (hcl false) (hcl true)
        (fun z hz => ?_) (by rw [hdis.inter_eq, inter_empty])).elim (⟨false, ·⟩) (⟨true, ·⟩)
      obtain ⟨ε, s, rfl⟩ := hσ z (hCγ z hz)
      cases ε
      exacts [.inl (mem_range_self s), .inr (mem_range_self s)]
    obtain ⟨s, rfl⟩ := hε (mem_connectedComponentIn hxB)
    obtain ⟨s', rfl⟩ := hε hy
    exact congrArg (σ ε) (hγ.injective ((hσγ _ _).symm.trans (h.trans (hσγ _ _))))

end Published2.Links.SurfaceGluing
