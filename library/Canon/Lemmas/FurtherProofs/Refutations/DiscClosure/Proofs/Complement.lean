/-
The complement of a sphere and of the surface in a closure by a disc.
-/
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.FurtherProofs.Refutations.DiscClosure.Proofs.SideMap

/-!
# A complement in a closure

The closure of a sutured manifold is cut along its surface, along the middle of the product piece
and along a surface in the sutured manifold that meets the boundary in the sutures.  What is left is
connected if the sutured manifold is connected off this surface.

## Main definitions

* `FurtherProofs.DiscClosure.middle`: the middle of the product piece and the surface.

## Main results

* `FurtherProofs.DiscClosure.isConnected_compl`: the complement is connected.
-/

open Set Function Topology Filter Sutured FurtherProofs.InstantonKnot
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DiscClosure

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o₀ : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {e : M → N}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {C : γ.Closure oY} {Z : Set N}

/-- The middle of the product piece and a surface in the sutured manifold. -/
def middle (C : γ.Closure oY) (h : N → ℝ) (e : M → N) (Z : Set N) : Set Y :=
  C.inclT '' {p | (p.1 : ℝ) = 0} ∪ sideMap C e '' {y | 0 ≤ h y ∧ y ∈ Z}

/-- The points of the product piece that lie on the middle. -/
theorem inclT_mem_middle_iff (hc : γ.IsSideCopy o₀ h s e) (hZ : ∀ y ∈ Z, h y = 0 → s y = 0)
    {t : Icc (-1 : ℝ) 1} (ht : |(t : ℝ)| < 1) {q : C.T} :
    C.inclT (t, q) ∈ middle C h e Z ↔ (t : ℝ) = 0 := by
  refine ⟨?_, fun h0 => .inl ⟨_, h0, rfl⟩⟩
  rintro (⟨p, hp, hpq⟩ | ⟨y, ⟨hy, hyZ⟩, hyq⟩)
  · rwa [eq_of_inclT_eq ht hpq] at hp
  · obtain ⟨x, rfl, hx⟩ := exists_sideMap_eq (C := C) hc hy
    obtain ⟨i, z, -, rfl⟩ := exists_edge_of_lt ht (hx.symm.trans hyq)
    obtain ⟨δ, hδ, hs, -⟩ := hc.exists_width
    have h1 := hZ _ hyZ (hc.image_boundary.subset ⟨_, γ.collar_subset i (mem_range_self _), rfl⟩)
    rw [hs i z t t.2] at h1
    exact (mul_eq_zero.1 h1).resolve_left hδ.1.ne'

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M] in
/-- Interior points do not lie on the boundary. -/
theorem notMem {x : M} (hx : (𝓡∂ 3).IsInteriorPoint x) : x ∉ (𝓡∂ 3).boundary M :=
  disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary hx

/-- The interior points of the sutured manifold that lie on the middle. -/
theorem inclM_mem_middle_iff (hc : γ.IsSideCopy o₀ h s e) {x : M} (hx : (𝓡∂ 3).IsInteriorPoint x) :
    C.inclM x ∈ middle C h e Z ↔ e x ∈ Z := by
  refine ⟨?_, fun h1 => .inr ⟨e x, ⟨((isInteriorPoint_iff hc x).1 hx).le, h1⟩, sideMap_apply hc x⟩⟩
  rintro (⟨p, -, hp⟩ | ⟨y, ⟨hy, hyZ⟩, hyx⟩)
  · exact absurd hp (inclT_ne_inclM (notMem hx) p)
  · obtain ⟨x', rfl, hx'⟩ := exists_sideMap_eq (C := C) hc hy
    rwa [eq_of_inclM_eq (notMem hx) (hx'.symm.trans hyx)] at hyZ

omit [Nonempty M] in
/-- The interior points of the sutured manifold do not lie on the surface of the closure. -/
theorem inclM_notMem_surface {x : M} (hx : (𝓡∂ 3).IsInteriorPoint x) : C.inclM x ∉ C.surface := by
  rintro (⟨x', hx', h1⟩ | ⟨p, -, hp⟩)
  · rw [eq_of_inclM_eq (notMem hx) h1] at hx'
    exact notMem hx (γ.boundary_eq.superset (.inl (.inl (.inl hx'))))
  · exact inclT_ne_inclM (notMem hx) p hp

/-- The middle is closed. -/
theorem isClosed_middle [T2Space Y] (hc : γ.IsSideCopy o₀ h s e) (hZ : IsClosed Z) :
    IsClosed (middle C h e Z) := by
  have := C.isOfType.compactSpace
  have h1 : IsClosed {p : Icc (-1 : ℝ) 1 × C.T | (p.1 : ℝ) = 0} :=
    isClosed_singleton.preimage (continuous_subtype_val.comp continuous_fst)
  have h2 : IsCompact {y | 0 ≤ h y ∧ y ∈ Z} :=
    (hc.range_eq ▸ isCompact_range hc.contMDiff.continuous).inter_right hZ
  exact ((h1.isCompact.image C.inclT.continuous).union
    (h2.image_of_continuousOn ((continuousOn_sideMap hc).mono fun y hy => hy.1))).isClosed

/-- **The complement is connected.** -/
theorem isConnected_compl (hc : γ.IsSideCopy o₀ h s e) (hZ : IsClosed Z)
    (hZs : ∀ y ∈ Z, h y = 0 → s y = 0) (hZc : IsConnected {y | 0 < h y ∧ y ∉ Z})
    (i : Fin γ.numAnnuli) : IsConnected (C.surface ∪ middle C h e Z)ᶜ := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  let k (σ : ℝ) (u : ℝ × C.T) : Y := C.inclT (projIcc (-1) 1 hle (σ * u.1), u.2)
  let a : Set Y := sideMap C e '' {y | 0 < h y ∧ y ∉ Z}
  have hk {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
      (projIcc (-1) 1 hle (σ * u) : ℝ) = σ * u := by
    refine congrArg Subtype.val (projIcc_of_mem hle (x := σ * u) ?_)
    rcases hσ with rfl | rfl <;> constructor <;> linarith [hu.1, hu.2]
  have hT {t : Icc (-1 : ℝ) 1} {q : C.T} (h1 : C.inclT (t, q) ∉ C.surface ∪ middle C h e Z) :
      C.inclT (t, q) ∈ k 1 '' (Ioo 0 1 ×ˢ univ) ∪ k (-1) '' (Ioo 0 1 ×ˢ univ) := by
    rw [mem_union, not_or, inclT_mem_surface_iff, not_or] at h1
    have ht : |(t : ℝ)| < 1 := abs_lt.2 ⟨t.2.1.lt_of_ne' h1.1.2, t.2.2.lt_of_ne h1.1.1⟩
    rw [inclT_mem_middle_iff hc hZs ht] at h1
    rcases lt_or_gt_of_ne h1.2 with h2 | h2
    · refine .inr ⟨(-t, q), ⟨⟨neg_pos.2 h2, by linarith [(abs_lt.1 ht).1]⟩, trivial⟩, ?_⟩
      change C.inclT (projIcc _ _ hle (-1 * -t), q) = _
      rw [neg_one_mul, neg_neg, projIcc_val]
    · refine .inl ⟨(t, q), ⟨⟨h2, (abs_lt.1 ht).2⟩, trivial⟩, ?_⟩
      change C.inclT (projIcc _ _ hle (1 * t), q) = _
      rw [one_mul, projIcc_val]
  have hT' {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
      k σ '' (Ioo 0 1 ×ˢ univ) ⊆ (C.surface ∪ middle C h e Z)ᶜ := by
    rintro _ ⟨⟨u, q⟩, ⟨hu, -⟩, rfl⟩ h1
    have h2 := hk hσ hu
    have h3 : |σ * u| < 1 ∧ σ * u ≠ 0 := by
      rcases hσ with rfl | rfl
      · rw [one_mul, abs_of_pos hu.1]
        exact ⟨hu.2, hu.1.ne'⟩
      · rw [neg_one_mul, abs_neg, abs_of_pos hu.1]
        exact ⟨hu.2, (neg_neg_of_pos hu.1).ne⟩
    rcases h1 with h1 | h1
    · rw [inclT_mem_surface_iff, h2] at h1
      rcases h1 with h1 | h1 <;> rw [h1] at h3 <;> norm_num at h3
    · rw [inclT_mem_middle_iff hc hZs (by rw [h2]; exact h3.1), h2] at h1
      exact h3.2 h1
  have hV : (C.surface ∪ middle C h e Z)ᶜ =
      a ∪ (k 1 '' (Ioo 0 1 ×ˢ univ) ∪ k (-1) '' (Ioo 0 1 ×ˢ univ)) := by
    refine subset_antisymm (fun y hy => ?_)
      (union_subset ?_ (union_subset (hT' (.inl rfl)) (hT' (.inr rfl))))
    · rcases C.cover.superset (mem_univ y) with ⟨x, rfl⟩ | ⟨⟨t, q⟩, rfl⟩
      · by_cases hx : (𝓡∂ 3).IsInteriorPoint x
        · exact .inl ⟨e x, ⟨(isInteriorPoint_iff hc x).1 hx, fun h1 =>
            hy (.inr ((inclM_mem_middle_iff hc hx).2 h1))⟩, sideMap_apply hc x⟩
        · rcases γ.boundary_eq.subset (((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).2 hx) with
            ((h1 | h1) | h1) | h1
          · exact absurd (.inl (.inl ⟨x, h1, rfl⟩)) hy
          · exact absurd (.inl (C.top_eq_bottom.superset (.inl ⟨x, h1, rfl⟩))) hy
          · exact absurd (hc.tori_eq ▸ h1) (notMem_empty x)
          · obtain ⟨j, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 h1
            have h2 := C.glue j z ⟨t, Ioo_subset_Icc_self ht⟩
            rw [← h2] at hy ⊢
            exact .inr (hT hy)
      · exact .inr (hT hy)
    · rintro _ ⟨y, ⟨hy, hyZ⟩, rfl⟩
      obtain ⟨x, rfl, hx⟩ := exists_sideMap_eq (C := C) hc hy.le
      have h1 := (isInteriorPoint_iff hc x).2 hy
      rw [hx]
      rintro (h2 | h2)
      exacts [inclM_notMem_surface h1 h2, hyZ ((inclM_mem_middle_iff hc h1).1 h2)]
  -- the annulus connects the parts
  let c (σ : ℝ) : Y := C.inclM (γ.collar i (1, σ * (1 / 2)))
  have hcT {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : c σ ∈ k σ '' (Ioo 0 1 ×ˢ univ) := by
    refine ⟨(1 / 2, C.edge i 1), ⟨by norm_num, trivial⟩, (C.glue i 1 _).trans ?_⟩
    rw [hk hσ (by norm_num)]
  have hca {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : c σ ∈ closure a := by
    set x := γ.collar i (1, σ * (1 / 2)) with hx
    have h0 := hc.image_boundary.subset ⟨x, γ.collar_subset i (mem_range_self _), rfl⟩
    have h1 : e x ∉ Z := fun h1 => by
      obtain ⟨δ, hδ, hs, -⟩ := hc.exists_width
      have h2 := hZs _ h1 h0
      rw [hx, hs i 1 _ (by rcases hσ with rfl | rfl <;> norm_num)] at h2
      rcases hσ with rfl | rfl <;> linarith [hδ.1]
    have h2 : e x ∈ closure {y | 0 < h y} :=
      map_mem_closure hc.contMDiff.continuous ((𝓡∂ 3).dense_interior x) fun x hx =>
        (isInteriorPoint_iff hc x).1 hx
    have h3 := hZ.isOpen_compl.inter_closure ⟨h1, h2⟩
    have h4 := (continuousOn_sideMap (C := C) hc (e x) (show 0 ≤ h (e x) from h0.ge)).mono
      (s := Zᶜ ∩ {y | 0 < h y}) fun y hy => (show 0 < h y from hy.2).le
    have h5 := h4.mem_closure_image h3
    rw [sideMap_apply hc, inter_comm] at h5
    exact h5
  have := C.isOfType.connectedSpace
  have hkc (σ : ℝ) : IsConnected (k σ '' (Ioo 0 1 ×ˢ univ)) :=
    ((isConnected_Ioo zero_lt_one).prod isConnected_univ).image _ (C.inclT.continuous.comp
      ((continuous_projIcc.comp (continuous_const.mul continuous_fst)).prodMk
        continuous_snd)).continuousOn
  have ha : IsConnected a := hZc.image _ ((continuousOn_sideMap hc).mono fun y hy =>
    (show 0 < h y from hy.1).le)
  have h1 : IsConnected (a ∪ {c 1, c (-1)}) := ha.subset_closure subset_union_left
    (union_subset subset_closure (by rintro _ (rfl | rfl); exacts [hca (.inl rfl), hca (.inr rfl)]))
  have h2 := (h1.union ⟨c 1, .inr (.inl rfl), hcT (.inl rfl)⟩ (hkc 1)).union
    ⟨c (-1), .inl (.inr (.inr rfl)), hcT (.inr rfl)⟩ (hkc (-1))
  rw [hV]
  convert h2 using 1
  refine subset_antisymm ?_ ?_
  · exact union_subset (subset_union_left.trans (subset_union_left.trans subset_union_left))
      (union_subset_union_left _ subset_union_right)
  · refine union_subset (union_subset (union_subset subset_union_left ?_) ?_) ?_
    · rintro _ (rfl | rfl)
      exacts [.inr (.inl (hcT (.inl rfl))), .inr (.inr (hcT (.inr rfl)))]
    · exact fun y hy => .inr (.inl hy)
    · exact fun y hy => .inr (.inr hy)

end FurtherProofs.DiscClosure

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
