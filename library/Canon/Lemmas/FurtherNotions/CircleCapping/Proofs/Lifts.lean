/-
Isotopies of a surface relative to its ends and annuli at them.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Collars
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.Parts
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.Transitive

/-!
# Isotopies relative to annuli at the ends

The surface is a part of a capped surface, and its annuli come from collars of boundary circles. The
theorems on isotopies relative to half discs and collars hold for isotopies relative to ends and
annuli.

## Main results

* `FurtherNotions.CircleCapping.IsClosing.hasExtensions`
* `FurtherNotions.CircleCapping.IsClosing.mem_isotopyGroup`
* `FurtherNotions.CircleCapping.IsClosing.exists_mem_isotopyGroup`
-/

open Set Function Topology Manifold OpenClosedTFT StatementNotions.OpenModuli
open scoped ContDiff unitInterval

noncomputable section

namespace FurtherNotions.CircleCapping

variable {ι κ : Type} {M : CappedSurface ι} {s : κ → ι} {c : κ → Cylinder → M.carrier}

/-- Outside the half discs, collars that extend them in the standard way are annuli. -/
theorem discs_union_low (h : ∀ k y, ‖y.1‖ ≤ 8 → c k (halfDisc y) = M.cap (s k) y) :
    discs M 8 ∪ low c 1 =
      discs M 8 ∪ ⋃ k, (fun x => c k (cylinderPoint (toComplex x.1))) '' annulus 1 := by
  refine (union_subset subset_union_left (iUnion_subset fun k => ?_)).antisymm
    (union_subset_union_right _ (iUnion_mono fun k => ?_))
  · rintro _ ⟨q, hq, rfl⟩
    rcases exists_eq (fun z hz => (height_lt_one_iff hz).1) hq with ⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩
    · refine .inl (mem_iUnion.2 ⟨s k, y, ?_, (h k y (by linarith)).symm⟩)
      exact hy.trans_lt (by norm_num)
    · exact .inr (mem_iUnion.2 ⟨k, x, hx, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, height_cylinderPoint_lt hx, rfl⟩

namespace IsClosing

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {e : ι → EuclideanHalfSpace 2 → S}
  {r R : ℝ} {j : S → M.carrier} {g : κ → EuclideanHalfSpace 2 → S}

/-- The half discs and the collars are the ends and the annuli. -/
theorem preimage_discs_union_low (hM : IsClosing o e r M j)
    (hch : ∀ k y, ‖y.1‖ ≤ 8 → c k (halfDisc y) = M.cap (s k) y)
    (hg : ∀ k, ∀ x ∈ annulus 1, j (g k x) = c k (cylinderPoint (toComplex x.1))) :
    j ⁻¹' (discs M 8 ∪ low c 1) = j ⁻¹' discs M 8 ∪ ⋃ k, g k '' annulus 1 := by
  rw [discs_union_low hch, preimage_union]
  congr 1
  ext y
  simp only [mem_preimage, mem_iUnion]
  refine exists_congr fun k => ⟨?_, ?_⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, hM.injective ((hg k x hx).trans hxy)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (hg k x hx).symm⟩

variable [Finite ι] [Finite κ]

/-- **Families of isotopies** relative to the ends, the annuli and some components extend. -/
theorem hasExtensions (hM : IsClosing o e r M j) (hc : IsCollars M s 8 R c) (hR : 8 < R)
    (hch : ∀ k y, ‖y.1‖ ≤ 8 → c k (halfDisc y) = M.cap (s k) y)
    (hg : ∀ k, ∀ x ∈ annulus 1, j (g k x) = c k (cylinderPoint (toComplex x.1)))
    (hb : ∀ y : S, (connectedComponent y ∩ (𝓡∂ 2).boundary S).Nonempty) {D : Set S}
    (hD : IsClopen D) (hDc : IsCompact D)
    (h : ∀ y ∉ D, IsEmpty (connectedComponent y ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
      IsEmpty (connectedComponent y ≃ₜ Circle × I)) :
    (smoothIsotopyGroup (𝓡∂ 2)
      (j ⁻¹' discs M 8 ∪ (⋃ k, g k '' annulus 1) ∪ D)).HasExtensions := by
  have hE : IsClopen (j '' D) := ⟨(hDc.image hM.isOpenEmbedding.continuous).isClosed,
    hM.isOpenEmbedding.isOpenMap _ hD.2⟩
  have hE' : ∀ i y, M.cap i y ∉ j '' D := fun i y hy => by
    obtain ⟨w, -, hw⟩ := (isPreconnected_range (M.isLocalDiffeomorph_cap i).contMDiff.continuous
      ).subset_isClopen hE ⟨_, mem_range_self y, hy⟩ (mem_range_self ((𝓡∂ 2).symm 0))
    have h1 := hM.cap_mem_range_iff.1 ⟨w, hw⟩
    rw [norm_symm_zero] at h1
    linarith
  have hpre : j ⁻¹' (discs M 8 ∪ low c 1 ∪ j '' D) =
      j ⁻¹' discs M 8 ∪ (⋃ k, g k '' annulus 1) ∪ D := by
    rw [preimage_union, hM.preimage_discs_union_low hch hg, preimage_image_eq _ hM.injective]
  refine hpre ▸ (hasExtensions_preimage_iff hM.injective hM.isLocalDiffeomorph
    (hM.compl_range_subset (t := 8) (by norm_num) (subset_union_left.trans subset_union_left))).2
    (hc.hasExtensions_union (by norm_num) hR (fun x => ?_) hE hE' fun x hx => ?_)
  · rcases hM.exists_image_connectedComponent x with ⟨i, hi⟩ | ⟨y, rfl, hy⟩
    · exact ⟨_, hi, cap_zero_mem_boundary i⟩
    · obtain ⟨w, hw, hw'⟩ := hb y
      exact ⟨j w, hy ▸ mem_image_of_mem j hw,
        ((hM.isLocalDiffeomorph w).isBoundaryPoint_iff (by simp)).1 hw'⟩
  · refine (hM.exists_image_connectedComponent x).imp_right ?_
    rintro ⟨y, rfl, hy⟩
    obtain ⟨h1, h2⟩ := h y fun hyD => hx ⟨y, hyD, rfl⟩
    let φ := (hM.isOpenEmbedding.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hy)
    exact ⟨⟨fun f => h1.false (φ.trans f)⟩, ⟨fun f => h2.false (φ.trans f)⟩⟩

/-- **A diffeomorphism that fixes the annuli** and is isotopic to the identity relative to the ends
is isotopic to it relative to the ends and the annuli. -/
theorem mem_isotopyGroup (hM : IsClosing o e r M j) (hc : IsCollars M s 8 R c) (hR : 8 < R)
    (hch : ∀ k y, ‖y.1‖ ≤ 8 → c k (halfDisc y) = M.cap (s k) y)
    (hg : ∀ k, ∀ x ∈ annulus 1, j (g k x) = c k (cylinderPoint (toComplex x.1)))
    {φ : Equiv.Perm S} (hφ : φ ∈ isotopyGroup (𝓡∂ 2) (j ⁻¹' discs M 8))
    (h : ∀ k, ∀ x ∈ annulus 1, φ (g k x) = g k x) :
    φ ∈ isotopyGroup (𝓡∂ 2) (j ⁻¹' discs M 8 ∪ ⋃ k, g k '' annulus 1) := by
  obtain ⟨E, hE, -⟩ := exists_equiv_isotopyGroup hM.injective hM.isLocalDiffeomorph
    (hM.compl_range_subset (t := 8) (by norm_num) subset_rfl)
  obtain ⟨E', hE', -⟩ := exists_equiv_isotopyGroup hM.injective hM.isLocalDiffeomorph
    (hM.compl_range_subset (t := 8) (K := discs M 8 ∪ low c 1) (by norm_num) subset_union_left)
  have h1 := hc.mem_isotopyGroup (by norm_num) hR (E ⟨φ, hφ⟩).2 fun x hx => by
    rcases (discs_union_low hch).le (.inr hx) with hx | hx
    · exact isotopyGroup_apply_eq (E ⟨φ, hφ⟩).2 hx
    · obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hx
      show (E ⟨φ, hφ⟩).1 (c k (cylinderPoint (toComplex y.1))) = c k (cylinderPoint (toComplex y.1))
      rw [← hg k y hy, hE, h k y hy]
  have h2 : (E'.symm ⟨_, h1⟩).1 = φ := Equiv.ext fun y => hM.injective (by
    rw [← hE', E'.apply_symm_apply, hE])
  rw [← hM.preimage_discs_union_low hch hg, ← h2]
  exact (E'.symm ⟨_, h1⟩).2

/-- **Annuli at the same ends** differ by an isotopy relative to the ends. -/
theorem exists_mem_isotopyGroup (hM : IsClosing o e r M j) (hr : 8 < r) (hc : IsCollars M s 8 r c)
    (hch : ∀ k y, ‖y.1‖ ≤ 8 → c k (halfDisc y) = M.cap (s k) y)
    (hg : ∀ k, ∀ x ∈ annulus 1, j (g k x) = c k (cylinderPoint (toComplex x.1))) {ρ : ℝ}
    {h : κ → EuclideanHalfSpace 2 → S} (hh : IsAnnuli o R ρ e s h) (hR : 8 < R) (hρ : ρ < 1) :
    ∃ φ ∈ isotopyGroup (𝓡∂ 2) (j ⁻¹' discs M 8), ∀ k, ∀ x ∈ annulus 1, φ (g k x) = h k x := by
  obtain ⟨R', hR', hR''⟩ := exists_between (lt_min hR hr)
  obtain ⟨c', hc', hch', hhc⟩ := (hh.map hM.isLocalDiffeomorph hM.injective hM.preserves
    hM.apply_end hr.le (min_le_left _ _) (min_le_right _ _)).exists_isCollars hρ
      (fun k x _ => hM.range_eq ▸ mem_range_self _) hR''
  have hc₀ : IsCollars M s 8 R' c := ⟨hc.isLocalDiffeomorph, hc.injective, hc.preserves,
    hc.disjoint, hc.subset, fun k i hi y hy => hc.notMem k i hi y
      (hy.trans (hR''.le.trans (min_le_right _ _)))⟩
  obtain ⟨Φ, hΦ, hΦc⟩ := hc₀.exists_mem_isotopyGroup hc' (by norm_num) hR' (by
    rintro k z ⟨y, hy, hyz⟩
    obtain rfl := hc.injective k ((hch k y hy).trans hyz)
    rw [hch' k y hy, hyz])
  obtain ⟨E, hE, -⟩ := exists_equiv_isotopyGroup hM.injective hM.isLocalDiffeomorph
    (hM.compl_range_subset (t := 8) (by norm_num) subset_rfl)
  refine ⟨_, (E.symm ⟨Φ, hΦ⟩).2, fun k x hx => hM.injective ?_⟩
  rw [← hE, E.apply_symm_apply, hg k x hx]
  exact (hΦc k _ (height_cylinderPoint_lt hx)).trans (hhc k x hx)

end IsClosing

end FurtherNotions.CircleCapping
