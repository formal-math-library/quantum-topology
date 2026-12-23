/-
The derived subdivision of a bounded union of closed cells covers it.
-/
import Canon.Lemmas.Links2.Arrangement.Cells
import Canon.Published2.Arrangement.Derived

/-!
# The space of a derived subdivision

The simplices of the derived subdivision of a bounded union of closed cells of an arrangement of
finitely many affine functions cover exactly this union, and each lies in a closed cell.
-/

open Set

namespace Published2.Arrangement

variable {ι E : Type*}

/-- Every simplex of the derived subdivision lies in the closed cell of one of its vertices. -/
theorem exists_convexHull_subset [AddCommGroup E] [Module ℝ E] {f : ι → E →ᵃ[ℝ] ℝ} {U : Set E}
    {c : (ι → SignType) → E} {s : Finset E} (hs : s.Nonempty) (h : IsCellChain f U c s) :
    ∃ p ∈ s, convexHull ℝ (s : Set E) ⊆ closedCell f p := by
  obtain ⟨p, hp, hmax⟩ := exists_isFace_top hs h.2
  exact ⟨p, hp, convexHull_min hmax (convex_closedCell f p)⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι] {f : ι → E →ᵃ[ℝ] ℝ} {U : Set E}
  {c : (ι → SignType) → E}

/-- The derived subdivision of a bounded union of closed cells covers exactly this union. -/
theorem space_derivedSubdivision
    (hc : ∀ x ∈ U, signVector f (c (signVector f x)) = signVector f x) (hU : IsSubcomplex f U)
    (hb : Bornology.IsBounded U) : (derivedSubdivision f U c hc).space = U := by
  classical
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, ⟨hs, h⟩, hx⟩
    obtain ⟨p, hp, hsub⟩ := exists_convexHull_subset hs h
    obtain ⟨y, hy, rfl⟩ := h.1 p hp
    refine hU y hy ?_
    have := hsub hx
    rwa [closedCell, hc y hy] at this
  · suffices H : x ∈ U → ∃ s : Finset E, s.Nonempty ∧ IsCellChain f U c s ∧
        (s : Set E) ⊆ closedCell f x ∧ x ∈ convexHull ℝ (s : Set E) from fun hx =>
      (H hx).imp fun s hs => ⟨⟨hs.1, hs.2.1⟩, hs.2.2.2⟩
    induction x using face_induction (f := f) with
    | _ x ih =>
      intro hx
      have hp := hc x hx
      set p := c (signVector f x) with hpdef
      have hpx : p ∈ closedCell f x := show IsFace _ _ from hp ▸ IsFace.refl _
      by_cases hne : p = x
      · refine ⟨{p}, by simp, ⟨by simpa using ⟨x, hx, hpdef.symm⟩, by simp⟩, by simpa using hpx, ?_⟩
        simp [hne]
      · obtain ⟨t, ht, hz, hz'⟩ := exists_exit hne hp (hb.subset (hU x hx))
        obtain ⟨s, -, hs, hsub, hzs⟩ := ih _ hz hz' (hU x hx hz)
        have hsub' := hsub.trans (closedCell_subset hz)
        refine ⟨insert p s, by simp, ⟨?_, ?_⟩, ?_, ?_⟩
        · simp only [Finset.forall_mem_insert]
          exact ⟨⟨x, hx, hpdef.symm⟩, hs.1⟩
        · rw [Finset.coe_insert]
          refine hs.2.insert fun q hq _ => Or.inr ?_
          rw [hp]
          exact hsub' hq
        · rw [Finset.coe_insert]
          exact insert_subset hpx hsub'
        · rw [Finset.coe_insert]
          refine (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ (mem_insert _ _)) (convexHull_mono (subset_insert _ _) hzs)
            ⟨1 - t⁻¹, t⁻¹, sub_nonneg.2 (inv_le_one_of_one_le₀ ht), by positivity, by ring, ?_⟩
          have : t ≠ 0 := by positivity
          rw [AffineMap.lineMap_apply_module]
          match_scalars
          · field_simp
            ring
          · field_simp

end Published2.Arrangement
