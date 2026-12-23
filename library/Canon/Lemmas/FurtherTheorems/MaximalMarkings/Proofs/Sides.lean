/-
The two sides of a cut, and surfaces with a single piece.
-/
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.FinitePieces

/-!
# The sides of a cut

Near a cut only two pieces are seen, which may be the same.  So in a connected surface a piece which
lies on both sides of each cut that it touches is the only piece.

## Main results

* `FurtherTheorems.MaximalMarkings.IsCutSystem.exists_sides`
* `FurtherTheorems.MaximalMarkings.IsCutSystem.eq_of_sides`
-/

open scoped Manifold ContDiff Topology
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {C : Set (Set S)} {P c U : Set S}

/-- **The two sides of a cut.**  A cut lies in the closures of two pieces, which may be the same,
and near it there are no others. -/
theorem IsCutSystem.exists_sides (X : ESurface I S) (hC : IsCutSystem I C P) (hc : c ∈ C) :
    ∃ U V, IsCutComponent I C U ∧ IsCutComponent I C V ∧ c ⊆ closure U ∧ c ⊆ closure V ∧
      ∃ W, IsOpen W ∧ c ⊆ W ∧ W ⊆ U ∪ V ∪ c := by
  have := X.t2Space
  obtain ⟨γ, hγ, rfl⟩ := hC.isSimpleClosedCurve c hc
  have hW : IsOpen (region I (C \ {range γ})) := hC.isOpen_region sdiff_subset
  have hγW : range γ ⊆ region I (C \ {range γ}) := fun y hy => mem_region.2
    ⟨disjoint_left.1 (hC.disjoint_boundary _ hc) hy, fun c' hc' hyc' =>
      disjoint_left.1 (hC.pairwise_disjoint hc'.1 hc hc'.2) hyc' hy⟩
  obtain ⟨κ, hκc, hκi, hκo, hκW, hκ0⟩ := exists_interior_collar X hγ hW hγW
    (disjoint_left.2 fun y hy => (mem_region.1 hy).1)
  have hmem : ∀ z : Circle, ∀ t ∈ Ioo (-1 : ℝ) 1, t ≠ 0 → κ (z, t) ∈ region I C := by
    intro z t ht ht0
    have hy := hκW ⟨(z, t), ⟨mem_univ _, Ioo_subset_Icc_self ht⟩, rfl⟩
    refine mem_region.2 ⟨(mem_region.1 hy).1, fun c' hc' hyc' => ?_⟩
    by_cases hcc : c' = range γ
    · obtain ⟨w, hw⟩ := hcc ▸ hyc'
      have := hκi ⟨mem_univ _, by simp⟩ ⟨mem_univ _, Ioo_subset_Icc_self ht⟩ ((hκ0 w).trans hw)
      exact ht0 (congrArg Prod.snd this).symm
    · exact (mem_region.1 hy).2 c' ⟨hc', hcc⟩ hyc'
  have hside : ∀ a b : ℝ, a < b → (0 = a ∨ 0 = b) → Icc a b ⊆ Icc (-1) 1 →
      ∃ U, IsCutComponent I C U ∧ κ '' (univ ×ˢ Ioo a b) ⊆ U ∧ range γ ⊆ closure U := by
    intro a b hab h0 h1
    have hs : κ '' (univ ×ˢ Ioo a b) ⊆ region I C := by
      rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
      have h2 := h1 (left_mem_Icc.2 hab.le)
      have h3 := h1 (right_mem_Icc.2 hab.le)
      exact hmem z t ⟨h2.1.trans_lt ht.1, ht.2.trans_le h3.2⟩ fun h => by
        rcases h0 with h0 | h0 <;> linarith [ht.1, ht.2]
    have hx : κ (1, (a + b) / 2) ∈ κ '' (univ ×ˢ Ioo a b) :=
      mem_image_of_mem κ ⟨mem_univ _, by constructor <;> linarith⟩
    have hU : κ '' (univ ×ˢ Ioo a b) ⊆ connectedComponentIn (region I C) (κ (1, (a + b) / 2)) :=
      ((isPreconnected_univ.prod isPreconnected_Ioo).image _
        (hκc.mono (prod_mono_right (Ioo_subset_Icc_self.trans h1)))).subset_connectedComponentIn
          hx hs
    refine ⟨_, ⟨_, hs hx, rfl⟩, hU, ?_⟩
    have hcl : closure ((univ : Set Circle) ×ˢ Ioo a b) = univ ×ˢ Icc a b := by
      rw [closure_prod_eq, closure_univ, closure_Ioo hab.ne]
    rintro _ ⟨z, rfl⟩
    refine closure_mono hU (ContinuousOn.image_closure (hcl ▸ hκc.mono (prod_mono_right h1)) ?_)
    rw [hcl, ← hκ0]
    exact mem_image_of_mem κ ⟨mem_univ _, by rcases h0 with h0 | h0 <;> constructor <;> linarith⟩
  obtain ⟨U, hU, hκU, hcU⟩ := hside (-1) 0 (by norm_num) (.inr rfl)
    (Icc_subset_Icc_right zero_le_one)
  obtain ⟨V, hV, hκV, hcV⟩ := hside 0 1 one_pos (.inl rfl) (Icc_subset_Icc_left (by norm_num))
  refine ⟨U, V, hU, hV, hcU, hcV, _, hκo, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact hκ0 z ▸ mem_image_of_mem κ (by simp)
  · rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact .inl (.inl (hκU ⟨_, ⟨mem_univ _, ht.1, h⟩, rfl⟩))
    · exact .inr ⟨z, (hκ0 z).symm⟩
    · exact .inl (.inr (hκV ⟨_, ⟨mem_univ _, h, ht.2⟩, rfl⟩))

/-- **A single piece.**  In a connected surface a piece which lies on both sides of each cut that it
touches is the only one. -/
theorem IsCutSystem.eq_of_sides [PreconnectedSpace S] (X : ESurface I S) (hC : IsCutSystem I C P)
    (hU : IsCutComponent I C U) (h : ∀ c ∈ C, ∀ V, IsCutComponent I C V → c ⊆ closure U →
      c ⊆ closure V → V = U) {V : Set S} (hV : IsCutComponent I C V) : V = U := by
  have := X.t2Space
  have hcl : IsClosed (⋃₀ C) := by
    rw [sUnion_eq_biUnion]
    refine hC.finite.isClosed_biUnion fun c hc => ?_
    obtain ⟨γ, hγ, rfl⟩ := hC.isSimpleClosedCurve c hc
    exact (isCompact_range hγ.continuous).isClosed
  have hopen : IsOpen (closure U) := isOpen_iff_mem_nhds.2 fun x hx => by
    by_cases hxr : x ∈ region I C
    · -- a point of a piece
      have hV : IsCutComponent I C (connectedComponentIn (region I C) x) := ⟨x, hxr, rfl⟩
      have hxV := mem_connectedComponentIn hxr
      have hVo := hC.isOpen_piece Subset.rfl hV
      rcases eq_or_disjoint hU hV with e | hd
      · exact Filter.mem_of_superset (hVo.mem_nhds hxV) (e ▸ subset_closure)
      · exact absurd hx (disjoint_left.1 (hd.closure_right hVo) hxV)
    by_cases hxb : x ∈ I.boundary S
    · -- a boundary point
      have hO : (⋃₀ C)ᶜ ∈ 𝓝 x := hcl.isOpen_compl.mem_nhds fun h => by
        obtain ⟨c, hc, hxc⟩ := h
        exact disjoint_left.1 (hC.disjoint_boundary c hc) hxc hxb
      obtain ⟨W, hW, s, hs, hsO, hWs⟩ := exists_nhds_boundary (I := I) hO
      have hWx := isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hW)
      have hsU : s ⊆ U := by
        obtain ⟨y, hy, hyU⟩ := mem_closure_iff_nhds.1 hx _ hWx
        refine subset_of_isPreconnected hU hs (fun z hz => ?_) ⟨y, hWs
          ⟨(mem_region.1 (subset_region hU hyU)).1, interior_subset hy⟩, hyU⟩
        exact mem_region.2 ⟨(hsO hz).2, fun c hc hzc => (hsO hz).1 ⟨c, hc, hzc⟩⟩
      refine Filter.mem_of_superset hWx fun y hy => ?_
      refine mem_closure_iff_nhds.2 fun N hN => ?_
      obtain ⟨z, hz, hzi⟩ := mem_closure_iff_nhds.1 (I.dense_interior (M := S) y) _
        (Filter.inter_mem hN (isOpen_interior.mem_nhds hy))
      exact ⟨z, hz.1, hsU (hWs ⟨by rwa [ModelWithCorners.compl_boundary], interior_subset hz.2⟩)⟩
    · -- a point of a cut
      obtain ⟨c, hc, hxc⟩ : ∃ c ∈ C, x ∈ c := by
        by_contra h
        exact hxr (mem_region.2 ⟨hxb, fun c hc hxc => h ⟨c, hc, hxc⟩⟩)
      obtain ⟨A, B, hA, hB, hcA, hcB, W, hW, hcW, hWAB⟩ := hC.exists_sides X hc
      have hAB : A = U ∧ B = U := by
        obtain ⟨y, hyW, hyU⟩ := mem_closure_iff.1 hx W hW (hcW hxc)
        rcases hWAB hyW with (hy | hy) | hy
        · have e : A = U := (eq_or_disjoint hU hA).resolve_right fun h =>
            disjoint_left.1 h hy hyU
          exact ⟨e, h c hc B hB (e ▸ hcA) hcB⟩
        · have e : B = U := (eq_or_disjoint hU hB).resolve_right fun h =>
            disjoint_left.1 h hy hyU
          exact ⟨h c hc A hA (e ▸ hcB) hcA, e⟩
        · exact absurd hy ((mem_region.1 (subset_region hU hyU)).2 c hc)
      refine Filter.mem_of_superset (hW.mem_nhds (hcW hxc)) (hWAB.trans ?_)
      rw [hAB.1, hAB.2, union_self]
      exact union_subset subset_closure (hAB.1 ▸ hcA)
  have huniv : closure U = univ := IsClopen.eq_univ ⟨isClosed_closure, hopen⟩
    (isConnected_of_isCutComponent hU).nonempty.closure
  refine (eq_or_disjoint hU hV).resolve_right fun hd => ?_
  obtain ⟨x, hx⟩ := (isConnected_of_isCutComponent hV).nonempty
  exact disjoint_left.1 (hd.closure_right (hC.isOpen_piece Subset.rfl hV)) hx
    (huniv ▸ mem_univ x)

end FurtherTheorems.MaximalMarkings
