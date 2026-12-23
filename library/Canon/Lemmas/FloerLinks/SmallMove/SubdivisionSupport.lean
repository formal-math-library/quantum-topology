/-
The straight foam of a subdivision of a web, as a set of points.
-/
import Canon.Lemmas.FoamCategories.Lasagna.ProductFoam

/-!
# The straight foam of a subdivision fills a product

The pieces of a segment of a web in a subdivision cover it, so the straight foam between the two
webs covers the product of the web with the interval, and nothing else.

## Main results

* `FloerLinks.exists_mem_segment_piece`: pieces following each other cover their segment.
* `FloerLinks.foamSupport_downFoam`: the straight foam of a subdivision fills the product.
-/

open GlFoam GlFoam.FoamBetween Set FoamCat

namespace FloerLinks

set_option maxSynthPendingDepth 3

/-- Pieces of a segment that start at its tail and follow each other to its head cover it. -/
theorem exists_mem_segment_piece {ι : Type*} [Finite ι] {a b : ℝ × ℝ} (hab : a ≠ b)
    (T H : ι → ℝ × ℝ)
    (hp : ∀ i, ∃ s t : ℝ, s < t ∧ T i = AffineMap.lineMap a b s ∧ H i = AffineMap.lineMap a b t)
    (first : ∃ i, T i = a) (next : ∀ i, H i ≠ b → ∃ j, T j = H i) {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ a b) : ∃ i, x ∈ segment ℝ (T i) (H i) := by
  classical
  let := Fintype.ofFinite ι
  choose s t hst es et using hp
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := hx
  have hinj := AffineMap.lineMap_injective ℝ hab
  obtain ⟨i₀, hi₀⟩ := first
  obtain ⟨i, hi, hmax⟩ := (Finset.univ.filter fun i => s i ≤ u).exists_max_image s
    ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hinj ((es i₀).symm.trans
      (hi₀.trans (AffineMap.lineMap_apply_zero _ _).symm))).trans_le hu0⟩⟩
  have hiu := (Finset.mem_filter.1 hi).2
  refine ⟨i, ?_⟩
  rcases le_or_gt u (t i) with hut | hut
  · have hd : (0 : ℝ) < t i - s i := by linarith [hst i]
    rw [es, et, segment_eq_image_lineMap]
    refine ⟨(u - s i) / (t i - s i), ⟨div_nonneg (by linarith) hd.le,
      (div_le_one hd).2 (by linarith)⟩, ?_⟩
    simp only [AffineMap.lineMap_apply_module']
    match_scalars <;> field_simp <;> ring
  · obtain ⟨j, hj⟩ := next i fun hb => by
      have := hinj ((et i).symm.trans (hb.trans (AffineMap.lineMap_apply_one _ _).symm))
      linarith
    have hsj : s j = t i := hinj ((es j).symm.trans (hj.trans (et i)))
    have := hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith⟩)
    linarith [hst i]

/-- The pieces of a subdivision cover the segments they come from. -/
theorem exists_piece_mem_segment {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges}
    (h : IsSubdivision Γ Γ' parent) {e : Fin Γ.numEdges} {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (Γ.tail e) (Γ.head e)) :
    ∃ f, parent f = e ∧ x ∈ segment ℝ (Γ'.tail f) (Γ'.head f) := by
  obtain ⟨f₀, h₀, h₀'⟩ := h.exists_first e
  have hp : ∀ f : {f // parent f = e}, ∃ s t : ℝ, s < t ∧
      Γ'.tail f.1 = AffineMap.lineMap (Γ.tail e) (Γ.head e) s ∧
      Γ'.head f.1 = AffineMap.lineMap (Γ.tail e) (Γ.head e) t := by
    rintro ⟨f, rfl⟩
    obtain ⟨e₁, -, -⟩ := Γ.eq_along (h.tail_mem f)
    obtain ⟨e₂, -, -⟩ := Γ.eq_along (h.head_mem f)
    refine ⟨_, _, (h.along_lt f).2.1, ?_, ?_⟩ <;>
      rw [AffineMap.lineMap_apply_module', add_comm] <;> assumption
  have hnext : ∀ f : {f // parent f = e}, Γ'.head f.1 ≠ Γ.head e →
      ∃ g : {f // parent f = e}, Γ'.tail g.1 = Γ'.head f.1 := by
    rintro ⟨f, rfl⟩ hne
    obtain ⟨g, hg, hgf⟩ := h.exists_tail_eq f hne
    exact ⟨⟨g, hg⟩, hgf⟩
  obtain ⟨⟨f, hf⟩, hxf⟩ := exists_mem_segment_piece (Γ.tail_ne_head e)
    (fun f : {f // parent f = e} => Γ'.tail f.1) (fun f => Γ'.head f.1) hp ⟨⟨f₀, h₀⟩, h₀'⟩
    hnext hx
  exact ⟨f, hf, hxf⟩

/-- The straight foam of a subdivision fills the product of the web with the interval. -/
theorem foamSupport_downFoam {Γ Γ' : PlaneWeb}
    {parent : Fin Γ'.numEdges → Fin Γ.numEdges} (h : IsSubdivision Γ Γ' parent) :
    foamSupport h.downFoam = webSupport Γ ×ˢ Icc (0 : ℝ) 1 := by
  have hv : ∀ u : SubdivisionCell Γ Γ', h.downFoam.vertex (subdivisionCell Γ Γ' u) =
      ![rimTail Γ Γ' false u, rimHead Γ Γ' false u, fanApex Γ Γ' false (cellFan Γ Γ' parent u)] :=
    subdivisionVertex_cell (parent := parent) (rev := false)
  have hm : ∀ e, (2⁻¹ : ℝ) • Γ.tail e + (2⁻¹ : ℝ) • Γ.head e ∈
      segment ℝ (Γ.tail e) (Γ.head e) := fun e =>
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  have hm' : ∀ f, (2⁻¹ : ℝ) • Γ'.tail f + (2⁻¹ : ℝ) • Γ'.head f ∈
      segment ℝ (Γ.tail (parent f)) (Γ.head (parent f)) := fun f =>
    h.segment_subset f ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  refine Subset.antisymm (iUnion_subset fun t => ?_) ?_
  · obtain ⟨u, rfl⟩ := (subdivisionCell Γ Γ').surjective t
    rw [hv]
    obtain ⟨e, he⟩ : ∃ e, ∀ j, (![rimTail Γ Γ' false u, rimHead Γ Γ' false u,
        fanApex Γ Γ' false (cellFan Γ Γ' parent u)] j).1 ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
      rcases u with ⟨e, l⟩ | ⟨e', l⟩ | ⟨e, l⟩ | e'
      on_goal 2 => refine ⟨parent e', fun j => ?_⟩
      on_goal 4 => refine ⟨parent e', fun j => ?_⟩
      on_goal 1 => refine ⟨e, fun j => ?_⟩
      on_goal 3 => refine ⟨e, fun j => ?_⟩
      all_goals fin_cases j <;> try (fin_cases l)
      all_goals
        simp [cellFan, rimTail, rimHead, fanApex, fanStart, fanFinish, PlaneWeb.segmentMiddle,
          left_mem_segment, right_mem_segment, hm, hm', h.tail_mem, h.head_mem]
    refine (convexHull_min (t := segment ℝ (Γ.tail e) (Γ.head e) ×ˢ Icc (0 : ℝ) 1) ?_
      ((convex_segment _ _).prod (convex_Icc _ _))).trans
      (prod_mono (subset_iUnion (fun e => segment ℝ (Γ.tail e) (Γ.head e)) e) subset_rfl)
    rintro _ ⟨j, rfl⟩
    refine ⟨he j, subdivision_mem_slab (Γ := Γ) (Γ' := Γ') (parent := parent) (rev := false) _ ?_⟩
    rw [← congrFun
      (subdivisionVertex_cell (Γ := Γ) (Γ' := Γ') (parent := parent) (rev := false) u) j]
    exact Finset.mem_image.2 ⟨(subdivisionCell Γ Γ' u, j), Finset.mem_univ _, rfl⟩
  · rintro x ⟨hx, hz⟩
    obtain ⟨e, he⟩ := mem_iUnion.1 hx
    have key : ∀ (a b : ℝ × ℝ) (z z' : ℝ) (w : Fin 4 → SubdivisionCell Γ Γ'),
        x.1 ∈ segment ℝ a b → x.2 ∈ segment ℝ z z' →
        (∀ j, range (collarFan a b z z' j) ⊆
          range (h.downFoam.vertex (subdivisionCell Γ Γ' (w j)))) →
        x ∈ foamSupport h.downFoam := fun a b z z' w hab hz' hsub => by
      obtain ⟨j, hj⟩ := mem_iUnion.1
        (prod_subset_iUnion_collarFan a b z z' (show x ∈ segment ℝ a b ×ˢ segment ℝ z z' from
          ⟨hab, hz'⟩))
      exact mem_iUnion.2 ⟨_, convexHull_mono (hsub j) hj⟩
    rcases le_total x.2 (1 / 3) with h1 | h1
    · refine key (Γ.head e) (Γ.tail e) 0 (1 / 3)
        (fun j => .inl (e, j)) (by rwa [segment_symm])
        (by rw [segment_eq_Icc (by norm_num)]; exact ⟨hz.1, h1⟩) fun j => ?_
      rintro _ ⟨l, rfl⟩
      rw [hv]
      fin_cases j <;> fin_cases l <;>
        simp [collarFan, rimTail, rimHead, fanApex, cellFan, fanStart, fanFinish,
          PlaneWeb.segmentMiddle, subdivisionLevel, add_comm]
    rcases le_total x.2 (2 / 3) with h2 | h2
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (prod_subset_iUnion_collarFan (Γ.head e) (Γ.tail e) (1 / 3)
        (2 / 3) (show x ∈ segment ℝ (Γ.head e) (Γ.tail e) ×ˢ segment ℝ (1 / 3 : ℝ) (2 / 3) from
          ⟨by rwa [segment_symm], by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩⟩))
      by_cases hj2 : j = 2
      · subst hj2
        -- the top side is made of the pieces
        have hr : range (collarFan (Γ.head e) (Γ.tail e) (1 / 3) (2 / 3) 2) =
            insert (Γ.segmentMiddle e, (1 / 2 : ℝ))
              {(Γ.tail e, (2 / 3 : ℝ)), (Γ.head e, (2 / 3 : ℝ))} := by
          ext y
          simp only [mem_range, mem_insert_iff, mem_singleton_iff, Fin.exists_fin_succ,
            IsEmpty.exists_iff, or_false]
          norm_num [collarFan, PlaneWeb.segmentMiddle, add_comm]
          tauto
        rw [hr, convexHull_insert (insert_nonempty _ _), convexHull_pair,
          convexJoin_singleton_left] at hj
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hj
        obtain ⟨hy₁, hy₂⟩ := Prod.segment_subset _ _ hy
        rw [segment_same, mem_singleton_iff] at hy₂
        obtain ⟨f, rfl, hf⟩ := exists_piece_mem_segment h hy₁
        refine mem_iUnion.2 ⟨subdivisionCell Γ Γ' (.inr (.inr (.inr f))), ?_⟩
        rw [hv]
        have hlvl : (subdivisionLevel false 2 = 2 / 3) ∧
            (subdivisionLevel false 1 + subdivisionLevel false 2) / 2 = 1 / 2 := by
          norm_num [subdivisionLevel]
        obtain ⟨α, β, hα, hβ, hαβ, hy'⟩ := hf
        let V := ![rimTail Γ Γ' false (.inr (.inr (.inr f))),
          rimHead Γ Γ' false (.inr (.inr (.inr f))),
          fanApex Γ Γ' false (cellFan Γ Γ' parent (.inr (.inr (.inr f))))]
        have hapex : (Γ.segmentMiddle (parent f), (1 / 2 : ℝ)) ∈ convexHull ℝ (range V) :=
          subset_convexHull ℝ _ ⟨2, Prod.ext rfl hlvl.2⟩
        have hside : y ∈ convexHull ℝ (range V) := by
          convert (convex_convexHull ℝ (range V)) (subset_convexHull ℝ _ ⟨0, rfl⟩)
            (subset_convexHull ℝ _ ⟨1, rfl⟩) hα hβ hαβ using 1
          simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one, rimTail, rimHead, fanStart,
            fanFinish, cond_false, hlvl.1, Prod.smul_mk, Prod.mk_add_mk]
          refine Prod.ext ?_ ?_
          · rw [← hy']
          · rw [hy₂, ← add_smul, hαβ, one_smul]
        exact (convex_convexHull ℝ (range V)).segment_subset hapex hside hxy
      · refine mem_iUnion.2 ⟨subdivisionCell Γ Γ'
          (![.inr (.inr (.inl (e, 0))), .inr (.inr (.inl (e, 1))), .inl (e, 0),
            .inr (.inr (.inl (e, 2)))] j), convexHull_mono ?_ hj⟩
        rintro _ ⟨l, rfl⟩
        rw [hv]
        fin_cases j <;> first
          | exact absurd rfl hj2
          | (fin_cases l <;>
              simp [collarFan, rimTail, rimHead, fanApex, cellFan, fanStart, fanFinish,
                PlaneWeb.segmentMiddle, subdivisionLevel, add_comm])
    · obtain ⟨f, rfl, hf⟩ := exists_piece_mem_segment h he
      refine key (Γ'.tail f) (Γ'.head f) 1 (2 / 3)
        (fun j => .inr (.inl (f, j))) hf
        (by rw [segment_symm, segment_eq_Icc (by norm_num)]; exact ⟨h2, hz.2⟩) fun j => ?_
      rintro _ ⟨l, rfl⟩
      rw [hv]
      fin_cases j <;> fin_cases l <;>
        simp [collarFan, rimTail, rimHead, fanApex, cellFan, fanStart, fanFinish,
          PlaneWeb.segmentMiddle, subdivisionLevel, add_comm]

end FloerLinks
