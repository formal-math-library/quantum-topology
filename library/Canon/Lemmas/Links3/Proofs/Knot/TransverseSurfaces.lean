import Canon.Lemmas.FurtherTheory.RegionGleam.Dimension
import Canon.Lemmas.FurtherTheory.SurfaceLinks
import Canon.Lemmas.HandleCalculus.LineField.Proofs.ArcGraph
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Trace
import Canon.Other.Proofs.Lemmas.Manifold.PL.TransversalFaces
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Complex
import Canon.Published3.Knot.TransverseSpanningSurface

/-!
# Sets of triangles as spanning surfaces in general position

A finite set of triangles in a vector space, any two meeting in a common face, generates a
simplicial complex. The set is a surface, as the chains of triangles at its vertices say, exactly
when the complex is a combinatorial surface with boundary, and every such complex comes from its
triangles. So a surface across the cells of a frame is the set of triangles of a spanning surface
of the link that is in general position to the complex of the cells.

## Main results

* `Published3.Links.TransverseSurface.isSurface_iff`
* `Published3.Links.TransverseSurface.isTransverse_iff`
-/

open Finset Geometry Relation
open Geometry.SimplicialComplex (mem_space_iff convexHull_subset_space)
open Canon (openFace)
open Canon.TriangleSurface Canon.PLDisc

namespace Published3.Links.TransverseSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : Finset (Finset E)}

/-- The triangles of the complex are those of the set. -/
theorem mem_iff (hT : IsEmbedded T id) {t : Finset E} :
    t ∈ T ↔ t ∈ hT.complex.faces ∧ t.card = 3 := by
  constructor
  · exact fun ht => ⟨⟨card_pos.1 (by rw [hT.card_eq t ht]; norm_num), t, ht, subset_rfl⟩,
      hT.card_eq t ht⟩
  · rintro ⟨⟨-, s, hs, hts⟩, ht⟩
    exact eq_of_subset_of_card_le hts (by rw [hT.card_eq s hs, ht]) ▸ hs

/-- The degree of an edge is the number of triangles of the complex at its ends. -/
theorem degree_pair (hT : IsEmbedded T id) (v w : E) :
    degree T {v, w} = {t | t ∈ hT.complex.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t}.ncard := by
  rw [degree, ← Set.ncard_coe_finset]
  congr 1
  ext t
  simp only [coe_filter, Set.mem_ofPred_eq, mem_iff hT, insert_subset_iff, singleton_subset_iff,
    and_assoc]

/-- A set of triangles is a surface exactly when its complex is a combinatorial surface with
boundary. -/
theorem isSurface_iff [FiniteDimensional ℝ E] (hT : IsEmbedded T id) :
    IsSurface T ↔ hT.complex.IsCombinatorialManifoldWithBoundary 2 := by
  constructor
  · intro h
    refine ⟨hT.finite_complex, fun v hv => ?_⟩
    obtain ⟨-, t₀, ht₀, hvt₀⟩ := hv
    rw [singleton_subset_iff] at hvt₀
    -- the opposite edges of the triangles at the vertex
    set Z := (T.filter (v ∈ ·)).image (·.erase v) with hZ
    have hmem : ∀ {e}, e ∈ Z ↔ v ∉ e ∧ insert v e ∈ T := fun {e} => by
      rw [hZ, mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨ht, hvt⟩ := mem_filter.1 ht
        exact ⟨notMem_erase v t, by rwa [insert_erase hvt]⟩
      · exact fun ⟨hv, he⟩ => ⟨_, mem_filter.2 ⟨he, mem_insert_self v e⟩, erase_insert hv⟩
    have herase : ∀ t ∈ T, v ∈ t → t.erase v ∈ Z := fun t ht hvt =>
      mem_image_of_mem _ (mem_filter.2 ⟨ht, hvt⟩)
    have hspace : (hT.complex.link {v}).space = ⋃ e ∈ Z, convexHull ℝ (e : Set E) := by
      refine Set.Subset.antisymm (fun x hx => ?_) (Set.iUnion₂_subset fun e he => ?_)
      · obtain ⟨s, ⟨-, hd, -, t, ht, hst⟩, hxs⟩ := mem_space_iff.1 hx
        refine Set.mem_biUnion (herase t ht (hst (by simp)))
          (convexHull_mono (coe_subset.2 fun y hy => mem_erase.2 ⟨?_, hst ?_⟩) hxs)
        · rintro rfl
          exact disjoint_singleton_left.1 hd hy
        · exact mem_union_right _ hy
      · obtain ⟨hve, he⟩ := hmem.1 he
        have hne : e.Nonempty := card_pos.1 (by
          have := hT.card_eq _ he
          rw [card_insert_of_notMem hve] at this
          omega)
        exact convexHull_subset_space ⟨⟨hne, _, he, subset_insert v e⟩,
          disjoint_singleton_left.2 hve, by simp, _, he, by rw [insert_eq]⟩
    refine HandleCalculus.LineField.isCombinatorialSphere_or_ball_of_graph (K := hT.complex)
      (Z := Z) (f := ContinuousAffineMap.id ℝ E) (hT.finite_complex.subset fun _ h => h.1)
      ⟨Canon.isPiecewiseAffineOn_continuousAffineMap _ _, hspace ▸ Set.bijOn_id _⟩ ?_
      ⟨_, herase t₀ ht₀ hvt₀⟩ ?_ ?_
    · intro e he
      obtain ⟨hve, he⟩ := hmem.1 he
      have h3 := hT.card_eq _ he
      rw [card_insert_of_notMem hve] at h3
      exact ⟨⟨card_pos.1 (by omega), _, he, subset_insert v e⟩, by omega⟩
    · intro w
      rcases eq_or_ne v w with rfl | hvw
      · rw [filter_eq_empty_iff.2 fun e he => (hmem.1 he).1]
        simp
      have hle : (Z.filter (w ∈ ·)).card ≤ degree T {v, w} := by
        refine card_le_card_of_injOn (insert v ·) (fun e he => ?_) fun e he e' he' hee => ?_
        · obtain ⟨he, hwe⟩ := mem_filter.1 he
          exact mem_filter.2 ⟨(hmem.1 he).2, by simp [insert_subset_iff, hwe]⟩
        · have h1 := (hmem.1 (mem_filter.1 he).1).1
          have h2 := (hmem.1 (mem_filter.1 he').1).1
          rw [← erase_insert h1, ← erase_insert h2]
          exact congrArg (·.erase v) hee
      refine hle.trans ?_
      by_cases he : ({v, w} : Finset E) ∈ edges T
      · exact h.degree_le _ he
      · rw [degree, filter_eq_empty_iff.2 fun t ht hsub =>
          he (mem_edges.2 ⟨card_pair hvw, t, ht, hsub⟩)]
        simp
    · have key : ∀ s, ReflTransGen (Adj T (v ∈ ·)) t₀ s →
          ∀ a ∈ t₀.erase v, ∀ b ∈ s.erase v, ReflTransGen (EdgeLinked Z) a b := by
        intro s hs
        induction hs with
        | refl => exact fun a ha b hb => .single ⟨_, herase t₀ ht₀ hvt₀, ha, hb⟩
        | @tail s t _ hst ih =>
          obtain ⟨hs, ht, e, he, hve, hes, het⟩ := hst
          obtain ⟨w, hw, hwv⟩ := exists_mem_ne (by rw [(mem_edges.1 he).1]; norm_num) v
          exact fun a ha b hb => (ih a ha w (mem_erase.2 ⟨hwv, hes hw⟩)).tail
            ⟨_, herase t ht (het hve), mem_erase.2 ⟨hwv, het hw⟩, hb⟩
      have hall : ∀ e ∈ Z, ∀ a ∈ t₀.erase v, ∀ b ∈ e, ReflTransGen (EdgeLinked Z) a b :=
        fun e he a ha b hb => by
          obtain ⟨hve, he⟩ := hmem.1 he
          exact key _ (h.star_connected v t₀ ht₀ hvt₀ _ he (mem_insert_self v e)) a ha b
            (by rwa [erase_insert hve])
      obtain ⟨c, hc⟩ : (t₀.erase v).Nonempty := card_pos.1 (by
        rw [card_erase_of_mem hvt₀, hT.card_eq _ ht₀]; norm_num)
      exact fun e he e' he' a ha b hb =>
        (HandleCalculus.LineField.edgeLinked_symm (hall e he c hc a ha)).trans
          (hall e' he' c hc b hb)
  · intro h
    refine ⟨hT.card_eq, fun e he => ?_, fun v s hs hvs t ht hvt => ?_⟩
    · obtain ⟨he2, t, ht, het⟩ := mem_edges.1 he
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 he2
      rw [degree_pair hT]
      rcases FurtherTheory.SurfaceLinks.ncard_triangles h hab
        ⟨insert_nonempty a _, t, ht, het⟩ with h | h <;> omega
    · have hst := FurtherTheory.SurfaceLinks.reflTransGen_triangles h (v := v)
        (by simpa [← and_assoc, ← mem_iff hT] using And.intro hs hvs)
        (by simpa [← and_assoc, ← mem_iff hT] using And.intro ht hvt)
      refine ReflTransGen.mono (fun p q hpq => ?_) _ _ hst
      obtain ⟨⟨hp, hp3, hvp⟩, ⟨hq, hq3, hvq⟩, w, hvw, hwp, hwq⟩ := hpq
      have hpT := (mem_iff hT).2 ⟨hp, hp3⟩
      exact ⟨hpT, (mem_iff hT).2 ⟨hq, hq3⟩, {v, w},
        mem_edges.2 ⟨card_pair hvw, p, hpT, by simp [insert_subset_iff, hvp, hwp]⟩, by simp,
        by simp [insert_subset_iff, hvp, hwp], by simp [insert_subset_iff, hvq, hwq]⟩

/-- Every combinatorial surface with boundary is the complex of its triangles. -/
theorem exists_complex_eq {K : SimplicialComplex ℝ E}
    (hK : K.IsCombinatorialManifoldWithBoundary 2) :
    ∃ (T : Finset (Finset E)) (hT : IsEmbedded T id), hT.complex = K := by
  have hfin : {t | t ∈ K.faces ∧ t.card = 3}.Finite := hK.1.subset fun _ h => h.1
  have hmem : ∀ {t}, t ∈ hfin.toFinset ↔ t ∈ K.faces ∧ t.card = 3 := hfin.mem_toFinset
  have hT : IsEmbedded hfin.toFinset id := IsEmbedded.of_subset_faces (K := K)
    (fun t ht => (hmem.1 ht).2) fun t ht => (hmem.1 ht).1
  refine ⟨_, hT, SimplicialComplex.ext (Set.Subset.antisymm ?_ fun s hs => ?_)⟩
  · rintro s ⟨hs, t, ht, hst⟩
    exact K.down_closed (hmem.1 ht).1 hst hs
  · have hne := K.nonempty_of_mem_faces hs
    have hpair : ∀ v w : E, v ≠ w → {v, w} ∈ K.faces → ∃ t ∈ hfin.toFinset, {v, w} ⊆ t :=
      fun v w hvw he => by
        obtain ⟨t, ht, ht3, hv, hw⟩ := Set.nonempty_of_ncard_ne_zero
          (s := {t | t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t}) (by
            rcases FurtherTheory.SurfaceLinks.ncard_triangles hK hvw he with h | h <;> omega)
        exact ⟨t, hmem.2 ⟨ht, ht3⟩, by simp [insert_subset_iff, hv, hw]⟩
    have h3 := FurtherTheory.RegionGleam.card_le_of_isCombinatorialManifoldWithBoundary hK hs
    have h0 := hne.card_pos
    refine ⟨hne, ?_⟩
    obtain h | h | h : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
    · obtain ⟨v, rfl⟩ := card_eq_one.1 h
      obtain ⟨x, hx, -⟩ := (FurtherTheory.SurfaceLinks.space_link hK hs).2.1
      obtain ⟨u, hu, -⟩ := mem_space_iff.1 hx
      obtain ⟨w, hw⟩ := (K.link {v}).nonempty_of_mem_faces hu
      obtain ⟨hvw, he⟩ := FurtherTheory.SurfaceLinks.singleton_mem_link.1
        ((K.link {v}).down_closed hu (singleton_subset_iff.2 hw) (singleton_nonempty w))
      obtain ⟨t, ht, hsub⟩ := hpair v w hvw he
      exact ⟨t, ht, (by simp : {v} ⊆ ({v, w} : Finset E)).trans hsub⟩
    · obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.1 h
      exact hpair v w hvw hs
    · exact ⟨s, hmem.2 ⟨hs, h⟩, subset_rfl⟩

/-- The boundary edges of a set of triangles cover the boundary of its complex. -/
theorem space_boundary (hT : IsEmbedded T id) :
    (hT.complex.boundary 2).space = ⋃ e ∈ boundary T, convexHull ℝ (e : Set E) := by
  have hmem : ∀ u : Finset E, u ∈ boundary T ↔ u ∈ hT.complex.faces ∧ u.card = 2 ∧
      ∃! w, w ∈ hT.complex.faces ∧ u ⊆ w ∧ w.card = 3 := fun u => by
    rw [boundary, mem_filter, mem_edges, degree, card_eq_one]
    have hone : (∃ t, T.filter (u ⊆ ·) = {t}) ↔
        ∃! w, w ∈ hT.complex.faces ∧ u ⊆ w ∧ w.card = 3 := by
      refine exists_congr fun t => ?_
      rw [eq_singleton_iff_unique_mem]
      simp only [mem_filter, mem_iff hT, and_right_comm, and_assoc]
    rw [hone]
    constructor
    · rintro ⟨⟨h2, t, ht, hut⟩, h⟩
      exact ⟨⟨card_pos.1 (by omega), t, ht, hut⟩, h2, h⟩
    · rintro ⟨⟨-, t, ht, hut⟩, h2, h⟩
      exact ⟨⟨h2, t, ht, hut⟩, h⟩
  ext x
  simp only [mem_space_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, ⟨-, u, hu, hsu, h2, h⟩, hx⟩
    exact ⟨u, (hmem u).2 ⟨hu, h2, h⟩, convexHull_mono (coe_subset.2 hsu) hx⟩
  · rintro ⟨u, hu, hx⟩
    obtain ⟨hu, h2, h⟩ := (hmem u).1 hu
    exact ⟨u, ⟨hu, u, hu, subset_rfl, h2, h⟩, hx⟩

/-- A surface made of triangles is connected through its edges exactly when the set it covers is
connected. -/
theorem isConnected_iff (hT : IsEmbedded T id) (h : IsSurface T) :
    Canon.TriangleSurface.IsConnected T ↔ IsConnected hT.complex.space := by
  have hne : ∀ t ∈ T, t.Nonempty := fun t ht =>
    card_pos.1 (by rw [hT.card_eq t ht]; norm_num)
  constructor
  · rintro ⟨hTne, hc⟩
    rw [hT.complex_space]
    refine IsConnected.biUnion_of_reflTransGen (t := (T : Set (Finset E))) hTne
      (fun t ht => (convex_convexHull ℝ _).isConnected
        (convexHull_nonempty_iff.2 (hne t ht))) fun s hs t ht =>
          ReflTransGen.mono (fun p q ⟨hp, _, e, he, _, hep, heq⟩ => ⟨?_, hp⟩) _ _ (hc s hs t ht)
    obtain ⟨x, hx⟩ := card_pos.1 (by rw [(mem_edges.1 he).1]; norm_num : 0 < e.card)
    exact ⟨x, subset_convexHull ℝ _ (hep hx), subset_convexHull ℝ _ (heq hx)⟩
  · intro hc
    have hTne : T.Nonempty := by
      obtain ⟨x, hx⟩ := hc.nonempty
      obtain ⟨s, ⟨-, t, ht, -⟩, -⟩ := mem_space_iff.1 hx
      exact ⟨t, ht⟩
    refine ⟨hTne, fun s hs t ht => ?_⟩
    have hvert : ∀ t ∈ T, ∀ v ∈ t, {v} ∈ hT.complex.faces := fun t ht v hv =>
      ⟨singleton_nonempty v, t, ht, singleton_subset_iff.2 hv⟩
    obtain ⟨v, hv⟩ := hne s hs
    obtain ⟨w, hw⟩ := hne t ht
    have hvw := FurtherTheory.SurfaceLinks.preconnected_edgeGraph hT.finite_complex
      hc.isPreconnected ⟨v, hvert s hs v hv⟩ ⟨w, hvert t ht w hw⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hvw
    have hstar : ∀ v, ∀ s ∈ T, v ∈ s → ∀ t ∈ T, v ∈ t → ReflTransGen (Adj T fun _ => True) s t :=
      fun v s hs hvs t ht hvt => ReflTransGen.mono
        (fun p q ⟨hp, hq, e, he, _, hep, heq⟩ => ⟨hp, hq, e, he, trivial, hep, heq⟩) _ _
        (h.star_connected v s hs hvs t ht hvt)
    have key : ∀ b : {w : E // {w} ∈ hT.complex.faces},
        ReflTransGen (FurtherTheory.SurfaceLinks.edgeGraph hT.complex).Adj
          ⟨v, hvert s hs v hv⟩ b →
        ∀ t ∈ T, b.1 ∈ t → ReflTransGen (Adj T fun _ => True) s t := by
      intro b hb
      induction hb with
      | refl => exact hstar v s hs hv
      | @tail a b _ hab ih =>
        obtain ⟨-, -, r, hr, hsub⟩ := hab
        rw [insert_subset_iff, singleton_subset_iff] at hsub
        exact fun t ht hbt => (ih r hr hsub.1).trans (hstar b.1 r hr hsub.2 t ht hbt)
    exact key _ hvw t ht hw

/-- Triangles in general position outside a set: two of their faces with a common inner point there
span the space, exactly when their complexes are transverse. In a space of dimension at least three
such faces have together at least five vertices. -/
theorem transversal_iff {P : Finset (Finset E)} (hT : IsEmbedded T id) (hP : IsEmbedded P id)
    (hE : 3 ≤ Module.finrank ℝ E) (A : Set E) :
    (∀ t ∈ T, ∀ τ ∈ P, ∀ a ⊆ t, ∀ f ⊆ τ, ∀ x ∈ openFace a, x ∈ openFace f → x ∉ A →
      5 ≤ a.card + f.card ∧ affineSpan ℝ (↑(a ∪ f) : Set E) = ⊤) ↔
      Polyhedral.IsTransverse hT.complex hP.complex A := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  constructor
  · rintro h s ⟨hs, t, ht, hst⟩ u ⟨hu, τ, hτ, huτ⟩ x hx hxs hxu
    obtain ⟨a, ha, -, hxa⟩ := Canon.exists_mem_openFace hxs
    obtain ⟨f, hf, -, hxf⟩ := Canon.exists_mem_openFace hxu
    refine top_unique ((h t ht τ hτ a (ha.trans hst) f (hf.trans huτ) x hxa hxf hx).2.ge.trans
      (affineSpan_mono ℝ ?_))
    rw [coe_union]
    exact Set.union_subset_union ha hf
  · intro h t ht τ hτ a hat f hfτ x hxa hxf hx
    have hne : ∀ {s : Finset E}, x ∈ openFace s → s.Nonempty := fun {s} ⟨w, _, hw, _⟩ =>
      nonempty_of_sum_ne_zero (hw.trans_ne one_ne_zero)
    have ha : a ∈ hT.complex.faces := ⟨hne hxa, t, ht, hat⟩
    have hf : f ∈ hP.complex.faces := ⟨hne hxf, τ, hτ, hfτ⟩
    have hxa' := Canon.openFace_subset_convexHull a hxa
    have hxf' := Canon.openFace_subset_convexHull f hxf
    have htop := h a ha f hf x hx hxa' hxf'
    rw [← coe_union] at htop
    refine ⟨?_, htop⟩
    have hdim := Canon.finrank_inf_vectorSpan_add (convexHull_subset_affineSpan _ hxa')
      (convexHull_subset_affineSpan _ hxf') htop
    have hcard : ∀ {K : SimplicialComplex ℝ E} {s : Finset E}, s ∈ K.faces →
        Module.finrank ℝ (vectorSpan ℝ (s : Set E)) + 1 = s.card := fun {K s} hs => by
      have := (K.nonempty_of_mem_faces hs).to_subtype
      have h := (K.indep hs).finrank_vectorSpan_add_one
      rwa [Subtype.range_coe_subtype, Fintype.card_coe] at h
    have := hcard ha
    have := hcard hf
    omega

/-- A surface across the cells of a frame in a space of dimension at least three is the set of
triangles of a spanning surface of the link that is in general position to the complex of the
cells. -/
theorem isTransverse_iff {C : Type*} {F : Canon.Flyping.Frame C} (S : Canon.Flyping.FrameCells F E)
    (hE : 3 ≤ Module.finrank ℝ E) :
    S.IsTransverse T ↔ ∃ K : SimplicialComplex ℝ E,
      Polyhedral.IsTransverseSpanningSurface K S.isEmbedded.complex S.linkSet ∧
        ∀ t, t ∈ T ↔ t ∈ K.faces ∧ t.card = 3 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  constructor
  · intro h
    have hb := (space_boundary h.isEmbedded).trans h.boundary_space
    refine ⟨h.isEmbedded.complex, ⟨?_, (isConnected_iff h.isEmbedded h.isSurface).1 h.isConnected,
      ?_, hb, (transversal_iff h.isEmbedded S.isEmbedded hE _).1 h.transversal⟩,
      fun t => mem_iff h.isEmbedded⟩
    · convert (isSurface_iff h.isEmbedded).1 h.isSurface
    · obtain ⟨e, he⟩ := h.boundary_nonempty
      obtain ⟨x, hx⟩ := card_pos.1
        (show 0 < e.card by rw [(mem_edges.1 (mem_filter.1 he).1).1]; norm_num)
      rw [← h.boundary_space]
      exact ⟨x, Set.mem_biUnion he (subset_convexHull ℝ _ hx)⟩
  · rintro ⟨K, hK, hKT⟩
    have hsurf : K.IsCombinatorialManifoldWithBoundary 2 := by convert hK.isSurface
    obtain ⟨T', hT', rfl⟩ := exists_complex_eq hsurf
    obtain rfl : T = T' := ext fun t => (hKT t).trans (mem_iff hT').symm
    have hS := (isSurface_iff hT').2 hsurf
    have hb := (space_boundary hT').symm.trans hK.space_boundary
    refine ⟨hT', hS, (isConnected_iff hT' hS).2 hK.isConnected, ?_, hb,
      (transversal_iff hT' S.isEmbedded hE _).2 hK.isTransverse⟩
    obtain ⟨x, hx⟩ := hb ▸ hK.nonempty
    obtain ⟨e, he, -⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨e, he⟩

end Published3.Links.TransverseSurface
