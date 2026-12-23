/-
The facets of a closed foam are the components of its regular points.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.Proofs.SimplePolyhedron

/-!
# The facets as components of the regular points

The facets of a triangulated foam are the classes of its triangles joined across regular edges.  In
the polyhedron of a closed foam they are the connected components of the set of regular points,
those with neighbourhoods like a disc.

## Main results

* `GlFoam.Foam.exists_facet_equiv_connectedComponents`
-/

open SpineModel

namespace GlFoam.Foam

open Triangulation

variable {α : Type} [DecidableEq α] {F : Foam α}

/-- Triangles on both sides of a regular edge belong to one facet. -/
private theorem facet_eq_of_edge {a b : α} (hab : a ≠ b) {t t' : Fin F.numTriangles}
    (hb : ∀ s, edge F.vertex s = s(a, b) → ¬ IsBinding F.vertex s)
    (hat : a ∈ Set.range (F.vertex t)) (hbt : b ∈ Set.range (F.vertex t))
    (hat' : a ∈ Set.range (F.vertex t')) (hbt' : b ∈ Set.range (F.vertex t')) :
    F.facet t = F.facet t' := by
  obtain rfl | hne := eq_or_ne t t'
  · rfl
  obtain ⟨k, hk⟩ := Triangulation.exists_side hat hbt hab
  obtain ⟨k', hk'⟩ := Triangulation.exists_side hat' hbt' hab
  refine Quot.sound ⟨hne, k, k', hk.trans hk'.symm, ?_⟩
  have h1 : 1 < (sidesAlong F.vertex (t, k)).card := by
    refine Finset.one_lt_card.2 ⟨(t, k), ?_, (t', k'), ?_, fun h => hne (congrArg Prod.fst h)⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hk'.trans hk.symm⟩
  have h2 := F.sides_le (t, k)
  have h3 : (sidesAlong F.vertex (t, k)).card ≠ 3 := hb _ hk
  change (sidesAlong F.vertex (t, k)).card = 2
  omega

/-- The triangle of a foam in its polyhedron. -/
private def triangle (t : Fin F.numTriangles) : Set (α → ℝ) :=
  convexHull ℝ (Set.range fun i => (Pi.single (F.vertex t i) 1 : α → ℝ))

/-- The triangles at a regular point belong to one facet. -/
private theorem facet_eq_of_mem (hF : F.IsClosed) {x : α → ℝ}
    (hx : ∀ s, IsBinding F.vertex s → ∃ v ∉ edge F.vertex s, x v ≠ 0) {t t' : Fin F.numTriangles}
    (ht : x ∈ triangle t) (ht' : x ∈ triangle t') : F.facet t = F.facet t' := by
  obtain rfl | hne := eq_or_ne t t'
  · rfl
  obtain ⟨-, h0, h1⟩ := mem_convexHull_vertex_iff.1 ht
  obtain ⟨-, h0', -⟩ := mem_convexHull_vertex_iff.1 ht'
  have hmem {v : α} (hv : x v ≠ 0) : v ∈ Set.range (F.vertex t) ∧ v ∈ Set.range (F.vertex t') :=
    ⟨by_contra fun h => hv (h0 v h), by_contra fun h => hv (h0' v h)⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  set v := F.vertex t i
  by_cases h2 : ∃ w ≠ v, x w ≠ 0
  · -- a point inside an edge
    obtain ⟨w, hwv, hw⟩ := h2
    refine facet_eq_of_edge hwv.symm (fun s hs hb => ?_) (hmem hi).1 (hmem hw).1 (hmem hi).2
      (hmem hw).2
    obtain ⟨u, hu, hxu⟩ := hx s hb
    rw [hs, Sym2.mem_iff, not_or] at hu
    refine hne (triangle_eq hu.1 hu.2 hwv.symm ?_ ?_) <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exacts [⟨(hmem hxu).1, (hmem hi).1, (hmem hw).1⟩, ⟨(hmem hxu).2, (hmem hi).2, (hmem hw).2⟩]
  · -- a vertex
    push Not at h2
    have hb (w : α) (s) (hs : edge F.vertex s = s(v, w)) : ¬ IsBinding F.vertex s := fun h => by
      obtain ⟨u, hu, hxu⟩ := hx s h
      rw [hs, Sym2.mem_iff, not_or] at hu
      exact hxu (h2 u hu.1)
    have hv : v ∈ points F.vertex := Finset.mem_image_of_mem _ (Finset.mem_univ (t, i))
    have hnb {w : α} := mem_neighbours_iff (v := v) (w := w) F.vertex_injective
    have key {w w' : neighbours F.vertex v} (q : (linkGraph F.vertex v).Walk w w') :
        ∀ u u', v ∈ Set.range (F.vertex u) → (w : α) ∈ Set.range (F.vertex u) →
          v ∈ Set.range (F.vertex u') → (w' : α) ∈ Set.range (F.vertex u') →
            F.facet u = F.facet u' := by
      induction q with
      | @nil w =>
        exact fun u u' hu hw hu' hw' =>
          facet_eq_of_edge (hnb.1 w.2).1.symm (hb w) hu hw hu' hw'
      | @cons w c w' h q ih =>
        obtain ⟨-, m, hm, hwm, hcm⟩ := h
        exact fun u u' hu hw hu' hw' =>
          (facet_eq_of_edge (hnb.1 w.2).1.symm (hb w) hu hw hm hwm).trans (ih m u' hm hcm hu' hw')
    have hne {u : Fin F.numTriangles} (hu : v ∈ Set.range (F.vertex u)) :
        ∃ w : neighbours F.vertex v, (w : α) ∈ Set.range (F.vertex u) := by
      obtain ⟨j, hj⟩ := hu
      have h3 : F.vertex u (j + 1) ≠ v := fun h => by
        have := F.vertex_injective u (h.trans hj.symm)
        omega
      exact ⟨⟨_, hnb.2 ⟨h3, u, ⟨j, hj⟩, ⟨j + 1, rfl⟩⟩⟩, ⟨j + 1, rfl⟩⟩
    obtain ⟨w, hw⟩ := hne (hmem hi).1
    obtain ⟨w', hw'⟩ := hne (hmem hi).2
    obtain ⟨q⟩ := (F.isClosed_iff_links.1 hF v hv).1.preconnected w w'
    exact key q t t' (hmem hi).1 hw (hmem hi).2 hw'

/-- The regular points. -/
private def regular (F : Foam α) : Set F.polyhedron :=
  {x | IsSpinePointOfKind F.polyhedron disc x}

/-- The middle of a face that does not lie in a binding. -/
private theorem exists_regular (hF : F.IsClosed) {A : Finset α} (hA : A.Nonempty)
    (hb : ∀ s, IsBinding F.vertex s → ∃ v ∈ A, v ∉ edge F.vertex s) {t : Fin F.numTriangles}
    (ht : (A : Set α) ⊆ Set.range (F.vertex t)) :
    ∃ x : regular F, ∀ u, (A : Set α) ⊆ Set.range (F.vertex u) → x.1.1 ∈ triangle u := by
  let x : α → ℝ := fun v => if v ∈ A then (A.card : ℝ)⁻¹ else 0
  have hx (u) (hu : (A : Set α) ⊆ Set.range (F.vertex u)) : x ∈ triangle u := by
    refine mem_convexHull_vertex_iff.2 ⟨fun v => ?_, fun v hv => if_neg fun h => hv (hu h), ?_⟩
    · change 0 ≤ ite _ _ _
      positivity
    · rw [← Finset.sum_image fun i _ j _ h => F.vertex_injective u h, Finset.sum_ite_mem,
        Finset.inter_eq_right.2, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 hA.card_ne_zero)]
      rwa [← Finset.coe_subset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  refine ⟨⟨⟨x, Set.mem_iUnion.2 ⟨t, hx t ht⟩⟩, (isSpinePointOfKind_disc_iff hF _).2 fun s hs => ?_⟩,
    hx⟩
  obtain ⟨v, hv, hvs⟩ := hb s hs
  exact ⟨v, hvs, (if_pos hv).trans_ne (inv_ne_zero (Nat.cast_ne_zero.2 hA.card_ne_zero))⟩

/-- The regular points of a triangle are connected. -/
private theorem isPreconnected_regular (hF : F.IsClosed) (t : Fin F.numTriangles) :
    IsPreconnected {x : regular F | x.1.1 ∈ triangle t} := by
  have h : Topology.IsInducing fun x : regular F => x.1.1 :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [← h.isPreconnected_image]
  refine Convex.isPreconnected ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  have hxy : a • x.1.1 + b • y.1.1 ∈ triangle t := convex_convexHull ℝ _ hx hy ha hb hab
  refine ⟨⟨⟨_, Set.mem_iUnion.2 ⟨t, hxy⟩⟩, (isSpinePointOfKind_disc_iff hF _).2 fun s hs => ?_⟩,
    hxy, rfl⟩
  obtain rfl | ha := ha.eq_or_lt
  · obtain ⟨v, hv, h0⟩ := (isSpinePointOfKind_disc_iff hF _).1 y.2 s hs
    obtain rfl : b = 1 := by linarith
    exact ⟨v, hv, by simpa using h0⟩
  · obtain ⟨v, hv, h0⟩ := (isSpinePointOfKind_disc_iff hF _).1 x.2 s hs
    have h1 := ((mem_convexHull_vertex_iff.1 hx).1 v).lt_of_ne' h0
    have h2 := (mem_convexHull_vertex_iff.1 hy).1 v
    refine ⟨v, hv, ne_of_gt ?_⟩
    change 0 < a * x.1.1 v + b * y.1.1 v
    positivity

/-- **The facets are the components of the regular points.**  The facets of a closed foam correspond
to the connected components of the set of the points with neighbourhoods like a disc, the facet of
a triangle to the component that contains the regular points of the triangle. -/
theorem exists_facet_equiv_connectedComponents (hF : F.IsClosed) :
    ∃ e : Facet F.vertex ≃
        ConnectedComponents {x : F.polyhedron | IsSpinePointOfKind F.polyhedron disc x},
      ∀ t (x : {x : F.polyhedron | IsSpinePointOfKind F.polyhedron disc x}),
        x.1.1 ∈ convexHull ℝ (Set.range fun i => (Pi.single (F.vertex t i) 1 : α → ℝ)) →
          e (F.facet t) = x := by
  let S (t : Fin F.numTriangles) : Set (regular F) := {x | x.1.1 ∈ triangle t}
  have hS {t} {x y : regular F} (hx : x ∈ S t) (hy : y ∈ S t) :
      (x : ConnectedComponents (regular F)) = y :=
    ConnectedComponents.coe_eq_coe'.2
      ((isPreconnected_regular hF t).subset_connectedComponent hy hx)
  have hm (t) : ∃ x, x ∈ S t := by
    have hA : ((Finset.univ.image (F.vertex t) : Finset α) : Set α) ⊆ Set.range (F.vertex t) := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    have hb (s : Fin F.numTriangles × Fin 3) :
        ∃ v ∈ Finset.univ.image (F.vertex t), v ∉ edge F.vertex s := by
      by_contra! h
      have h1 : Finset.univ.image (F.vertex t) ⊆ {tail F.vertex s, head F.vertex s} :=
        fun v hv => by simpa [edge] using h v hv
      have h2 := (Finset.card_le_card h1).trans Finset.card_le_two
      rw [Finset.card_image_of_injective _ (F.vertex_injective t)] at h2
      simp at h2
    obtain ⟨x, hx⟩ := exists_regular hF (Finset.univ_nonempty.image _) (fun s _ => hb s) hA
    exact ⟨x, hx t hA⟩
  choose m hm using hm
  have hadj (t t') (h : RegularAdj F.vertex t t') :
      (m t : ConnectedComponents (regular F)) = m t' := by
    obtain ⟨-, k, k', he, hr⟩ := h
    have hA : (({tail F.vertex (t, k), head F.vertex (t, k)} : Finset α) : Set α) ⊆
        Set.range (F.vertex t) := by
      rw [Finset.coe_pair, Set.pair_subset_iff]
      exact ends_mem_range (t, k)
    have hb (s : Fin F.numTriangles × Fin 3) (hs : IsBinding F.vertex s) :
        ∃ v ∈ ({tail F.vertex (t, k), head F.vertex (t, k)} : Finset α), v ∉ edge F.vertex s := by
      by_contra! h
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h
      have h1 : edge F.vertex s = edge F.vertex (t, k) :=
        (Sym2.mem_and_mem_iff ((F.vertex_injective t).ne (by omega))).1 h
      have h2 : (sidesAlong F.vertex s).card = 3 := hs
      have h3 : (sidesAlong F.vertex (t, k)).card = 2 := hr
      rw [sidesAlong, h1] at h2
      exact absurd (h2.symm.trans h3) (by decide)
    obtain ⟨x, hx⟩ := exists_regular hF (Finset.insert_nonempty _ _) hb hA
    refine (hS (hm t) (hx t hA)).trans (hS (hx t' ?_) (hm t'))
    rw [Finset.coe_pair, Set.pair_subset_iff]
    exact mem_range_of_edge he.symm
  let e : Facet F.vertex → ConnectedComponents (regular F) :=
    Quot.lift (fun t => (m t : ConnectedComponents (regular F))) hadj
  refine ⟨Equiv.ofBijective e ⟨?_, fun c => ?_⟩, fun t x hx => hS (hm t) hx⟩
  · rintro ⟨t⟩ ⟨t'⟩ h
    have heq {u u'} {x : regular F} (hx : x ∈ S u) (hx' : x ∈ S u') : F.facet u = F.facet u' :=
      facet_eq_of_mem hF ((isSpinePointOfKind_disc_iff hF _).1 x.2) hx hx'
    let U (P : Facet F.vertex → Prop) : Set (regular F) := ⋃ u ∈ {u | P (F.facet u)}, S u
    have hU (P) : _root_.IsClosed (U P) := by
      refine (Set.toFinite _).isClosed_biUnion fun u _ => ?_
      exact ((Set.finite_range _).isCompact_convexHull ℝ).isClosed.preimage
        (continuous_subtype_val.comp continuous_subtype_val)
    have hclopen : IsClopen (U fun f => f = F.facet t) := by
      refine ⟨hU fun f => f = F.facet t, ?_⟩
      rw [← isClosed_compl_iff]
      convert hU fun f => f ≠ F.facet t using 1
      ext x
      simp only [U, Set.mem_compl_iff, Set.mem_iUnion₂, not_exists]
      constructor
      · intro hx
        obtain ⟨u, hu⟩ := Set.mem_iUnion.1 x.1.2
        exact ⟨u, fun h => hx u h hu, hu⟩
      · rintro ⟨u, hu, hxu⟩ u' hu' hxu'
        exact hu ((heq hxu hxu').trans hu')
    obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.1 (hclopen.connectedComponent_subset
      (Set.mem_biUnion (show t ∈ {u | F.facet u = F.facet t} from rfl) (hm t))
      (ConnectedComponents.coe_eq_coe'.1 h.symm))
    exact hu.symm.trans (heq hxu (hm t'))
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 x.1.2
    exact ⟨F.facet t, hS (hm t) ht⟩

end GlFoam.Foam
