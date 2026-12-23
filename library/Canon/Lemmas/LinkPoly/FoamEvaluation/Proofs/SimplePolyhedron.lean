/-
The polyhedron of a closed foam is a simple polyhedron.
-/
import Canon.Lemmas.Links2.Proofs.SpineComplex.Agreement
import Canon.Lemmas.LinkPoly.FoamEvaluation.BoundaryLink
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmbeddedPolyhedron
import Canon.Lemmas.LinkPoly.FoamEvaluation.LinkTransport
import Canon.Lemmas.LinkPoly.FoamEvaluation.Proofs.SimpleLinks

/-!
# Closed foams as simple polyhedra

The triangles of a foam, glued along their common edges and vertices, make up a polyhedron.  The
foam is closed exactly when this is a simple polyhedron: every point has a neighbourhood like a
disc, like three half discs with a common diameter or like the cone over the edges of a tetrahedron.
Conversely, in every triangulation of a simple polyhedron the links of the vertices are those of
the interior points of foams.

## Main definitions

* `GlFoam.IsTriangulation`: the simplicial complex that consists of given triangles.

## Main results

* `GlFoam.IsTriangulation.isSimpleSpine_iff`: triangulated simple polyhedra and links.
* `GlFoam.Foam.isSimpleSpine_polyhedron_iff`: closed foams are simple polyhedra.
* `GlFoam.Foam.isSpinePointOfKind_disc_iff`: the regular points are those off the bindings.
-/

open Geometry Canon.GluingSpines SpinePointKinds TetrahedralCone

namespace GlFoam

open Triangulation

variable {α : Type} {T : ℕ} {vertex : Fin T → Fin 3 → α}

/-- Two vertices are joined by an edge if they are different corners of a triangle. -/
theorem mem_neighbours_iff (hv : ∀ t, Function.Injective (vertex t)) {v w : α} :
    w ∈ neighbours vertex v ↔ w ≠ v ∧ ∃ t, v ∈ Set.range (vertex t) ∧ w ∈ Set.range (vertex t) := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨?_, s.1, mem_range_of_edge hs⟩
    rintro rfl
    have : tail vertex s = head vertex s := by
      rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1.trans h2.symm
    have := hv s.1 this
    omega
  · rintro ⟨hne, t, hvt, hwt⟩
    obtain ⟨k, hk⟩ := exists_side hvt hwt hne.symm
    exact ⟨(t, k), hk⟩

variable [DecidableEq α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : SimplicialComplex ℝ E} {place : α → E}

/-- The simplicial complex consists of the triangles with the corners `vertex`, which have their
places in a normed space, and of their faces. -/
structure IsTriangulation (L : SimplicialComplex ℝ E) (vertex : Fin T → Fin 3 → α)
    (place : α → E) : Prop where
  vertex_injective : ∀ t, Function.Injective (vertex t)
  injOn : Set.InjOn place (points vertex)
  mem_faces_iff : ∀ s : Finset E,
    s ∈ L.faces ↔ s.Nonempty ∧ ∃ t, (s : Set E) ⊆ Set.range (place ∘ vertex t)

private theorem vertex_mem (t : Fin T) (i : Fin 3) : vertex t i ∈ points vertex :=
  Finset.mem_image_of_mem _ (Finset.mem_univ (t, i))

namespace IsTriangulation

section Triangle

variable [DecidableEq E]

omit [DecidableEq α] [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem subset_triangle {s : Finset E} {t : Fin T}
    (hs : (s : Set E) ⊆ Set.range (place ∘ vertex t)) :
    s ⊆ Finset.univ.image (place ∘ vertex t) := by
  rwa [← Finset.coe_subset, Finset.coe_image, Finset.coe_univ, Set.image_univ]

variable (h : IsTriangulation L vertex place)
include h

private theorem triangle_mem (t : Fin T) : Finset.univ.image (place ∘ vertex t) ∈ L.faces :=
  (h.mem_faces_iff _).2 ⟨Finset.univ_nonempty.image _, t, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩

private theorem card_triangle (t : Fin T) : (Finset.univ.image (place ∘ vertex t)).card = 3 := by
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  exact fun i j hij => h.vertex_injective t (h.injOn (vertex_mem t i) (vertex_mem t j) hij)

end Triangle

variable (h : IsTriangulation L vertex place)
include h

theorem finite : L.faces.Finite := by
  classical
  refine (Set.finite_iUnion fun t =>
    (Finset.univ.image (place ∘ vertex t)).powerset.finite_toSet).subset fun s hs => ?_
  obtain ⟨-, t, ht⟩ := (h.mem_faces_iff s).1 hs
  exact Set.mem_iUnion.2 ⟨t, Finset.mem_coe.2 (Finset.mem_powerset.2 (subset_triangle ht))⟩

theorem space_eq : L.space = ⋃ t, convexHull ℝ (Set.range (place ∘ vertex t)) := by
  classical
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun s hs => ?_) (Set.iUnion_subset fun t => ?_)
  · obtain ⟨-, t, ht⟩ := (h.mem_faces_iff s).1 hs
    exact (convexHull_mono ht).trans (Set.subset_iUnion_of_subset t subset_rfl)
  · have := L.convexHull_subset_space (h.triangle_mem t)
    rwa [Finset.coe_image, Finset.coe_univ, Set.image_univ] at this

/-- The links of the vertices as graphs and as sets of edges. -/
theorem isInteriorLink_iff [DecidableEq E] (hL : L.faces.Finite) {v : α} (hv : v ∈ points vertex) :
    IsInteriorLink (linkGraph vertex v) ↔ ∃ n, IsSpineLink (linkEdges hL (place v)) n := by
  have hsub : neighbours vertex v ⊆ points vertex := fun w hw => by
    obtain ⟨-, t, -, i, rfl⟩ := (mem_neighbours_iff h.vertex_injective).1 hw
    exact vertex_mem t i
  let f : neighbours vertex v → E := fun w => place w
  have hf : Function.Injective f := fun x y hxy =>
    Subtype.ext (h.injOn (hsub x.2) (hsub y.2) hxy)
  have : Finite (neighbours vertex v) := ((points vertex).finite_toSet.subset hsub).to_subtype
  let Γ : Finset (Finset (neighbours vertex v)) :=
    (Set.toFinite {e | ∃ x y, (linkGraph vertex v).Adj x y ∧ {x, y} = e}).toFinset
  have hΓ (e) : e ∈ Γ ↔ ∃ x y, (linkGraph vertex v).Adj x y ∧ {x, y} = e :=
    Set.Finite.mem_toFinset _
  have hlink : linkEdges hL (place v) = Γ.image (Finset.image f) := by
    ext e
    rw [mem_linkEdges, h.mem_faces_iff, Finset.mem_image]
    constructor
    · rintro ⟨hve, hc, -, t, ht⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff] at ht
      obtain ⟨⟨k, hk⟩, ⟨i, rfl⟩, ⟨j, rfl⟩⟩ := ht
      obtain rfl : vertex t k = v := h.injOn (vertex_mem t k) hv hk
      have hn {l : Fin 3} (hl : place (vertex t l) ≠ place (vertex t k)) :
          vertex t l ∈ neighbours vertex (vertex t k) :=
        (mem_neighbours_iff h.vertex_injective).2
          ⟨fun h => hl (congrArg place h), t, ⟨k, rfl⟩, l, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hve
      refine ⟨{⟨_, hn (Ne.symm hve.1)⟩, ⟨_, hn (Ne.symm hve.2)⟩}, (hΓ _).2
        ⟨_, _, ⟨fun h => hab (congrArg place (Subtype.ext_iff.1 h)), t, ⟨k, rfl⟩, ⟨i, rfl⟩,
          ⟨j, rfl⟩⟩, rfl⟩, ?_⟩
      rw [Finset.image_insert, Finset.image_singleton]
      rfl
    · rintro ⟨e, he, rfl⟩
      obtain ⟨x, y, ⟨hxy, t, ⟨k, rfl⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩, rfl⟩ := (hΓ e).1 he
      have hne (z : neighbours vertex (vertex t k)) : place (vertex t k) ≠ f z := fun e =>
        ((mem_neighbours_iff h.vertex_injective).1 z.2).1 (h.injOn hv (hsub z.2) e).symm
      rw [Finset.image_insert, Finset.image_singleton]
      refine ⟨by simp [hne], Finset.card_pair (hf.ne hxy), by simp, t, ?_⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      exact ⟨⟨k, rfl⟩, ⟨i, congrArg place hi⟩, ⟨j, congrArg place hj⟩⟩
  rw [isInteriorLink_iff_exists_isSpineLink hΓ, hlink]
  · exact exists_congr fun n => (Published2.Links.SimpleLink.isSpineLink_image_iff
      (fun _ _ => Set.subset_univ _) hf.injOn).symm
  · rintro ⟨w, hw⟩
    obtain ⟨hwv, t, ⟨i, rfl⟩, ⟨j, rfl⟩⟩ := (mem_neighbours_iff h.vertex_injective).1 hw
    obtain ⟨k, hki, hkj⟩ := (by decide : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j) i j
    exact ⟨⟨vertex t k, (mem_neighbours_iff h.vertex_injective).2
      ⟨(h.vertex_injective t).ne hki, t, ⟨i, rfl⟩, ⟨k, rfl⟩⟩⟩,
      fun e => (h.vertex_injective t).ne hkj (congrArg Subtype.val e).symm,
      t, ⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩⟩

/-- **Triangulated simple polyhedra**: the space of a complex of triangles is a simple polyhedron if
and only if there is a triangle and all vertices have the links of interior points of foams. -/
theorem isSimpleSpine_iff [FiniteDimensional ℝ E] :
    IsSimpleSpine L.space ↔ 0 < T ∧ ∀ v ∈ points vertex, IsInteriorLink (linkGraph vertex v) := by
  classical
  have hiff := Published2.Links.SpineComplex.isSpineComplex_iff (L := L)
  rw [and_iff_right h.finite] at hiff
  rw [← hiff]
  constructor
  · rintro ⟨hL, s, hs⟩
    obtain ⟨-, t, -⟩ := (h.mem_faces_iff s).1 hs
    refine ⟨t.pos, fun v hv => (h.isInteriorLink_iff hL.finite hv).2 (hL.link _ ?_)⟩
    obtain ⟨⟨t, i⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact (h.mem_faces_iff _).2 ⟨by simp, t, by simp⟩
  · rintro ⟨hT, hL⟩
    refine ⟨⟨h.finite, fun s hs => ?_, fun s hs => ?_, fun q hq => ?_⟩, _, h.triangle_mem ⟨0, hT⟩⟩
    · obtain ⟨-, t, ht⟩ := (h.mem_faces_iff s).1 hs
      exact (Finset.card_le_card (subset_triangle ht)).trans (h.card_triangle t).le
    · obtain ⟨-, t, ht⟩ := (h.mem_faces_iff s).1 hs
      exact ⟨_, h.triangle_mem t, subset_triangle ht, h.card_triangle t⟩
    · obtain ⟨-, t, ht⟩ := (h.mem_faces_iff _).1 hq
      obtain ⟨i, rfl⟩ := ht (Finset.mem_coe.2 (Finset.mem_singleton_self q))
      exact (h.isInteriorLink_iff h.finite (vertex_mem t i)).1 (hL _ (vertex_mem t i))

section Singular

variable [DecidableEq E] (ht : Function.Injective fun t => Finset.univ.image (vertex t))
include ht

/-- As many triangles as sides along an edge. -/
private theorem card_trianglesAt (hL : L.faces.Finite) (s : Fin T × Fin 3) :
    (trianglesAt hL {place (tail vertex s), place (head vertex s)}).card =
      (sidesAlong vertex s).card := by
  classical
  rw [card_sidesAlong_eq h.vertex_injective rfl, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine (Finset.card_bij (fun t _ => Finset.univ.image (place ∘ vertex t)) (fun t hts => ?_)
    (fun t _ t' _ he => ?_) fun τ hτ => ?_).symm
  · refine Finset.mem_filter.2
      ⟨(Canon.mem_topFaces hL).2 ⟨h.triangle_mem _, h.card_triangle _⟩, ?_⟩
    obtain ⟨-, ⟨i, hi⟩, ⟨j, hj⟩⟩ := Finset.mem_filter.1 hts
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, ← hi, ← hj]
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
      Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  · refine ht (Finset.coe_injective <| (h.injOn.image_eq_image_iff ?_ ?_).1 ?_)
    · simpa [Set.subset_def] using vertex_mem t
    · simpa [Set.subset_def] using vertex_mem t'
    · simpa [← Set.range_comp, Function.comp_def] using
        congrArg (fun s : Finset E => (s : Set E)) he
  · obtain ⟨hτ, hs⟩ := Finset.mem_filter.1 hτ
    obtain ⟨hτ, hc⟩ := (Canon.mem_topFaces hL).1 hτ
    obtain ⟨-, t, hτt⟩ := (h.mem_faces_iff τ).1 hτ
    obtain rfl := Finset.eq_of_subset_of_card_le (subset_triangle hτt)
      ((h.card_triangle t).trans hc.symm).le
    have hmem {v : α} (hv : v ∈ points vertex)
        (hp : place v ∈ Finset.univ.image (place ∘ vertex t)) : v ∈ Set.range (vertex t) := by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hp
      exact ⟨i, h.injOn (vertex_mem t i) hv hi⟩
    obtain ⟨h1, h2⟩ := Finset.insert_subset_iff.1 hs
    exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem (vertex_mem _ _) h1,
      hmem (vertex_mem _ _) (Finset.singleton_subset_iff.1 h2)⟩, rfl⟩

/-- The singular set consists of the edges in bindings. -/
theorem mem_singularSet_iff (hL : L.faces.Finite) {p : E} : p ∈ singularSet hL ↔
    ∃ s, IsBinding vertex s ∧ p ∈ segment ℝ (place (tail vertex s)) (place (head vertex s)) := by
  simp only [singularSet, Set.mem_iUnion₂]
  constructor
  · rintro ⟨e, ⟨he, hc, h3⟩, hp⟩
    obtain ⟨-, t, ht'⟩ := (h.mem_faces_iff e).1 he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    rw [Finset.coe_pair, Set.pair_subset_iff] at ht'
    obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := ht'
    obtain ⟨k, hk⟩ := exists_side (vertex := vertex) ⟨i, rfl⟩ ⟨j, rfl⟩
      fun h => hab (congrArg place h)
    have hs : ({place (vertex t i), place (vertex t j)} : Finset E) =
        {place (tail vertex (t, k)), place (head vertex (t, k))} := by
      rcases Sym2.eq_iff.1 hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Finset.pair_comm]
    refine ⟨(t, k), (h.card_trianglesAt ht hL _).symm.trans (hs ▸ h3), ?_⟩
    rwa [← convexHull_pair, ← Finset.coe_pair, ← hs]
  · rintro ⟨s, hs, hp⟩
    refine ⟨{place (tail vertex s), place (head vertex s)}, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (h.mem_faces_iff _).2 ⟨by simp, s.1, by
        rw [Finset.coe_pair, Set.pair_subset_iff]
        exact ⟨⟨s.2, rfl⟩, ⟨s.2 + 1, rfl⟩⟩⟩
    · refine Finset.card_pair fun he => ?_
      have := h.vertex_injective s.1 (h.injOn (vertex_mem _ _) (vertex_mem _ _) he)
      omega
    · exact (h.card_trianglesAt ht hL s).trans hs
    · rwa [Finset.coe_pair, convexHull_pair]

end Singular

end IsTriangulation

section Polyhedron

/-- Spaces homeomorphic to simple polyhedra are simple polyhedra. -/
private theorem isSimpleSpine_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X ≃ₜ Y) (h : IsSimpleSpine Y) : IsSimpleSpine X := by
  obtain ⟨hne, hc, ht, hk⟩ := h
  refine ⟨hne.map φ.symm, φ.symm.compactSpace, φ.isEmbedding.t2Space, fun x => ?_⟩
  refine (hk (φ x)).imp ?_ (Or.imp ?_ ?_) <;>
    refine (kind_openEmbedding_iff φ.isOpenEmbedding ?_ x).1
  exacts [isConeModel_disc, isConeModel_tripleLine, isConeModel_vertexCone]

variable (F : Foam α)

/-- The unit vector of a vertex, with coordinates at the vertices of the foam only. -/
private def unit (v : α) : points F.vertex → ℝ := fun w => (Pi.single v 1 : α → ℝ) w

private theorem unit_vertex (t : Fin F.numTriangles) (i : Fin 3) :
    unit F (F.vertex t i) ∈ Set.range (Pi.basisFun ℝ (points F.vertex)) := by
  refine ⟨⟨_, vertex_mem t i⟩, ?_⟩
  ext w
  simp only [Pi.basisFun_apply, unit, Pi.single_apply, Subtype.ext_iff]

private theorem apply_eq_zero (x : F.polyhedron) {v : α} (hv : v ∉ points F.vertex) :
    x.1 v = 0 := by
  obtain ⟨t, ht⟩ := Set.mem_iUnion.1 x.2
  exact (Foam.mem_convexHull_vertex_iff.1 ht).2.1 v fun ⟨i, hi⟩ => hv (hi ▸ vertex_mem t i)

/-- The polyhedron of a foam as a simplicial complex. -/
private theorem exists_isTriangulation : ∃ L : SimplicialComplex ℝ (points F.vertex → ℝ),
    IsTriangulation L F.vertex (unit F) ∧
      ∃ φ : F.polyhedron ≃ₜ L.space, ∀ x w, (φ x : points F.vertex → ℝ) w = x.1 w := by
  classical
  let K : PreAbstractSimplicialComplex (points F.vertex → ℝ) :=
    { faces := {s | s.Nonempty ∧ ∃ t, (s : Set (points F.vertex → ℝ)) ⊆
        Set.range (unit F ∘ F.vertex t)}
      isRelLowerSet_faces := fun _ ⟨h, t, ht⟩ => ⟨h, fun _ hs hn => ⟨hn, t, subset_trans hs ht⟩⟩ }
  let L := SimplicialComplex.ofAffineIndependent (𝕜 := ℝ) K <| by
    refine (Pi.basisFun ℝ (points F.vertex)).linearIndependent.affineIndependent.range.mono ?_
    refine Set.iUnion₂_subset fun s hs => ?_
    obtain ⟨-, t, ht⟩ := hs
    refine ht.trans ?_
    rintro _ ⟨i, rfl⟩
    exact unit_vertex F t i
  have hL : IsTriangulation L F.vertex (unit F) := by
    refine ⟨F.vertex_injective, fun v hv w hw h => ?_, fun s => Iff.rfl⟩
    have h1 : unit F v ⟨v, hv⟩ = unit F w ⟨v, hv⟩ := congrFun h _
    by_contra hne
    simp [unit, Pi.single_eq_of_ne hne] at h1
  refine ⟨L, hL, ?_⟩
  let r : (α → ℝ) →ₗ[ℝ] (points F.vertex → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
  have hr : r '' F.polyhedron = L.space := by
    rw [hL.space_eq, Foam.polyhedron, Set.image_iUnion]
    refine Set.iUnion_congr fun t => ?_
    rw [LinearMap.image_convexHull, ← Set.range_comp]
    rfl
  have := isCompact_iff_compactSpace.1 F.isCompact_polyhedron
  have hc : Continuous fun x : F.polyhedron => r x :=
    continuous_pi fun w => (continuous_apply (w : α)).comp continuous_subtype_val
  have hi : Function.Injective fun x : F.polyhedron => r x := by
    refine fun x y hxy => Subtype.ext (funext fun v => ?_)
    by_cases hv : v ∈ points F.vertex
    · exact congrFun hxy ⟨v, hv⟩
    · rw [apply_eq_zero F x hv, apply_eq_zero F y hv]
  refine ⟨(hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (.setCongr ?_), fun x w => rfl⟩
  rw [← hr, ← Set.image_eq_range]

/-- **The three local models.**  A foam with a triangle is closed if and only if every point of its
polyhedron has a neighbourhood like a disc, like three half discs with a common diameter or like the
cone over the edges of a tetrahedron. -/
theorem Foam.isSimpleSpine_polyhedron_iff :
    IsSimpleSpine F.polyhedron ↔ F.IsClosed ∧ 0 < F.numTriangles := by
  obtain ⟨L, hL, φ, -⟩ := exists_isTriangulation F
  rw [F.isClosed_iff_links, and_comm, ← hL.isSimpleSpine_iff]
  exact ⟨isSimpleSpine_of_homeomorph φ.symm, isSimpleSpine_of_homeomorph φ⟩

variable {F}

/-- A point of the polyhedron lies on an edge if its other coordinates are zero. -/
private theorem mem_segment_iff {x : F.polyhedron} {y : points F.vertex → ℝ}
    (hy : ∀ w, y w = x.1 w) {a b : α} (hab : a ≠ b) :
    y ∈ segment ℝ (unit F a) (unit F b) ↔ ∀ v ∉ s(a, b), x.1 v = 0 := by
  constructor
  · rintro ⟨c, d, -, -, -, rfl⟩ v hv
    by_cases hv' : v ∈ points F.vertex
    · rw [Sym2.mem_iff, not_or] at hv
      rw [← hy ⟨v, hv'⟩]
      simp [unit, hv.1, hv.2]
    · exact apply_eq_zero F x hv'
  · intro h
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 x.2
    obtain ⟨h0, h1, h2⟩ := Foam.mem_convexHull_vertex_iff.1 ht
    refine ⟨x.1 a, x.1 b, h0 a, h0 b, ?_, ?_⟩
    · rw [← Finset.sum_pair hab, ← h2, ← Finset.sum_image fun i _ j _ h => F.vertex_injective t h]
      refine Finset.sum_congr_of_eq_on_inter (fun v _ hv => h1 v fun ⟨i, hi⟩ => hv ?_)
        (fun v _ hv => h v ?_) fun _ _ _ => rfl
      · exact hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · simpa using hv
    · ext w
      rw [hy]
      by_cases hwa : (w : α) = a
      · simp [unit, hwa, hab]
      by_cases hwb : (w : α) = b
      · simp [unit, hwb, hab.symm]
      · rw [h w (by simp [hwa, hwb])]
        simp [unit, hwa, hwb]

/-- **The regular points** of a closed foam, those with neighbourhoods like a disc, are the points
off the bindings. -/
theorem Foam.isSpinePointOfKind_disc_iff (hF : F.IsClosed) (x : F.polyhedron) :
    IsSpinePointOfKind F.polyhedron SpineModel.disc x ↔
      ∀ s, IsBinding F.vertex s → ∃ v ∉ edge F.vertex s, x.1 v ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := Set.mem_iUnion.1 x.2
  obtain ⟨L, hL, φ, hφ⟩ := exists_isTriangulation F
  have h : IsSimpleSpine L.space := hL.isSimpleSpine_iff.2 ⟨t.pos, F.isClosed_iff_links.1 hF⟩
  have := h.2.2.1
  have h1 : IsSpinePointOfKind L.space SpineModel.disc (φ x) ↔ φ x ∉ spineSingularSet L.space :=
    ⟨fun h1 h2 => h2.elim (fun h2 => not_disc_of_tripleLine h2 h1) fun h2 =>
      not_disc_of_vertexCone h2 h1, (h.2.2.2 (φ x)).resolve_right⟩
  rw [← kind_openEmbedding_iff φ.isOpenEmbedding isConeModel_disc, h1,
    mem_spineSingularSet_iff hL.finite h, hL.mem_singularSet_iff F.triangle_injective]
  push Not
  refine forall₂_congr fun s _ => ?_
  rw [mem_segment_iff (hφ x) fun he => ?_]
  · push Not
    rfl
  · have := F.vertex_injective s.1 he
    omega

end Polyhedron

end GlFoam
