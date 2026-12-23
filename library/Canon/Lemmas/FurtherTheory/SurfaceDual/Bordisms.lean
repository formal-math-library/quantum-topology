import Canon.Lemmas.FurtherTheory.SurfaceDual.EndSigns
import Canon.Lemmas.FurtherTheory.SurfaceDual.Signs
import Canon.Lemmas.FurtherTheory.SurfaceDual.Surfaces
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.GluedTriangulation
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.Triangulation.Purity

/-!
# Triangulated bordisms of closed curves as fillings

The boundary of a triangulated bordism consists of the simplices of its ends, so its signs orient
it relative to these, and a bordism of closed curves is a filling of its ends.

## Main results

* `FurtherTheory.SurfaceDual.mem_boundary_iff`: the boundary.
* `FurtherTheory.SurfaceDual.isOrientation_endComplex`: the orientation.
* `FurtherTheory.SurfaceDual.finsum_orderingSign_end`: its boundary at an end.
* `FurtherTheory.SurfaceDual.isFilling_endComplex`: the filling.
-/

open Finset Function AbstractSimplicialComplex Pachner DefectTQFT
open ShortProofs.TuraevViroExtended (carrier_map mem_carrier mem_stdRealization_iff
  map_mem_stdRealization map_apply_injective)
open scoped Manifold

namespace FurtherTheory.SurfaceDual

/-- **A triangulated part** consists of the images of its simplices. -/
theorem mem_range_iff {A M : Type*} [TopologicalSpace A] [TopologicalSpace M]
    {S : TriangulationB A} {T : TriangulationB M} {f : Fin S.numVertices → Fin T.numVertices}
    (hf : Injective f) (hmem : ∀ s ∈ S.faces, s.image f ∈ T.faces) {j : A → M}
    (hj : ∀ (z : S.complex.stdRealization) (x : T.complex.stdRealization),
      (∀ v, (x : Fin T.numVertices → ℝ) (f v) = (z : Fin S.numVertices → ℝ) v) →
      T.toHomeomorph x = j (S.toHomeomorph z)) (x : T.complex.stdRealization) :
    T.toHomeomorph x ∈ Set.range j ↔
      ∃ r ∈ S.faces, (x : Fin T.numVertices → ℝ) ∈ closedFace (r.image f) := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨⟨z, hz⟩, rfl⟩ := S.toHomeomorph.surjective a
    obtain ⟨r, hr, hzr⟩ := Set.mem_iUnion₂.1 hz
    let z' : stdSimplex ℝ (Fin S.numVertices) := ⟨z, hzr.1⟩
    have e := hj ⟨z, hz⟩ ⟨_, map_mem_stdRealization (K := S.complex) hf hmem (x := z') hz⟩
      (map_apply_injective hf z')
    obtain rfl := T.toHomeomorph.injective (e.trans ha)
    refine ⟨_, (mem_stdRealization_iff S.complex z').1 hz, (stdSimplex.map f z').2, fun v hv => ?_⟩
    by_contra h
    exact hv (carrier_map hf z' ▸ mem_carrier.2 h)
  · rintro ⟨r, hr, hx, h0⟩
    refine ⟨S.toHomeomorph ⟨fun v => x.1 (f v), Set.mem_iUnion₂.2 ⟨r, hr, ⟨fun v => hx.1 _, ?_⟩,
      fun v hv => h0 _ fun h => hv ((hf.mem_finset_image).1 h)⟩⟩, (hj _ _ fun _ => rfl).symm⟩
    rw [← hx.2, ← sum_subset (subset_univ (r.image f)) fun v _ hv => h0 v hv, sum_image hf.injOn]
    exact (sum_subset (subset_univ r) fun v _ hv =>
      h0 _ fun h => hv ((hf.mem_finset_image).1 h)).symm

section Ends

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} (t : BordismTriangulation W τ₁ τ₂)

/-- The images of the simplices of the two ends. -/
def endFaces : Set (Finset (Fin t.toTriangulation.numVertices)) :=
  image t.inVertex '' τ₁.toTriangulation.faces ∪ image t.outVertex '' τ₂.toTriangulation.faces

theorem apply_inVertex (z : τ₁.toTriangulation.complex.stdRealization)
    (x : t.toTriangulation.complex.stdRealization)
    (h : ∀ v, (x : Fin t.toTriangulation.numVertices → ℝ) (t.inVertex v) =
      (z : Fin τ₁.toTriangulation.numVertices → ℝ) v) :
    t.toTriangulation.toHomeomorph x = W.inEnd (τ₁.toTriangulation.toHomeomorph z) :=
  t.inVertex_apply z x _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h

theorem apply_outVertex (z : τ₂.toTriangulation.complex.stdRealization)
    (x : t.toTriangulation.complex.stdRealization)
    (h : ∀ v, (x : Fin t.toTriangulation.numVertices → ℝ) (t.outVertex v) =
      (z : Fin τ₂.toTriangulation.numVertices → ℝ) v) :
    t.toTriangulation.toHomeomorph x = W.outEnd (τ₂.toTriangulation.toHomeomorph z) :=
  t.outVertex_apply z x _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h

/-- The boundary consists of the simplices of the ends. -/
theorem mem_boundary_iff (x : t.toTriangulation.complex.stdRealization) :
    t.toTriangulation.toHomeomorph x ∈ (𝓡∂ (m + 1)).boundary W.carrier ↔
      ∃ s ∈ endFaces t, (x : Fin t.toTriangulation.numVertices → ℝ) ∈ closedFace s := by
  rw [W.boundary_eq, W.image_inCollar_zero, W.image_outCollar_zero]
  refine (or_congr
    (mem_range_iff t.strictMono_inVertex.injective t.inVertex_mem (apply_inVertex t) x)
    (mem_range_iff t.strictMono_outVertex.injective t.outVertex_mem (apply_outVertex t) x)).trans ?_
  simp only [endFaces, Set.mem_union, or_and_right, exists_or, Set.exists_mem_image]

/-- The numbered simplices of the two ends. -/
def endComplex : Set (Finset ℕ) :=
  numberedFaces τ₁.toTriangulation (fun v => (t.inVertex v : ℕ)) ∪
    numberedFaces τ₂.toTriangulation fun v => (t.outVertex v : ℕ)

/-- The two ends have no common vertex. -/
theorem disjoint_ends :
    Disjoint (vertexSet (numberedFaces τ₁.toTriangulation fun v => (t.inVertex v : ℕ)))
      (vertexSet (numberedFaces τ₂.toTriangulation fun v => (t.outVertex v : ℕ))) := by
  refine Set.disjoint_left.2 fun x h h' => ?_
  obtain ⟨a, -, rfl⟩ := exists_vertex_of_rename (isFiniteComplex_augment (Set.toFinite _)) h
  obtain ⟨b, -, e⟩ := exists_vertex_of_rename (isFiniteComplex_augment (Set.toFinite _)) h'
  have hp : ∀ i, (t.toTriangulation.complex.vertex i : Fin t.toTriangulation.numVertices → ℝ) ∈
      closedFace {i} := fun i => by
    rw [coe_vertex]
    exact single_mem_closedFace (mem_singleton_self i)
  obtain ⟨c, hc⟩ := (mem_range_iff t.strictMono_inVertex.injective t.inVertex_mem
    (j := W.inEnd) (apply_inVertex t) (t.toTriangulation.complex.vertex (t.inVertex a))).2
      ⟨{a}, τ₁.toTriangulation.singleton_mem a, image_singleton t.inVertex a ▸ hp _⟩
  obtain ⟨c', hc'⟩ := (mem_range_iff t.strictMono_outVertex.injective t.outVertex_mem
    (j := W.outEnd) (apply_outVertex t) (t.toTriangulation.complex.vertex (t.inVertex a))).2
      ⟨{b}, τ₂.toTriangulation.singleton_mem b,
        (image_singleton t.outVertex b).trans (congrArg _ (Fin.val_injective e)) ▸ hp _⟩
  exact W.inCollar_ne_outCollar _ _ (hc.trans hc'.symm)

theorem endComplex_eq : endComplex t = rename Fin.val (insert ∅ (endFaces t)) := by
  simp only [endComplex, numberedFaces, endFaces, rename, augment, Set.image_insert_eq, image_empty,
    Set.image_union, Set.image_image, image_image, Set.insert_union, Set.union_insert,
    Set.insert_idem]
  rfl

/-- A simplex of an end lies in a top simplex of it. -/
theorem exists_top_of_mem_endFaces {s : Finset (Fin t.toTriangulation.numVertices)}
    (hs : s ∈ endFaces t) : ∃ r ∈ endFaces t, r.card = m + 1 ∧ s ⊆ r := by
  obtain ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ := hs
  · obtain ⟨r', hr', hc, h⟩ := τ₁.isOfClass.exists_top_containing hr
    rw [finrank_euclideanSpace_fin] at hc
    exact ⟨_, Or.inl ⟨r', hr', rfl⟩,
      (card_image_of_injective _ t.strictMono_inVertex.injective).trans hc, image_subset_image h⟩
  · obtain ⟨r', hr', hc, h⟩ := τ₂.isOfClass.exists_top_containing hr
    rw [finrank_euclideanSpace_fin] at hc
    exact ⟨_, Or.inr ⟨r', hr', rfl⟩,
      (card_image_of_injective _ t.strictMono_outVertex.injective).trans hc, image_subset_image h⟩

theorem endFaces_subset {s : Finset (Fin t.toTriangulation.numVertices)} (hs : s ∈ endFaces t) :
    s ∈ t.toTriangulation.complex.faces := by
  obtain ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ := hs
  exacts [t.inVertex_mem r hr, t.outVertex_mem r hr]

theorem mem_endFaces_of_subset {s r : Finset (Fin t.toTriangulation.numVertices)}
    (hr : r ∈ endFaces t) (hsr : s ⊆ r) (hs : s.Nonempty) : s ∈ endFaces t := by
  obtain ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ := hr
  all_goals obtain ⟨s, hs', rfl⟩ := subset_image_iff.1 hsr
  · exact Or.inl ⟨s, τ₁.toTriangulation.down_closed r hr s hs' (image_nonempty.1 hs), rfl⟩
  · exact Or.inr ⟨s, τ₂.toTriangulation.down_closed r hr s hs' (image_nonempty.1 hs), rfl⟩

/-- **The signs of a triangulated bordism** orient it relative to its ends. -/
theorem isOrientation_endComplex :
    IsOrientation (m + 1) (endComplex t) (numberedFaces t.toTriangulation Fin.val)
      (orderingSign t.sign Fin.val) := by
  refine isOrientation_orderingSign Fin.val_strictMono t.sign fun r hr => ?_
  refine faceCoefficient_eq_zero t.isFundamentalCycle r (b := stdSimplex.barycenter) ?_
  refine ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun h => hr ?_
  obtain ⟨s, hs, hx⟩ := (mem_boundary_iff t _).1 h
  refine endComplex_eq t ▸ ⟨r.1, Or.inr (mem_endFaces_of_subset t hs (fun v hv => ?_)
    (card_pos.1 (r.2.2.symm ▸ Nat.succ_pos m))), rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k, r.vertex k = v := by
    have := (range_orderEmbOfFin r.1 r.2.2).symm ▸ (mem_coe.2 hv)
    exact this
  by_contra hk
  exact inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    ((r.map_vertex_apply (stdSimplex.barycenter : stdSimplex ℝ (Fin (m + 1))) k).symm.trans
      (hx.2 _ hk))

end Ends

section Signs

variable {d : ℕ} {X Y S S' : BordismB.ClosedOrientedManifold (d + 1)} {W : BordismB X Y}

/-- The signs of a bordism at the orderings of the simplices of an end. -/
theorem finsum_orderingSign_end {T : TriangulationB W.carrier} {ε : T.Simplex (d + 1 + 1) → ℤˣ}
    (τ : OrderedTriangulation S) {j : C(S.carrier, W.carrier)} (hj : Injective j)
    {j' : C(S'.carrier, W.carrier)} (hdisj : ∀ a b, j a ≠ j' b)
    {y : AlgebraicTopology.singularChain S.carrier (d + 1)}
    (hy : Manifold.IsFundamentalCycle S.orientation y)
    {y' : AlgebraicTopology.singularChain S'.carrier (d + 1)} (e : ℤˣ)
    (hbd : AlgebraicTopology.singularChainBoundary W.carrier (d + 1 + 1) (T.signedChain ε) =
      (e : ℤ) • AlgebraicTopology.singularChainPush (d + 1) j y +
        AlgebraicTopology.singularChainPush (d + 1) j' y')
    {ι : Fin τ.toTriangulation.numVertices → Fin T.numVertices} (hι : StrictMono ι)
    (hmem : ∀ s ∈ τ.toTriangulation.faces, s.image ι ∈ T.faces)
    (happly : ∀ (z : τ.toTriangulation.complex.stdRealization) (x : T.complex.stdRealization),
      (∀ v, (x : Fin T.numVertices → ℝ) (ι v) =
        (z : Fin τ.toTriangulation.numVertices → ℝ) v) →
      T.toHomeomorph x = j (τ.toTriangulation.toHomeomorph z))
    {f : Fin (d + 1 + 1) → ℕ} (hf : Injective f)
    (hm : univ.image f ∈ numberedFaces τ.toTriangulation fun v => (ι v : ℕ)) :
    ∑ᶠ x, orderingSign ε Fin.val (Fin.cons x f) =
      ((e * natSign (numberedSign τ.sign fun v => (ι v : ℕ)) (List.ofFn f) : ℤˣ) : ℤ) := by
  have hg : StrictMono fun v => (ι v : ℕ) := Fin.val_strictMono.comp hι
  have hnat : (natSign (numberedSign τ.sign fun v => (ι v : ℕ)) (List.ofFn f) : ℤ) =
    orderingSign τ.sign (fun v => (ι v : ℕ)) f := (if_pos ⟨hf, hm⟩).symm
  rw [Units.val_mul, hnat]
  obtain ⟨r, π, rfl⟩ := exists_eq_vertex_comp hg hf hm
  let t : T.Simplex (d + 1) :=
    ⟨r.1.image ι, hmem _ r.2.1, (card_image_of_injective _ hι.injective).trans r.2.2⟩
  have hv : (t.vertex : Fin (d + 1 + 1) → Fin T.numVertices) = ι ∘ r.vertex :=
    (orderEmbOfFin_unique t.2.2 (fun i => mem_image_of_mem ι (orderEmbOfFin_mem r.1 r.2.2 i))
      (hι.comp r.vertex.strictMono)).symm
  rw [orderingSign_vertex_comp hg]
  refine (finsum_cons_perm orderingSign_comp ((fun v => (ι v : ℕ)) ∘ r.vertex) π).trans ?_
  rw [show (fun v => (ι v : ℕ)) ∘ r.vertex = Fin.val ∘ t.vertex by rw [hv]; rfl,
    finsum_orderingSign Fin.val_strictMono, faceCoefficient_end τ hj hdisj hy e hbd r t,
    mul_left_comm]
  refine fun q => happly _ _ fun v => ?_
  show stdSimplex.map t.vertex q (ι v) = stdSimplex.map r.vertex q v
  rw [hv, ← stdSimplex.map_comp_apply, map_apply_injective hι.injective]

end Signs

/-- **A triangulated bordism of curves is a filling of its ends.** -/
theorem isFilling_endComplex {X Y : BordismB.ClosedOrientedManifold 1} {W : BordismB X Y}
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
    (t : BordismTriangulation W τ₁ τ₂) :
    IsFilling 2 (endComplex t) (numberedFaces t.toTriangulation Fin.val) := by
  have hW : TopManifold.IsTopologicalManifold 2 W.carrier :=
    TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩
  have e : insert ∅ (endFaces t) =
      {s | s = ∅ ∨ ∃ r ∈ {r | r ∈ endFaces t ∧ r.card = 2}, s ⊆ r} := by
    ext s
    refine ⟨fun hs => hs.imp_right fun hs => ?_, ?_⟩
    · obtain ⟨r, hr, hc, h⟩ := exists_top_of_mem_endFaces t hs
      exact ⟨r, ⟨hr, hc⟩, h⟩
    · rintro (rfl | ⟨r, hr, h⟩)
      exacts [Or.inl rfl, s.eq_empty_or_nonempty.imp_right (mem_endFaces_of_subset t hr.1 h)]
  rw [endComplex_eq, e]
  refine isFilling_of_surface (hW.of_homeomorph t.toTriangulation.toHomeomorph.symm)
    Fin.val_injective (fun s hs => ⟨endFaces_subset t hs.1, hs.2⟩) (Set.ext fun x => ?_)
  rw [← TopManifold.mem_boundary_iff_of_isOpenEmbedding
    t.toTriangulation.toHomeomorph.isOpenEmbedding, TopManifold.boundary_eq_modelBoundary]
  refine Iff.trans ⟨?_, ?_⟩ (mem_boundary_iff t x).symm
  · rintro ⟨s, hs, hx⟩
    exact ⟨s, hs.1, hx⟩
  · rintro ⟨s, hs, hx⟩
    obtain ⟨r, hr, hc, h⟩ := exists_top_of_mem_endFaces t hs
    exact ⟨r, ⟨hr, hc⟩, hx.1, fun v hv => hx.2 v fun hvs => hv (h hvs)⟩

end FurtherTheory.SurfaceDual
