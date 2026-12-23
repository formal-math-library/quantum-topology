/-
CW complexes whose cells are simplices, in the proofs and in the library.
-/
import Canon.Lemmas.Links2.SimplicialCW.OfDelta
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SimplicialCells
import Canon.Published2.SimplicialCW.Basic

/-!
# CW complexes whose cells are simplices

The proofs describe a CW complex whose cells are simplices by coordinates:
`Canon.IsSimplicialCells h face` asks that `h` embeds the space in the weights on a finite set and
takes each open cell `a` onto the open simplex of the set `face a`. The library describes it by a
simplicial complex with the same space, `Published2.SimplicialCW.Triangulates K`. Each notion
determines the other:

* given `h` and `face` satisfy the condition of the proofs exactly when they are the barycentric
  coordinates and the vertex sets of a simplicial complex that triangulates the space;
* a given complex with finitely many vertices triangulates the space exactly when its barycentric
  coordinates satisfy the condition of the proofs.

The notion of the library also admits infinitely many vertices. Then there are no coordinates in the
sense of the proofs; the discrete space of the natural numbers is an example.

## Main results

* `Published2.Links.SimplicialCW.exists_isSimplicialCells_iff`: the two notions agree.  It says when
  given `h` and `face` satisfy the condition of the proofs, in terms of the notion of the library.
* `Published2.Links.SimplicialCW.triangulates_iff`: when a given complex triangulates the space, in
  terms of the notion of the proofs.
* `Published2.Links.SimplicialCW.exists_coordinates_iff`: some coordinates exist exactly when some
  complex with finitely many vertices triangulates the space.
* `Published2.Links.SimplicialCW.exists_triangulates_not_isSimplicialCells`: a triangulated space
  with infinitely many vertices.
* `Published2.Links.SimplicialCW.singularSimplex_triangulates`: the singular simplex of a cell.
* `Published2.Links.SimplicialCW.closedCellHomeomorph_eq`: the coordinates of a closed cell.
-/

noncomputable section

open Set Topology RelCWComplex
open Published2.SimplicialCW

namespace Published2.Links.SimplicialCW

section Map

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ι → κ}

/-- The image of a point of a simplex under an injective map of the vertices has the same
coordinates. -/
theorem map_apply_apply (hf : Function.Injective f) (t : stdSimplex ℝ ι) (i : ι) :
    stdSimplex.map f t (f i) = t i := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    show Finset.univ.filter (fun j => f j = f i) = {i} by ext; simp [hf.eq_iff],
    Finset.sum_singleton]

/-- Its other coordinates are zero. -/
theorem map_apply_of_notMem (t : stdSimplex ℝ ι) {k : κ} (hk : k ∉ range f) :
    stdSimplex.map f t k = 0 := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun i hi => absurd ⟨i, (Finset.mem_filter.1 hi).2⟩ hk

/-- An injective map of the vertices gives an injective map of the simplices. -/
theorem map_injective (hf : Function.Injective f) :
    Function.Injective (stdSimplex.map (S := ℝ) f) := fun s t h =>
  stdSimplex.ext (funext fun i => by rw [← map_apply_apply hf s, h, map_apply_apply hf])

/-- The open simplex goes onto the open simplex of the image of the vertices. -/
theorem image_map [DecidableEq κ] (hf : Function.Injective f) :
    (fun t => (stdSimplex.map f t : κ → ℝ)) '' {t | ∀ i, 0 < t i} =
      Canon.openSimplex (Finset.univ.image f) := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨(stdSimplex.map f t).2, fun k hk => map_apply_of_notMem t (by simpa using hk)⟩,
      fun k hk => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
    exact (ht i).trans_eq (map_apply_apply hf t i).symm
  · rintro ⟨⟨hy, h0⟩, hpos⟩
    have hpos' : ∀ i, 0 < y (f i) := fun i => hpos _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
    refine ⟨⟨fun i => y (f i), fun i => (hpos' i).le, ?_⟩, hpos', funext fun k => ?_⟩
    · rw [← hy.2, ← Finset.sum_image (f := y) hf.injOn]
      exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk => h0 k hk
    · by_cases hk : k ∈ range f
      · obtain ⟨i, rfl⟩ := hk
        exact map_apply_apply hf _ i
      · rw [h0 k (by simpa using hk)]
        exact map_apply_of_notMem _ hk

/-- The image of a point of a simplex is the sum of the images of the vertices, weighted with its
coordinates. -/
theorem coe_map_eq_sum [DecidableEq κ] (t : stdSimplex ℝ ι) :
    (stdSimplex.map f t : κ → ℝ) = ∑ i, t i • Pi.single (f i) 1 := by
  classical
  ext k
  simp [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Pi.single_apply, eq_comm]

end Map

variable {V X : Type} [Fintype V] [TopologicalSpace X]

section Coordinates

variable [LinearOrder V] [CWSpace X] {h : X → V → ℝ} {face : ∀ n, Canon.Cell X n → Finset V}
  (hs : Canon.IsSimplicialCells h face) {n : ℕ}

/-- The interior of the simplex of a cell is the cell. -/
theorem image_simplexOf (a : Canon.Cell X n) :
    hs.simplexOf a '' {t | ∀ i, 0 < t i} = openCell n a := by
  refine hs.injective.image_injective ?_
  rw [hs.image_openCell, image_image]
  simp only [hs.simplexOf_apply]
  rw [image_map (Finset.orderEmbOfFin _ _).injective, Finset.image_orderEmbOfFin_univ]

/-- The simplex of a cell covers the closed cell. -/
theorem range_simplexOf (a : Canon.Cell X n) : range (hs.simplexOf a) = closedCell n a := by
  rw [← closure_openCell_eq_closedCell, ← image_simplexOf hs, closure_image]

/-- The simplicial complex that coordinates give: its simplices are the cells, with the vertices in
increasing order. -/
def deltaComplexStructure : DeltaComplexStructure X where
  simplex := Canon.Cell X
  charMap _ a := hs.simplexOf a
  injOn_charMap n a := fun s _ t _ hst => map_injective (Finset.orderEmbOfFin _ _).injective
    (stdSimplex.ext (by rw [← hs.simplexOf_apply a, hst, hs.simplexOf_apply a]))
  existsUnique_mem x := by
    simp only [image_simplexOf hs]
    obtain ⟨m, b, hb⟩ : ∃ (m : ℕ) (b : Canon.Cell X m), x ∈ openCell m b := by
      simpa using (CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X))).ge (mem_univ x)
    exact ⟨⟨m, b⟩, hb, fun q hq => eq_of_not_disjoint_openCell (C := (univ : Set X)) fun hd =>
      hd.le_bot ⟨hq, hb⟩⟩
  face_eq n a i := (hs.exists_facet a i).imp fun b hb t => DFunLike.congr_fun hb.2 t
  isOpen_iff A := by
    refine ⟨fun hA n a => hA.preimage (hs.simplexOf a).continuous, fun hA => ?_⟩
    rw [← isClosed_compl_iff, CWComplex.closed (univ : Set X) _ (subset_univ _)]
    intro n a
    rw [← range_simplexOf hs, inter_comm, ← image_preimage_eq_range_inter]
    exact ((hA n a).isClosed_compl.isCompact.image (hs.simplexOf a).continuous).isClosed

/-- The vertices of the simplex of a cell have the coordinates of the vertices of the cell. -/
theorem simplexOf_vertex (a : Canon.Cell X n) (k : Fin (n + 1)) :
    h (hs.simplexOf a (stdSimplex.vertex k)) =
      (stdSimplex.vertex ((face n a).orderEmbOfFin (hs.card_face n a) k) : stdSimplex ℝ V) := by
  rw [hs.simplexOf_apply, stdSimplex.map_vertex]

/-- A CW complex with coordinates is triangulated by its cells. -/
theorem triangulates : Triangulates (deltaComplexStructure hs) where
  isSimplicial := by
    refine ⟨fun n (a : Canon.Cell X n) k l hkl => ?_, fun n (a b : Canon.Cell X n) hab => ?_⟩
    · have := congrArg h (show hs.simplexOf a _ = hs.simplexOf a _ from hkl)
      rw [simplexOf_vertex hs, simplexOf_vertex hs] at this
      exact (Finset.orderEmbOfFin _ _).injective (stdSimplex.vertex_injective (stdSimplex.ext this))
    · have key : ∀ a b : Canon.Cell X n, (range fun k => hs.simplexOf a (stdSimplex.vertex k)) ⊆
          (range fun k => hs.simplexOf b (stdSimplex.vertex k)) → face n a ⊆ face n b := by
        intro a b hab v hv
        obtain ⟨k, rfl⟩ := (Finset.range_orderEmbOfFin _ (hs.card_face n a)).ge hv
        obtain ⟨l, hl⟩ := hab ⟨k, rfl⟩
        have := congrArg h (show hs.simplexOf b _ = hs.simplexOf a _ from hl)
        rw [simplexOf_vertex hs, simplexOf_vertex hs] at this
        rw [← stdSimplex.vertex_injective (stdSimplex.ext this)]
        exact Finset.orderEmbOfFin_mem _ _ l
      have := hs.face_injective (a₁ := ⟨n, a⟩) (a₂ := ⟨n, b⟩)
        (subset_antisymm (key a b hab.le) (key b a hab.ge))
      exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
  exists_simplex n e := ⟨e, image_simplexOf hs e⟩

/-- **Singular simplices of cells.**  In a CW complex with coordinates the affine singular simplex
of a cell in the proofs is the singular simplex of the cell in the triangulation by the cells. -/
theorem singularSimplex_triangulates (a : Canon.Cell X n) :
    (triangulates hs).singularSimplex a = hs.simplexOf a := by
  have key (b : Canon.Cell X n) (hb : hs.simplexOf b '' {t | ∀ i, 0 < t i} = openCell n a) :
      hs.simplexOf b = hs.simplexOf a := by
    rw [image_simplexOf] at hb
    have := eq_of_not_disjoint_openCell (C := (univ : Set X)) (j := b) (i := a)
      (by rw [hb, disjoint_self]; exact (openCell_nonempty (C := (univ : Set X)) n a).ne_empty)
    rw [eq_of_heq (Sigma.mk.inj_iff.1 this).2]
  exact key _ ((triangulates hs).exists_simplex n a).choose_spec

/-- **Coordinates of closed cells.**  In a CW complex with coordinates the homeomorphism of a closed
cell onto the simplex of its vertices in the proofs is the homeomorphism onto the standard simplex
in the triangulation by the cells, with the vertices in increasing order. -/
theorem closedCellHomeomorph_eq (a : Canon.Cell X n) (x : (closedCell n a : Set X)) :
    (hs.closedCellHomeomorph a x : V → ℝ) =
      stdSimplex.map ((face n a).orderEmbOfFin (hs.card_face n a))
        ((triangulates hs).closedCellHomeomorph a x) := by
  obtain ⟨t, rfl⟩ := ((triangulates hs).closedCellHomeomorph a).symm.surjective x
  rw [Homeomorph.apply_symm_apply, ← hs.simplexOf_apply, ← singularSimplex_triangulates hs]
  rfl

end Coordinates

section Converse

variable {K : DeltaComplexStructure X}

/-- The only point of the simplex with one vertex is an inner point. -/
theorem vertex_zero_pos (i : Fin 1) : 0 < (stdSimplex.vertex 0 : stdSimplex ℝ (Fin 1)) i := by
  simp [Subsingleton.elim i 0]

/-- The only simplex that has a vertex of the complex as an inner point is this vertex. -/
theorem eq_of_vertex_mem {p : K.simplex 0} {n : ℕ} {α : K.simplex n}
    (h : K.charMap 0 p (stdSimplex.vertex 0) ∈ K.charMap n α '' {t | ∀ i, 0 < t i}) :
    (⟨0, p⟩ : Σ n, K.simplex n) = ⟨n, α⟩ :=
  (K.existsUnique_mem _).unique (y₁ := ⟨0, p⟩) (y₂ := ⟨n, α⟩)
    ⟨_, vertex_zero_pos, rfl⟩ h

/-- The vertices of the complex are different points. -/
theorem point_injective :
    Function.Injective fun p : K.simplex 0 => K.charMap 0 p (stdSimplex.vertex 0) := fun _ _ h =>
  eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_vertex_mem ⟨_, vertex_zero_pos, h.symm⟩)).2

/-- Every corner of a simplex is a vertex of the complex. -/
theorem exists_vertex {n : ℕ} (α : K.simplex n) (k : Fin (n + 1)) :
    ∃ p : K.simplex 0,
      K.charMap 0 p (stdSimplex.vertex 0) = K.charMap n α (stdSimplex.vertex k) := by
  obtain ⟨p, hp⟩ := exists_charMap_face K α (fun _ : Fin 1 => k)
    fun i j h => absurd h (by omega)
  exact ⟨p, by rw [← hp, stdSimplex.map_vertex]⟩

/-- The vertex of the complex at a corner of a simplex. -/
def vertexOf {n : ℕ} (α : K.simplex n) (k : Fin (n + 1)) : K.simplex 0 :=
  (exists_vertex α k).choose

/-- The vertex at a corner is the corner. -/
theorem charMap_vertexOf {n : ℕ} (α : K.simplex n) (k : Fin (n + 1)) :
    K.charMap 0 (vertexOf α k) (stdSimplex.vertex 0) = K.charMap n α (stdSimplex.vertex k) :=
  (exists_vertex α k).choose_spec

/-- Two corners are the same vertex when they are the same point. -/
theorem vertexOf_eq_iff {n m : ℕ} {α : K.simplex n} {β : K.simplex m} {k l} :
    vertexOf α k = vertexOf β l ↔
      K.charMap n α (stdSimplex.vertex k) = K.charMap m β (stdSimplex.vertex l) := by
  rw [← charMap_vertexOf α, ← charMap_vertexOf β]
  exact (point_injective (K := K)).eq_iff.symm

/-- The vertices that lie in a simplex are its corners. -/
theorem range_vertexOf {n : ℕ} (α : K.simplex n) :
    range (vertexOf α) = {p | K.charMap 0 p (stdSimplex.vertex 0) ∈ range (K.charMap n α)} := by
  ext p
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, (charMap_vertexOf α k).symm⟩
  · rintro ⟨s, hs⟩
    obtain ⟨k, g, t, hg, ht, rfl⟩ := exists_face s
    obtain ⟨β, hβ⟩ := exists_charMap_face K α g hg
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (eq_of_vertex_mem ⟨t, ht, (hβ t).symm.trans hs⟩)
    refine ⟨g 0, point_injective ?_⟩
    dsimp only
    rw [charMap_vertexOf, ← stdSimplex.map_vertex, ← hs, Subsingleton.elim t (stdSimplex.vertex 0)]

variable {h : X → V → ℝ} {v : K.simplex 0 → V}

/-- Coordinates that send the vertices of a complex to unit vectors and are affine on its simplices
are given on a simplex by the names of its corners. -/
theorem apply_charMap [DecidableEq V]
    (hv : ∀ p, h (K.charMap 0 p (stdSimplex.vertex 0)) = Pi.single (v p) 1)
    (ha : ∀ n (α : K.simplex n) (t : stdSimplex ℝ (Fin (n + 1))),
      h (K.charMap n α t) = ∑ i, t i • h (K.charMap n α (stdSimplex.vertex i)))
    {n : ℕ} (α : K.simplex n) (t : stdSimplex ℝ (Fin (n + 1))) :
    h (K.charMap n α t) = stdSimplex.map (v ∘ vertexOf α) t := by
  rw [ha, coe_map_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← charMap_vertexOf, hv]; rfl

omit [Fintype V] in
/-- The names of the corners of a simplex. -/
theorem coe_image_vertexOf [DecidableEq V] {n : ℕ} (α : K.simplex n) :
    (Finset.univ.image (v ∘ vertexOf α) : Set V) = v '' range (vertexOf α) := by
  rw [Finset.coe_image, Finset.coe_univ, image_univ, range_comp]

section

variable (hh : ∀ {n : ℕ} (α : K.simplex n) t,
  h (K.charMap n α t) = stdSimplex.map (v ∘ vertexOf α) t)
include hh

/-- The coordinates take an open simplex onto the open simplex of the names of its corners. -/
theorem image_image_charMap [DecidableEq V] {n : ℕ} {α : K.simplex n}
    (hα : Function.Injective (v ∘ vertexOf α)) :
    h '' (K.charMap n α '' {t | ∀ i, 0 < t i}) =
      Canon.openSimplex (Finset.univ.image (v ∘ vertexOf α)) := by
  simp only [← image_map hα, image_image, hh]

variable [CWSpace X] {face : ∀ n, Canon.Cell X n → Finset V}

/-- The barycentric coordinates of a simplicial complex that triangulates a CW complex, with
different names for the vertices, are coordinates of its cells. -/
theorem isSimplicialCells_of_triangulates (hK : Triangulates K) (hv : Function.Injective v)
    (hf : ∀ n a, (face n a : Set V) =
      v '' {p | K.charMap 0 p (stdSimplex.vertex 0) ∈ closedCell n a}) :
    Canon.IsSimplicialCells h face := by
  classical
  have hinj {n : ℕ} (α : K.simplex n) : Function.Injective (v ∘ vertexOf α) :=
    hv.comp fun k l hkl => hK.isSimplicial.1 n α (vertexOf_eq_iff.1 hkl)
  have hface {n : ℕ} {a : Canon.Cell X n} {α : K.simplex n}
      (hα : K.charMap n α '' {t | ∀ i, 0 < t i} = openCell n a) :
      face n a = Finset.univ.image (v ∘ vertexOf α) := by
    rw [← Finset.coe_inj, hf, ← closure_openCell_eq_closedCell, ← hα, closure_image,
      ← range_vertexOf, coe_image_vertexOf]
  refine ⟨⟨fun U hU => (K.isOpen_iff _).2 fun n α => ?_⟩, fun x y hxy => ?_, fun n a => ?_,
    fun n a => ?_⟩
  · rw [← preimage_comp, show h ∘ K.charMap n α = _ from funext (hh α)]
    exact hU.preimage (continuous_subtype_val.comp (stdSimplex.continuous_map _))
  · obtain ⟨⟨n, α⟩, hx, -⟩ := K.existsUnique_mem x
    obtain ⟨⟨m, β⟩, hy, -⟩ := K.existsUnique_mem y
    have hαβ : Finset.univ.image (v ∘ vertexOf α) = Finset.univ.image (v ∘ vertexOf β) :=
      Canon.eq_of_mem_openSimplex (image_image_charMap hh (hinj α) ▸ mem_image_of_mem h hx)
        (hxy ▸ image_image_charMap hh (hinj β) ▸ mem_image_of_mem h hy)
    obtain rfl : n = m := by
      simpa [Finset.card_image_of_injective, hinj] using congrArg Finset.card hαβ
    obtain rfl : α = β := by
      refine hK.isSimplicial.2 n α β ?_
      have : range (vertexOf α) = range (vertexOf β) := hv.image_injective (by
        rw [← coe_image_vertexOf, ← coe_image_vertexOf, hαβ])
      simpa only [← range_comp, Function.comp_def, charMap_vertexOf] using
        congrArg (image fun p => K.charMap 0 p (stdSimplex.vertex 0)) this
    obtain ⟨s, -, rfl⟩ := hx
    obtain ⟨t, -, rfl⟩ := hy
    dsimp only at hxy ⊢
    rw [hh, hh] at hxy
    rw [map_injective (hinj α) (stdSimplex.ext hxy)]
  · obtain ⟨α, hα⟩ := hK.exists_simplex n a
    rw [hface hα, Finset.card_image_of_injective _ (hinj α), Finset.card_univ, Fintype.card_fin]
  · obtain ⟨α, hα⟩ := hK.exists_simplex n a
    rw [hface hα, ← hα, image_image_charMap hh (hinj α)]

/-- A Δ-complex whose barycentric coordinates are coordinates of the cells of a CW complex is a
simplicial complex that triangulates it. -/
theorem triangulates_of_isSimplicialCells (hs : Canon.IsSimplicialCells h face) :
    Triangulates K := by
  classical
  have hv : Function.Injective v := fun p q hpq => point_injective (hs.injective (by
    have hp (p : K.simplex 0) : vertexOf p 0 = p := point_injective (charMap_vertexOf p 0)
    simp only [hh, stdSimplex.map_vertex, Function.comp_apply, hp, hpq]))
  have hvertex {n : ℕ} (α : K.simplex n) : Function.Injective (vertexOf α) := fun k l hkl => by
    have hcont (i : Fin (n + 1)) : Continuous fun t : stdSimplex ℝ (Fin (n + 1)) => t i :=
      (continuous_apply i).comp continuous_subtype_val
    have hcomp : vertexOf α ∘ Equiv.swap k l = vertexOf α := funext fun i => by
      rw [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    have := (hcont k).ext_on (dense_openSimplex n) (hcont l) fun t ht => by
      have hswap (i) := map_apply_apply (Equiv.swap k l).injective t i
      have : stdSimplex.map (Equiv.swap k l) t = t := K.injOn_charMap n α
        (fun i => by simpa using (ht _).trans_eq (hswap (Equiv.swap k l i)).symm) ht
        (hs.injective (by rw [hh, hh, stdSimplex.map_comp_apply, Function.comp_assoc, hcomp]))
      simpa [this] using (hswap k).symm
    by_contra hne
    simpa [Pi.single_apply, hne] using congrFun this (stdSimplex.vertex k)
  have hinj {n : ℕ} (α : K.simplex n) : Function.Injective (v ∘ vertexOf α) := hv.comp (hvertex α)
  refine ⟨⟨fun n α k l hkl => hvertex α (vertexOf_eq_iff.2 hkl), fun n α β hαβ => ?_⟩,
    fun n a => ?_⟩
  · have hr : range (vertexOf α) = range (vertexOf β) := point_injective.image_injective (by
      simpa only [← range_comp, Function.comp_def, charMap_vertexOf] using hαβ)
    have himage : K.charMap n α '' {t | ∀ i, 0 < t i} = K.charMap n β '' {t | ∀ i, 0 < t i} :=
      hs.injective.image_injective (by
        rw [image_image_charMap hh (hinj α), image_image_charMap hh (hinj β)]
        exact congrArg _ (Finset.coe_injective (by simp only [coe_image_vertexOf, hr])))
    obtain ⟨t, ht⟩ := (dense_openSimplex n).nonempty
    exact eq_of_heq (Sigma.mk.inj_iff.1 ((K.existsUnique_mem _).unique (y₁ := ⟨n, α⟩)
      (y₂ := ⟨n, β⟩) ⟨t, ht, rfl⟩ (himage ▸ ⟨t, ht, rfl⟩))).2
  · obtain ⟨x, hx⟩ := openCell_nonempty (C := (univ : Set X)) n a
    obtain ⟨⟨m, β⟩, hxβ, -⟩ := K.existsUnique_mem x
    have hface : face n a = Finset.univ.image (v ∘ vertexOf β) :=
      Canon.eq_of_mem_openSimplex (hs.image_openCell n a ▸ mem_image_of_mem h hx)
        (image_image_charMap hh (hinj β) ▸ mem_image_of_mem h hxβ)
    obtain rfl : n = m := by
      simpa [hs.card_face, Finset.card_image_of_injective, hinj] using congrArg Finset.card hface
    exact ⟨β, hs.injective.image_injective (by
      rw [image_image_charMap hh (hinj β), hs.image_openCell, hface])⟩

end

variable [Fintype (K.simplex 0)]

/-- The barycentric coordinates of a point at all vertices of the complex. -/
def coordinates (K : DeltaComplexStructure X) [Fintype (K.simplex 0)] (x : X) : K.simplex 0 → ℝ :=
  stdSimplex.map (vertexOf (K.existsUnique_mem x).choose.2)
    (K.existsUnique_mem x).choose_spec.1.choose

/-- The coordinates of an inner point of a simplex. -/
theorem coordinates_charMap_of_pos {n : ℕ} (α : K.simplex n) {t : stdSimplex ℝ (Fin (n + 1))}
    (ht : ∀ i, 0 < t i) : coordinates K (K.charMap n α t) = stdSimplex.map (vertexOf α) t := by
  have key (p : Σ n, K.simplex n) (s : stdSimplex ℝ (Fin (p.1 + 1))) (hs : ∀ i, 0 < s i)
      (hst : K.charMap p.1 p.2 s = K.charMap n α t) :
      stdSimplex.map (vertexOf p.2) s = stdSimplex.map (vertexOf α) t := by
    obtain rfl : p = ⟨n, α⟩ := (K.existsUnique_mem (K.charMap n α t)).unique (y₁ := p)
      (y₂ := ⟨n, α⟩) ⟨s, hs, hst⟩ ⟨t, ht, rfl⟩
    rw [K.injOn_charMap n α hs ht hst]
  have hc := (K.existsUnique_mem (K.charMap n α t)).choose_spec.1.choose_spec
  exact congrArg (fun u : stdSimplex ℝ (K.simplex 0) => (u : K.simplex 0 → ℝ)) (key _ _ hc.1 hc.2)

/-- The coordinates of a point of a simplex. -/
theorem coordinates_charMap {n : ℕ} (α : K.simplex n) (t : stdSimplex ℝ (Fin (n + 1))) :
    coordinates K (K.charMap n α t) = stdSimplex.map (vertexOf α) t := by
  obtain ⟨k, g, t, hg, ht, rfl⟩ := exists_face t
  obtain ⟨β, hβ⟩ := exists_charMap_face K α g hg
  rw [hβ, coordinates_charMap_of_pos β ht, stdSimplex.map_comp_apply]
  congr 2
  refine funext fun j => vertexOf_eq_iff.2 ?_
  rw [← hβ, stdSimplex.map_vertex]

end Converse

variable [CWSpace X]

/-- **CW complexes whose cells are simplices.**  Let `h` send the points of a CW complex to
functions on a finite set `V`, and let `face` send its cells to parts of `V`.  The cells are
simplices by means of `h` and `face`, in the sense of the proofs, exactly when a simplicial complex
triangulates the CW complex and its vertices have different names in `V` such that

* `h` sends each vertex to the unit vector of its name and is affine on each simplex;
* `face` sends each cell to the names of the vertices in the closed cell.

So `h` and `face` are the barycentric coordinates and the vertex sets of the complex.  The theorem
`triangulates_iff` says which complexes occur: those with finitely many vertices. -/
theorem exists_isSimplicialCells_iff [DecidableEq V] {h : X → V → ℝ}
    {face : ∀ n, Canon.Cell X n → Finset V} :
    Canon.IsSimplicialCells h face ↔
      ∃ (K : DeltaComplexStructure X) (v : K.simplex 0 → V),
        Triangulates K ∧ Function.Injective v ∧
        (∀ p, h (K.charMap 0 p (stdSimplex.vertex 0)) = Pi.single (v p) 1) ∧
        (∀ n (α : K.simplex n) (t : stdSimplex ℝ (Fin (n + 1))),
          h (K.charMap n α t) = ∑ i, t i • h (K.charMap n α (stdSimplex.vertex i))) ∧
        ∀ n a, (face n a : Set V) =
          v '' {p | K.charMap 0 p (stdSimplex.vertex 0) ∈ closedCell n a} := by
  constructor
  · intro hs
    let _ : LinearOrder V := LinearOrder.lift' _ (Fintype.equivFin V).injective
    obtain rfl : ‹DecidableEq V› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
    choose v hv using fun p => Finset.card_eq_one.1 (hs.card_face 0 p)
    have hp (p : Canon.Cell X 0) :
        h (hs.simplexOf p (stdSimplex.vertex 0)) = Pi.single (v p) 1 := by
      have : (face 0 p).orderEmbOfFin (hs.card_face 0 p) 0 = v p := Finset.mem_singleton.1
        (hv p ▸ Finset.orderEmbOfFin_mem _ _ 0)
      rw [simplexOf_vertex hs, this, stdSimplex.vertex_coe]
    have hmem {n : ℕ} (a : Canon.Cell X n) (p : Canon.Cell X 0) :
        hs.simplexOf p (stdSimplex.vertex 0) ∈ closedCell n a ↔ v p ∈ face n a := by
      rw [← hs.injective.mem_set_image, hs.image_closedCell, hp]
      refine ⟨fun ⟨_, h0⟩ => by_contra fun hn => by simpa using h0 _ hn, fun hn =>
        ⟨(stdSimplex.vertex (v p) : stdSimplex ℝ V).2, fun w hw => Pi.single_eq_of_ne ?_ _⟩⟩
      rintro rfl
      exact hw hn
    refine ⟨deltaComplexStructure hs, v, triangulates hs, fun p q hpq => ?_, hp, fun n a t => ?_,
      fun n a => ?_⟩
    · exact eq_of_heq (Sigma.mk.inj_iff.1 (hs.face_injective (a₁ := ⟨0, p⟩) (a₂ := ⟨0, q⟩)
        ((hv p).trans ((congrArg _ hpq).trans (hv q).symm)))).2
    · refine (hs.simplexOf_apply a t).trans ((coe_map_eq_sum t).trans ?_)
      exact Finset.sum_congr rfl fun i _ => congrArg _ (simplexOf_vertex hs a i).symm
    · ext w
      refine ⟨fun hw => ?_, fun ⟨p, hp, hpw⟩ => hpw ▸ (hmem a p).1 hp⟩
      obtain ⟨⟨m, p⟩, hpw⟩ := hs.exists_face_eq a (Finset.singleton_subset_iff.2 hw)
        (Finset.singleton_nonempty w)
      obtain rfl : m = 0 := by
        simpa [hs.card_face] using congrArg Finset.card hpw
      obtain rfl : v p = w := by simpa [hv] using hpw
      exact ⟨p, (hmem a p).2 hw, rfl⟩
  · rintro ⟨K, v, hK, hv, hp, ha, hf⟩
    exact isSimplicialCells_of_triangulates (apply_charMap hp ha) hK hv hf

/-- **Triangulated CW complexes.**  A Δ-complex with finitely many vertices is a simplicial complex
that triangulates a CW complex exactly when the cells are simplices in the sense of the proofs by
means of its barycentric coordinates. -/
theorem triangulates_iff {K : DeltaComplexStructure X} [Fintype (K.simplex 0)] :
    Triangulates K ↔ ∃ face, Canon.IsSimplicialCells (coordinates K) face := by
  classical
  exact ⟨fun hK => ⟨fun n a => {p | K.charMap 0 p (stdSimplex.vertex 0) ∈ closedCell n a},
    isSimplicialCells_of_triangulates (v := id) coordinates_charMap hK Function.injective_id
      (by simp)⟩,
    fun ⟨_, hs⟩ => triangulates_of_isSimplicialCells (v := id) coordinates_charMap hs⟩

/-- The cells of a CW complex are simplices in the sense of the proofs by means of some coordinates
exactly when a simplicial complex with finitely many vertices triangulates it. -/
theorem exists_coordinates_iff :
    (∃ (V : Type) (_ : Fintype V) (h : X → V → ℝ) (face : ∀ n, Canon.Cell X n → Finset V),
      Canon.IsSimplicialCells h face) ↔
    ∃ K : DeltaComplexStructure X, Finite (K.simplex 0) ∧ Triangulates K := by
  classical
  constructor
  · rintro ⟨V, _, h, face, hs⟩
    obtain ⟨K, v, hK, hv, -⟩ := exists_isSimplicialCells_iff.1 hs
    exact ⟨K, Finite.of_injective v hv, hK⟩
  · rintro ⟨K, hfin, hK⟩
    have := Fintype.ofFinite (K.simplex 0)
    exact ⟨_, _, _, triangulates_iff.1 hK⟩

omit [CWSpace X] in
/-- A CW complex is a Hausdorff space when its cells are simplices in the sense of the proofs.  So
nothing is lost when the library considers Hausdorff spaces only. -/
theorem t2Space_of_isSimplicialCells [CWComplex (univ : Set X)] {h : X → V → ℝ}
    {face : ∀ n, Canon.Cell X n → Finset V} (hs : Canon.IsSimplicialCells h face) : T2Space X :=
  .of_injective_continuous hs.injective hs.continuous

/-- The simplices of the discrete space of the natural numbers. -/
def natSimplex : ℕ → Type
  | 0 => ℕ
  | _ + 1 => Empty

/-- The discrete space of the natural numbers as a complex of points. -/
def natComplex : DeltaComplexStructure ℕ where
  simplex := natSimplex
  charMap
    | 0, (m : ℕ) => .const _ m
    | _ + 1, e => e.elim
  injOn_charMap
    | 0, _ => fun s _ t _ _ => Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) s t
    | _ + 1, e => e.elim
  existsUnique_mem x := by
    refine ⟨⟨0, x⟩, (dense_openSimplex 0).nonempty.imp fun t ht => ⟨ht, rfl⟩, ?_⟩
    rintro ⟨_ | n, y⟩ ⟨t, -, h⟩
    · obtain rfl : y = x := h
      rfl
    · exact y.elim
  face_eq _ e := e.elim
  isOpen_iff A := iff_of_true (isOpen_discrete A) fun n α =>
    (isOpen_discrete A).preimage (ContinuousMap.continuous _)

/-- The discrete space of the natural numbers is a CW complex triangulated by a simplicial complex.
There are infinitely many vertices, and so no coordinates in the sense of the proofs. -/
theorem exists_triangulates_not_isSimplicialCells :
    ∃ _ : CWSpace ℕ, Triangulates natComplex ∧
      ∀ (V : Type) [Fintype V] (h : ℕ → V → ℝ) (face : ∀ n, Canon.Cell ℕ n → Finset V),
        ¬ Canon.IsSimplicialCells h face := by
  obtain ⟨c, σ, hσ⟩ := exists_cwSpace natComplex
  refine ⟨c, ⟨⟨?_, ?_⟩, fun n e => ⟨(σ n).symm e, by rw [← hσ, Equiv.apply_symm_apply]⟩⟩,
    fun V _ h face hs => ?_⟩
  · rintro (_ | n) α k l -
    · exact Subsingleton.elim (α := Fin 1) k l
    · exact α.elim
  · rintro (_ | n) α β h
    · obtain ⟨_, h⟩ := h.ge ⟨0, rfl⟩
      exact h
    · exact α.elim
  · have := Finite.of_injective _ hs.face_injective
    exact not_injective_infinite_finite (fun m : ℕ => (⟨0, σ 0 m⟩ : Σ n, Canon.Cell ℕ n))
      fun a b hab => (σ 0).injective (eq_of_heq (Sigma.mk.inj_iff.1 hab).2)

end Published2.Links.SimplicialCW
