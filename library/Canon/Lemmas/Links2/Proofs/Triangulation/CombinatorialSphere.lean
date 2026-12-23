/-
Combinatorial spheres and manifolds: the notions of the proofs and the official ones.
-/
import Canon.Bridge.Proofs.Pachner.PLEquiv
import Canon.Bridge.Proofs.Triangulation.PLEquiv
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryManifold
import Canon.Lemmas.SimplicialComplex.SquareCircle
import Canon.Other.Proofs.Lemmas.Manifold.RelabelledComplex
import Canon.Other.Proofs.Manifold.Triangulation.CombinatorialManifold

/-!
# Combinatorial spheres and combinatorial manifolds

The proofs realise a finite complex on `V` in the functions on `V`, and the official notions in the
finitely supported ones, on the basis vectors.  Two complexes are piecewise linearly homeomorphic in
one sense exactly when they are in the other; so the combinatorial spheres are the same, and so are
the combinatorial manifolds of dimension three and four.

## Main results

* `Published2.Links.Triangulation.nonempty_plHomeomorph_iff`: piecewise linear homeomorphisms.
* `Published2.Links.Triangulation.onFinsupp_simplexBoundary`: the boundary of the simplex.
* `Published2.Links.Triangulation.isCombinatorialSphere_iff`: combinatorial spheres.
* `Published2.Links.Triangulation.isCombinatorialThreeManifold_iff`,
  `Published2.Links.Triangulation.isCombinatorialFourManifold_iff`: combinatorial manifolds.
-/

open Geometry SimplicialComplex

noncomputable section

namespace Published2.Links.Triangulation

universe u u' u''

section PiecewiseLinear

variable {V : Type u} {W : Type u'} {Z : Type u''} [Fintype V] [Fintype W] [Fintype Z]
  {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
  {M : AbstractSimplicialComplex Z}

/-- Piecewise linear homeomorphisms in coordinates compose. -/
def plHomeomorphTrans (h : Canon.PLHomeomorph K L) (h' : Canon.PLHomeomorph L M) :
    Canon.PLHomeomorph K M where
  toFun := h'.toFun ∘ h.toFun
  invFun := h.invFun ∘ h'.invFun
  mapsTo := h'.mapsTo.comp h.mapsTo
  mapsTo_inv := h.mapsTo_inv.comp h'.mapsTo_inv
  leftInvOn := h.leftInvOn.comp h'.leftInvOn h.mapsTo
  rightInvOn := h.rightInvOn.comp h'.rightInvOn h'.mapsTo_inv
  isPiecewiseAffineOn := h'.isPiecewiseAffineOn.comp h.isPiecewiseAffineOn h.mapsTo
  isPiecewiseAffineOn_inv := h.isPiecewiseAffineOn_inv.comp h'.isPiecewiseAffineOn_inv h'.mapsTo_inv

/-- Piecewise linear homeomorphisms in coordinates have inverses. -/
def plHomeomorphSymm (h : Canon.PLHomeomorph K L) : Canon.PLHomeomorph L K where
  toFun := h.invFun
  invFun := h.toFun
  mapsTo := h.mapsTo_inv
  mapsTo_inv := h.mapsTo
  leftInvOn := h.rightInvOn
  rightInvOn := h.leftInvOn
  isPiecewiseAffineOn := h.isPiecewiseAffineOn_inv
  isPiecewiseAffineOn_inv := h.isPiecewiseAffineOn

variable [DecidableEq V] [DecidableEq W]

/-- A finite complex with its vertices numbered. -/
def numberVertices (K : AbstractSimplicialComplex V) :
    AbstractSimplicialComplex (Fin (Fintype.card V)) where
  toPreAbstractSimplicialComplex := K.toPreAbstractSimplicialComplex.map (Fintype.equivFin V)
  singleton_mem i := ⟨{(Fintype.equivFin V).symm i}, K.singleton_mem _, by simp⟩

/-- Numbering the vertices does not change the complex up to piecewise linear homeomorphism. -/
def plHomeomorphNumberVertices (K : AbstractSimplicialComplex V) :
    Canon.PLHomeomorph K (numberVertices K) :=
  Canon.PLHomeomorph.ofVertexEquiv (Fintype.equivFin V) fun s => by
    rw [Finset.map_eq_image]
    exact (Finset.image_injective (Fintype.equivFin V).injective).mem_set_image

variable (K L) in
/-- **Piecewise linear homeomorphisms.**  Two finite complexes are piecewise linearly homeomorphic
in the coordinates of their vertices exactly when their standard realisations are. -/
theorem nonempty_plHomeomorph_iff :
    Nonempty (Canon.PLHomeomorph K L) ↔
      Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex)
        (onFinsupp (𝕜 := ℝ) L.toPreAbstractSimplicialComplex)) := by
  constructor
  · rintro ⟨h⟩
    obtain ⟨e⟩ := nonempty_plEquiv_of_plHomeomorph
      (plHomeomorphTrans (plHomeomorphSymm (plHomeomorphNumberVertices K))
        (plHomeomorphTrans h (plHomeomorphNumberVertices L)))
    obtain ⟨f⟩ := nonempty_plEquiv_onFinsupp_map K.toPreAbstractSimplicialComplex
      (Fintype.equivFin V).injective
    obtain ⟨g⟩ := nonempty_plEquiv_onFinsupp_map L.toPreAbstractSimplicialComplex
      (Fintype.equivFin W).injective
    exact ⟨(f.symm.trans e).trans g⟩
  · rintro ⟨e⟩
    let : Fintype {v // ({v} : Finset V) ∈ K.faces} := Fintype.ofFinite _
    let : Fintype {w // ({w} : Finset W) ∈ L.faces} := Fintype.ofFinite _
    obtain ⟨h⟩ := PreAbstractSimplicialComplex.nonempty_plHomeomorph e
    have hK := Canon.PLHomeomorph.ofVertexEquiv
      (K := K.toPreAbstractSimplicialComplex.vertexComplex) (L := K)
      (Equiv.subtypeUnivEquiv K.singleton_mem) fun s => by rw [Finset.map_eq_image]; rfl
    have hL := Canon.PLHomeomorph.ofVertexEquiv
      (K := L.toPreAbstractSimplicialComplex.vertexComplex) (L := L)
      (Equiv.subtypeUnivEquiv L.singleton_mem) fun s => by rw [Finset.map_eq_image]; rfl
    exact ⟨plHomeomorphTrans (plHomeomorphSymm hK) (plHomeomorphTrans h hL)⟩

/-- **The boundary of the simplex.**  The standard realisation of the complex of nonempty proper
faces on `n + 2` vertices is the official boundary of the standard simplex of dimension `n + 1`. -/
theorem onFinsupp_simplexBoundary (n : ℕ) :
    onFinsupp (𝕜 := ℝ) (Canon.SimplicialComplex.simplexBoundary n).toPreAbstractSimplicialComplex =
      stdSimplexBoundary (n + 1) :=
  rfl

/-- **Combinatorial spheres.**  A finite complex is a combinatorial `n`-sphere in the sense of the
proofs exactly when its standard realisation is one in the official sense. -/
theorem isCombinatorialSphere_iff (n : ℕ) (L : AbstractSimplicialComplex W) :
    Canon.SimplicialComplex.IsCombinatorialSphere n L ↔
      (onFinsupp (𝕜 := ℝ) L.toPreAbstractSimplicialComplex).IsCombinatorialSphere n :=
  nonempty_plHomeomorph_iff L (Canon.SimplicialComplex.simplexBoundary n)

end PiecewiseLinear

section Manifold

variable {V : Type u} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

omit [Fintype V] in
/-- The official link of a vertex in the standard realisation is the realisation of the link that
the proofs use, a complex on the neighbours of the vertex. -/
theorem link_single_eq (v : V) :
    (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).link {Finsupp.single v 1} =
      onFinsupp ((Canon.SimplicialComplex.vertexLink K v).toPreAbstractSimplicialComplex.map
        Subtype.val) := by
  classical
  refine link_single_onFinsupp _ _ v fun u => ⟨?_, fun ⟨hu, hd, hv⟩ => ?_⟩
  · rintro ⟨t, ⟨ht, h⟩, rfl⟩
    rw [Finset.map_eq_image] at h
    refine ⟨(K.isRelLowerSet_faces h).2 (Finset.subset_insert _ _) (ht.image _), ?_, h⟩
    rw [Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨w, -, hw⟩
    exact w.2.1 (Finset.mem_singleton.2 hw)
  · have hmem : ∀ w ∈ u, w ∈ Canon.SimplicialComplex.linkVertices K {v} := fun w hw =>
      ⟨fun h => Finset.disjoint_singleton_left.1 hd (Finset.mem_singleton.1 h ▸ hw),
        (K.isRelLowerSet_faces hv).2 (by
          rw [Finset.insert_eq, Finset.union_comm]
          exact Finset.union_subset_union_right (Finset.singleton_subset_iff.2 hw))
          (Finset.insert_nonempty _ _)⟩
    have himage : (u.subtype (· ∈ Canon.SimplicialComplex.linkVertices K {v})).image
        Subtype.val = u :=
      (Finset.map_eq_image _ _).symm.trans (Finset.subtype_map_of_mem hmem)
    refine ⟨_, ⟨Finset.image_nonempty.1 (himage ▸ (K.isRelLowerSet_faces hu).1), ?_⟩, himage⟩
    rw [Finset.map_eq_image]
    exact himage.symm ▸ hv

/-- The link of a vertex is a combinatorial sphere in the sense of the proofs exactly when it is one
in the official sense. -/
theorem isCombinatorialSphere_vertexLink_iff (n : ℕ) (v : V)
    [Fintype (Canon.SimplicialComplex.linkVertices K {v})] :
    Canon.SimplicialComplex.IsCombinatorialSphere n (Canon.SimplicialComplex.vertexLink K v) ↔
      ((onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).link
        {Finsupp.single v 1}).IsCombinatorialSphere n := by
  rw [isCombinatorialSphere_iff, link_single_eq]
  obtain ⟨e⟩ := nonempty_plEquiv_onFinsupp_map
    (Canon.SimplicialComplex.vertexLink K v).toPreAbstractSimplicialComplex Subtype.val_injective
  exact ⟨fun ⟨f⟩ => ⟨e.trans f⟩, fun ⟨f⟩ => ⟨e.symm.trans f⟩⟩

/-- The vertex links of a finite complex are spheres exactly when its standard realisation is a
combinatorial manifold. -/
theorem isCombinatorialManifold_succ_iff (n : ℕ) :
    (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).IsCombinatorialManifold (n + 1) ↔
      ∀ v, ((onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).link
        {Finsupp.single v 1}).IsCombinatorialSphere n := by
  refine ⟨fun h v => h.2 _
    ((single_mem_vertices_onFinsupp _ v).2 (K.singleton_mem v)), fun h =>
    ⟨finite_faces_onFinsupp _, fun x hx => ?_⟩⟩
  obtain ⟨v, -, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hx
  exact h v

/-- **Combinatorial 3-manifolds.**  A finite complex is a combinatorial 3-manifold in the sense of
the proofs exactly when its standard realisation is one in the official sense. -/
theorem isCombinatorialThreeManifold_iff :
    Canon.SimplicialComplex.IsCombinatorialThreeManifold K ↔
      (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).IsCombinatorialManifold 3 := by
  classical
  rw [isCombinatorialManifold_succ_iff]
  exact forall_congr' fun v => isCombinatorialSphere_vertexLink_iff K 2 v

/-- **Combinatorial 4-manifolds.**  A finite complex is a combinatorial 4-manifold in the sense of
the proofs exactly when its standard realisation is one in the official sense. -/
theorem isCombinatorialFourManifold_iff :
    Canon.SimplicialComplex.IsCombinatorialFourManifold K ↔
      (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).IsCombinatorialManifold 4 := by
  classical
  rw [isCombinatorialManifold_succ_iff]
  exact forall_congr' fun v => isCombinatorialSphere_vertexLink_iff K 3 v

end Manifold

end Published2.Links.Triangulation
