import Canon.AlgebraicTopology.SimplicialComplex.VertexEmbedding
import Canon.Other.Proofs.Manifold.Triangulation.Singular
import Canon.Topology.ThreeManifold.TuraevViro.StateSumTQFT
import Mathlib.Order.Extension.Linear

/-!
# Simplices of ordered complexes and of ordered triangulations

An ordered triangulation numbers its vertices, so it has an underlying ordered complex: the
abstract complex on the numbers, in which `v` comes before `w` when `v < w` and the two span an
edge.  The simplices of this complex, as increasing tuples of vertices, are those of the
triangulation, and so are the edges of a simplex.

An ordered complex orders the vertices of each simplex only.  It comes from an ordered
triangulation exactly when it is finite and no chain of edges leads from a vertex back to it.

## Main results

* `simplexEquiv`: the simplices of `Canon.OrderedSimplicialComplex` are those of
  `OrderedTriangulation`, with the same vertices (`coe_simplexEquiv`).
* `simplexEquiv_edge`: the edges of a simplex agree.
* `exists_orderedTriangulation_iff`: the finite ordered complexes that are those of an ordered
  triangulation are the ones without directed cycles.
-/

open Finset

namespace Published2.Links.OrderedSimplex

section Triangulation

variable {M : Type*} [TopologicalSpace M] (T : OrderedTriangulation M)

/-- The numbering of the vertices of an ordered triangulation. -/
noncomputable def numbering : Fin T.card ≃ T.complex.vertices :=
  (@monoEquivOfFin T.complex.vertices _ T.vertexOrder T.card rfl).toEquiv

/-- The numbering of the vertices respects their order. -/
theorem numbering_symm_lt_iff (x y : T.complex.vertices) :
    (numbering T).symm x < (numbering T).symm y ↔ T.vertexOrder.lt x y :=
  let := T.vertexOrder
  (monoEquivOfFin T.complex.vertices rfl).symm.lt_iff_lt

/-- The ordered complex of an ordered triangulation: its vertices are the numbers of the vertices
of the triangulation, and `v` comes before `w` when `v < w` and the two span an edge. -/
def toComplex : Canon.OrderedSimplicialComplex (Fin T.card) where
  faces := {s | s.map T.vertex ∈ T.complex.faces}
  isRelLowerSet_faces s hs := ⟨by simpa using T.complex.nonempty_of_mem_faces hs,
    fun _ hts ht => T.complex.down_closed hs (map_subset_map.2 hts) (ht.map)⟩
  singleton_mem v := by
    rw [Set.mem_ofPred, map_singleton]
    exact Geometry.SimplicialComplex.mem_vertices.1 (numbering T v).2
  rel v w := v < w ∧ ({v, w} : Finset (Fin T.card)).map T.vertex ∈ T.complex.faces
  mem_of_rel h := h.2
  rel_irrefl v h := lt_irrefl v h.1
  rel_trans hs _ hu _ _ _ hw huv hvw := ⟨huv.1.trans hvw.1, T.complex.down_closed hs
    (map_subset_map.2 (insert_subset hu (singleton_subset_iff.2 hw))) (by simp)⟩
  rel_or_rel hs _ hv _ hw hne := hne.lt_or_gt.imp
    (fun h => ⟨h, T.complex.down_closed hs
      (map_subset_map.2 (insert_subset hv (singleton_subset_iff.2 hw))) (by simp)⟩)
    fun h => ⟨h, T.complex.down_closed hs
      (map_subset_map.2 (insert_subset hw (singleton_subset_iff.2 hv))) (by simp)⟩

/-- The simplices of the ordered complex of a triangulation are those of the triangulation. -/
def simplexEquiv (n : ℕ) : (toComplex T).Simplex n ≃ T.Simplex n :=
  Equiv.subtypeEquivRight fun s => and_congr_left fun hs =>
    ⟨fun h i j hij => (h i j hij).1, fun h i j hij => ⟨h hij, T.complex.down_closed hs
      (map_subset_map.2 (insert_subset (mem_image_of_mem s (mem_univ i))
        (singleton_subset_iff.2 (mem_image_of_mem s (mem_univ j))))) (by simp)⟩⟩

/-- Corresponding simplices have the same vertices. -/
@[simp]
theorem coe_simplexEquiv {n : ℕ} (s : (toComplex T).Simplex n) : (simplexEquiv T n s).1 = s.1 :=
  rfl

/-- Corresponding simplices have the same edges. -/
theorem simplexEquiv_edge {n : ℕ} (s : (toComplex T).Simplex n) (i j : Fin (n + 1)) (h : i < j) :
    simplexEquiv T 1 (s.edge i j h) = (simplexEquiv T n s).edge i j h :=
  rfl

end Triangulation

/-- The basis vectors of a coordinate space realise every abstract complex on the coordinates. -/
theorem isRealizingEmbedding_single {V : Type*} {n : ℕ} (L : AbstractSimplicialComplex V)
    (e : V ≃ Fin n) : L.IsRealizingEmbedding fun v => EuclideanSpace.single (e v) (1 : ℝ) := by
  have h : LinearIndependent ℝ fun v => EuclideanSpace.single (e v) (1 : ℝ) := by
    simpa [Function.comp_def] using
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.comp e e.injective
  exact AbstractSimplicialComplex.isRealizingEmbedding_of_affineIndependent h.affineIndependent
    fun σ _ => h.comp _ Subtype.val_injective

/-- A finite abstract complex with numbered vertices is that of an ordered triangulation of its
standard realisation. -/
theorem exists_orderedTriangulation {V : Type*} [DecidableEq V] {n : ℕ}
    (K : AbstractSimplicialComplex V) (a : V ≃ Fin n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (T : OrderedTriangulation M) (e : V ≃ Fin T.card),
      (∀ v w, a v < a w ↔ e v < e w) ∧
      ∀ s : Finset V, (s.image e).map T.vertex ∈ T.complex.faces ↔ s ∈ K.faces := by
  have : Finite V := .of_equiv _ a.symm
  have hφ := isRealizingEmbedding_single K a
  let L := K.toGeometric _ hφ
  have hL (s : Finset V) :
      s.image (fun v => EuclideanSpace.single (a v) (1 : ℝ)) ∈ L.faces ↔ s ∈ K.faces := by
    refine ⟨fun ⟨t, ht, hts⟩ => ?_, fun hs => ⟨s, hs, by beta_reduce; convert rfl⟩⟩
    have : t = s := by
      refine Finset.image_injective hφ.injective ?_
      convert hts
    exact this ▸ ht
  let g : V ≃ L.vertices := Equiv.ofBijective
    (fun v => ⟨EuclideanSpace.single (a v) (1 : ℝ), by
      rw [Geometry.SimplicialComplex.mem_vertices]
      simpa using (hL {v}).2 (K.singleton_mem v)⟩)
    ⟨fun v w h => hφ.injective (congrArg Subtype.val h), fun ⟨x, t, ht, hx⟩ => by
      classical
      have hx' : x ∈ t.image fun v => EuclideanSpace.single (a v) (1 : ℝ) := by
        have := Finset.mem_singleton_self x
        rw [← hx] at this
        convert this
      obtain ⟨v, hv, hvx⟩ := Finset.mem_image.1 hx'
      exact ⟨v, Subtype.ext hvx⟩⟩
  let T : OrderedTriangulation L.space :=
    { N := n
      complex := L
      finite_faces := (Set.toFinite K.faces).image _
      homeo := Homeomorph.refl _
      vertexOrder := LinearOrder.lift' (fun x => a (g.symm x)) (a.injective.comp g.symm.injective) }
  have hb (v : V) : T.vertex ((numbering T).symm (g v)) = EuclideanSpace.single (a v) (1 : ℝ) :=
    congrArg Subtype.val ((numbering T).apply_symm_apply (g v))
  refine ⟨L.space, inferInstance, T, g.trans (numbering T).symm, fun v w => ?_, fun s => ?_⟩
  · refine Iff.trans ?_ (numbering_symm_lt_iff T (g v) (g w)).symm
    change _ ↔ a (g.symm (g v)) < a (g.symm (g w))
    rw [g.symm_apply_apply, g.symm_apply_apply]
  · rw [← hL, Finset.map_eq_image, Finset.image_image]
    exact iff_of_eq (congrArg (· ∈ L.faces) (Finset.image_congr fun v _ => hb v))

/-- The vertices of a finite ordered complex without directed cycles can be numbered along its
edges. -/
theorem exists_numbering {V : Type*} [DecidableEq V] [Finite V]
    {K : Canon.OrderedSimplicialComplex V} (h : ∀ v, ¬ Relation.TransGen K.rel v v) :
    ∃ (n : ℕ) (a : V ≃ Fin n), ∀ v w, K.rel v w → a v < a w := by
  let P : PartialOrder V :=
    { le := Relation.ReflTransGen K.rel
      le_refl := fun _ => .refl
      le_trans := fun _ _ _ => .trans
      le_antisymm := fun v w hvw hwv => by
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 hvw with rfl | hvw
        · rfl
        · exact (h v (hvw.trans_left hwv)).elim }
  have : Fintype (LinearExtension V) := @Fintype.ofFinite _ ‹Finite V›
  let b := monoEquivOfFin (LinearExtension V) rfl
  refine ⟨_, b.symm.toEquiv, fun v w hvw => b.symm.lt_iff_lt.2 (lt_of_le_of_ne
    (toLinearExtension.monotone (.single hvw : P.le v w)) fun e => ?_)⟩
  exact K.rel_irrefl w ((show v = w from e) ▸ hvw)

/-- A finite ordered complex has the simplices of an ordered triangulation, for some numbering of
its vertices, exactly when no chain of edges leads from a vertex back to it. -/
theorem exists_orderedTriangulation_iff {V : Type*} [DecidableEq V] [Finite V]
    (K : Canon.OrderedSimplicialComplex V) :
    (∃ (M : Type) (_ : TopologicalSpace M) (T : OrderedTriangulation M) (e : V ≃ Fin T.card),
      ∀ (n : ℕ) (s : Fin (n + 1) → V),
        (∃ σ : K.Simplex n, σ.1 = s) ↔ ∃ τ : T.Simplex n, τ.1 = e ∘ s) ↔
      ∀ v, ¬ Relation.TransGen K.rel v v := by
  constructor
  · rintro ⟨M, _, T, e, h⟩ v hv
    have key {v w : V} (hvw : K.rel v w) : e v < e w := by
      obtain ⟨τ, hτ⟩ := (h 1 ![v, w]).1 ⟨⟨![v, w], fun i j hij => by
        fin_cases i <;> fin_cases j <;> first | exact hvw | exact absurd hij (by decide), by
          convert K.mem_of_rel hvw
          ext; simp [Fin.exists_fin_two, eq_comm]⟩, rfl⟩
      simpa [hτ] using τ.2.1 (show (0 : Fin 2) < 1 by decide)
    exact lt_irrefl _ (Relation.TransGen.trans_induction_on (motive := fun {a b} _ => e a < e b)
      hv key fun _ _ => lt_trans)
  · intro h
    obtain ⟨n, a, ha⟩ := exists_numbering h
    obtain ⟨M, _, T, e, hae, he⟩ := exists_orderedTriangulation K.toAbstractSimplicialComplex a
    refine ⟨M, _, T, e, fun n s => ⟨?_, ?_⟩⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨⟨e ∘ σ.1, fun i j hij => (hae _ _).1 (ha _ _ (σ.2.1 i j hij)), by
        rw [← image_image, he]
        exact σ.2.2⟩, rfl⟩
    · rintro ⟨τ, hτ⟩
      have hs : univ.image s ∈ K.faces := by
        rw [← he, image_image]
        exact hτ ▸ τ.2.2
      refine ⟨⟨s, fun i j hij => ?_, hs⟩, rfl⟩
      have hlt : a (s i) < a (s j) := (hae _ _).2 ((hτ ▸ τ.2.1 : StrictMono (e ∘ s)) hij)
      exact (K.rel_or_rel hs _ (mem_image_of_mem s (mem_univ i)) _ (mem_image_of_mem s (mem_univ j))
        fun h => hlt.ne (congrArg a h)).resolve_right fun h' => lt_asymm hlt (ha _ _ h')

end Published2.Links.OrderedSimplex
