import Canon.Lemmas.FiniteGauge.PointedBundles
import Canon.Lemmas.FiniteGauge.PrismStateSum
import Canon.Lemmas.FurtherTheory.DijkgraafWitten.SimplicialTransport
import Canon.Lemmas.FurtherTheory.TuraevViro.Subtriangulation

/-!
# The integral over flat bundles as a sum over flat colourings

On a triangulated space the integral over the flat bundles with a given restriction to a
triangulated subspace is the sum over the flat colourings with a given restriction, divided by the
order of the group once for every vertex outside the subspace.

* `FurtherTheory.edgeColouring`: the flat colouring of a path transport.
* `FurtherTheory.restrictFlat`: the restriction of a flat colouring to a subspace.
* `FurtherTheory.colouringPhase`: the action of a flat colouring.
* `FurtherTheory.bundleIntegral_eq_sum`: the integral.
-/

open AlgebraicTopology FiniteGauge Set SingularSimplex

noncomputable section

namespace FurtherTheory

variable {G : Type*} [Group G] {X : Type} [TopologicalSpace X] {T : TriangulationB X}

/-- The transport along an edge of a simplex. -/
theorem edgeValue_edge (ρ : PathTransport X G) {d : ℕ} (s : T.Simplex d) (a b : Fin (d + 1))
    (h : a < b) : ρ.edgeValue (s.edge a b h).toSSet 0 1 = ρ.edgeValue s.toSSet a b := by
  classical
  have hpt : ∀ t : unitInterval, toMap (s.edge a b h).toSSet (stdVertexPath 0 1 t) =
      toMap s.toSSet (stdVertexPath a b t) := by
    intro t
    rw [TriangulationB.Simplex.toMap_toSSet, TriangulationB.Simplex.toMap_toSSet]
    refine congrArg T.toHomeomorph (Subtype.ext ?_)
    refine (coe_map_stdVertexPath (s.edge a b h).vertex 0 1 t).trans
      (Eq.trans ?_ (coe_map_stdVertexPath s.vertex a b t).symm)
    rw [s.edge_vertex_zero, s.edge_vertex_one]
  have h0 := hpt 0
  have h1 := hpt 1
  rw [Path.source, Path.source] at h0
  rw [Path.target, Path.target] at h1
  have hpath : vertexPath (s.edge a b h).toSSet 0 1 = (vertexPath s.toSSet a b).cast h0 h1 := by
    ext t
    exact hpt t
  rw [PathTransport.edgeValue, hpath, PathTransport.map_cast]
  rfl

variable (T) in
/-- The transports along the edges of a triangulation. -/
def edgeColouring (ρ : PathTransport X G) : T.FlatColouring G :=
  ⟨fun e => ρ.edgeValue e.toSSet 0 1, fun s => by
    beta_reduce
    rw [edgeValue_edge, edgeValue_edge, edgeValue_edge, ρ.edgeValue_mul]⟩

/-- The colour of an edge of a simplex. -/
theorem edgeColouring_edge (ρ : PathTransport X G) {d : ℕ} (s : T.Simplex d) (a b : Fin (d + 1))
    (h : a < b) : edgeColouring T ρ (s.edge a b h) = ρ.edgeValue s.toSSet a b :=
  edgeValue_edge ρ s a b h

/-- The colouring of a gauge transform is a gauge transform of the colouring. -/
theorem edgeColouring_gauge_eq (ρ : PathTransport X G) (k : X → G) : edgeColouring T (ρ.gauge k) =
    (edgeColouring T ρ).gauge fun i => (k (T.toHomeomorph (T.complex.vertex i)))⁻¹ :=
  TriangulationB.FlatColouring.ext' fun e => by
    change (ρ.gauge k).edgeValue e.toSSet 0 1 = _ * ρ.edgeValue e.toSSet 0 1 * _
    rw [PathTransport.edgeValue_gauge, PrincipalBundleB.toMap_toSSet_vertex,
      PrincipalBundleB.toMap_toSSet_vertex, inv_inv]

/-- Gauge transformations that are trivial at the vertices do not change the colouring. -/
theorem edgeColouring_gauge (ρ : PathTransport X G) {k : X → G}
    (hk : ∀ i, k (T.toHomeomorph (T.complex.vertex i)) = 1) :
    edgeColouring T (ρ.gauge k) = edgeColouring T ρ :=
  TriangulationB.FlatColouring.ext' fun e => by
    rw [edgeColouring_gauge_eq, TriangulationB.FlatColouring.gauge_apply, hk, hk, inv_one, one_mul,
      inv_one, mul_one]

variable (T) in
/-- Every flat colouring by a finite group is that of a path transport. -/
theorem edgeColouring_surjective [Finite G] :
    Function.Surjective (edgeColouring T : PathTransport X G → T.FlatColouring G) := fun c => by
  obtain ⟨ρ, hρ⟩ := exists_edgeValue_eq T c
  refine ⟨ρ, TriangulationB.FlatColouring.ext' fun e => (hρ e 0 1 (by decide)).trans ?_⟩
  refine congrArg c.1 (Subtype.ext ?_)
  exact e.pair_vertex

/-- The action of a flat colouring: the product over the tetrahedra of the values of `α` at the
colours of their edges, with the signs of the tetrahedra. -/
def colouringPhase (α : G → G → G → Circle) (ε : T.Simplex 3 → ℤˣ) (c : T.FlatColouring G) :
    Circle :=
  ∏ s : T.Simplex 3, α (c (s.edge 0 1 (by decide))) (c (s.edge 1 2 (by decide)))
    (c (s.edge 2 3 (by decide))) ^ ((ε s : ℤˣ) : ℤ)

section Subspace

variable {Y : Type} [TopologicalSpace Y] {T₀ : TriangulationB Y} {j : C(Y, X)}
  {ι : Fin T₀.numVertices → Fin T.numVertices} (h : IsSubtriangulation T₀ T j ι)

/-- The edges of a simplex of the subspace. -/
theorem IsSubtriangulation.simplex_edge {d : ℕ} (s : T₀.Simplex d) (a b : Fin (d + 1))
    (hab : a < b) : h.simplex (s.edge a b hab) = (h.simplex s).edge a b hab :=
  Subtype.ext (by
    change ({s.vertex a, s.vertex b} : Finset _).image ι = {(h.simplex s).vertex a, _}
    rw [Finset.image_insert, Finset.image_singleton, h.vertex_simplex, h.vertex_simplex])

/-- The restriction of a flat colouring to a triangulated subspace. -/
def restrictFlat (c : T.FlatColouring G) : T₀.FlatColouring G :=
  ⟨fun e => c (h.simplex e), fun s => by
    beta_reduce
    rw [h.simplex_edge, h.simplex_edge, h.simplex_edge]
    exact c.2 (h.simplex s)⟩

/-- The colouring of the restriction of a path transport. -/
theorem edgeColouring_comap (ρ : PathTransport X G) :
    edgeColouring T₀ (ρ.comap j) = restrictFlat h (edgeColouring T ρ) :=
  TriangulationB.FlatColouring.ext' fun e => by
    change ρ.edgeValue (singularSimplexMap 1 j e.toSSet) 0 1 = ρ.edgeValue (h.simplex e).toSSet 0 1
    rw [h.toSSet_simplex]

include h in
/-- A vertex in the subspace is one of its vertices. -/
theorem IsSubtriangulation.exists_vertex_eq {y : Y} {v : Fin T.numVertices}
    (hy : T.toHomeomorph (T.complex.vertex v) = j y) :
    ∃ u, ι u = v ∧ T₀.toHomeomorph (T₀.complex.vertex u) = y := by
  let s : T.Simplex 0 := ⟨{v}, T.singleton_mem v, Finset.card_singleton v⟩
  have hs : s.toSingular stdSimplex.barycenter = j y := by
    have h1 := PrincipalBundleB.toMap_toSSet_vertex s 0
    rw [TriangulationB.Simplex.toMap_toSSet] at h1
    have h2 : s.vertex 0 = v := Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem s.1 s.2.2 0)
    rw [h2, hy] at h1
    rw [← h1]
    congr 1
    exact Subsingleton.elim _ _
  obtain ⟨r, hr⟩ := h.exists_simplex_eq s hs.symm
  refine ⟨r.vertex 0, ?_, h.injective ?_⟩
  · rw [← h.vertex_simplex, hr]
    exact Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem s.1 s.2.2 0)
  · rw [← h.vertex_eq, ← hy, ← h.vertex_simplex, hr]
    congr 2
    exact Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem s.1 s.2.2 0)

/-- **The integral over flat bundles as a sum over flat colourings.** -/
theorem bundleIntegral_eq_sum [Finite G] [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Y]
    (τ : PathTransport Y G) (F : PathTransport X G → ℂ) (Φ : T.FlatColouring G → ℂ)
    (hF : ∀ ρ k, (∀ x ∈ range j, k x = 1) → F (ρ.gauge k) = F ρ)
    (hΦ : ∀ ρ, F ρ = Φ (edgeColouring T ρ))
    [Finite (Quotient (gaugeSetoid (range j) {ρ : PathTransport X G | ρ.comap j = τ}))] :
    bundleIntegral (range j) {ρ | ρ.comap j = τ} F =
      (Nat.card G : ℂ)⁻¹ ^ (T.numVertices - T₀.numVertices) *
        ∑ᶠ c : {c : T.FlatColouring G // restrictFlat h c = edgeColouring T₀ τ}, Φ c := by
  classical
  let pt : {v : Fin T.numVertices // v ∉ range ι} → X := fun v =>
    T.toHomeomorph (T.complex.vertex v)
  have hinj : Function.Injective pt := fun v w hvw =>
    Subtype.ext (T.complex.vertex_mem_openStar_iff.1 (T.toHomeomorph.injective hvw ▸
      T.complex.vertex_mem_openStar_iff.2 rfl))
  have hdisj : ∀ v, pt v ∉ range j := fun v ⟨y, hy⟩ => v.2 <|
    let ⟨u, hu, _⟩ := h.exists_vertex_eq hy.symm
    ⟨u, hu⟩
  -- the enlarged set has all the vertices
  have hvertex : ∀ v, T.toHomeomorph (T.complex.vertex v) ∈ range j ∪ range pt := fun v => by
    by_cases hv : v ∈ range ι
    · obtain ⟨u, rfl⟩ := hv
      exact Or.inl ⟨_, (h.vertex_eq u).symm⟩
    · exact Or.inr ⟨⟨v, hv⟩, rfl⟩
  have hmeet : ∀ a, ∃ p ∈ range j ∪ range pt, p ∈ connectedComponent a := fun a => by
    obtain ⟨v, hv⟩ := T.exists_joined_vertex a
    exact ⟨_, hvertex v, pathComponent_subset_component a hv.symm⟩
  have hgauge : ∀ k : X → G, (∀ x ∈ range j, k x = 1) → k ∘ j = fun _ => (1 : G) := fun k hk =>
    funext fun a => hk _ ⟨a, rfl⟩
  have hC : ∀ (ρ : PathTransport X G) k, ρ ∈ {ρ | ρ.comap j = τ} → (∀ x ∈ range j, k x = 1) →
      ρ.gauge k ∈ {ρ | ρ.comap j = τ} := fun ρ k hρ hk => by
    change (ρ.gauge k).comap j = τ
    rw [PathTransport.comap_gauge, hgauge k hk, PathTransport.gauge_one]
    exact hρ
  let Ψ : Quotient (gaugeSetoid (range j ∪ range pt) {ρ : PathTransport X G | ρ.comap j = τ}) →
      {c : T.FlatColouring G // restrictFlat h c = edgeColouring T₀ τ} :=
    Quotient.lift (fun ρ => ⟨edgeColouring T ρ.1, by rw [← edgeColouring_comap, ρ.2]⟩)
      fun ρ ρ' ⟨k, hk, e⟩ => Subtype.ext ((edgeColouring_gauge ρ.1 fun v =>
        hk _ (hvertex v)).symm.trans (congrArg (edgeColouring T) e.symm))
  have hΨ : Function.Bijective Ψ := by
    constructor
    · intro q q' e
      induction q using Quotient.inductionOn with
      | _ ρ =>
      induction q' using Quotient.inductionOn with
      | _ ρ' =>
      obtain ⟨k, hk, e'⟩ := exists_eq_gauge_of_edgeValue_eq T ρ.1 ρ'.1 fun s =>
        congrFun (congrArg (fun c => c.1.1) e) s
      have hkj : k ∘ j = fun _ => 1 := by
        refine PathTransport.eq_one_of_gauge_eq_self (D := range fun u =>
          T₀.toHomeomorph (T₀.complex.vertex u)) (fun a => ?_) τ ?_ ?_
        · obtain ⟨u, hu⟩ := T₀.exists_joined_vertex a
          exact ⟨_, ⟨u, rfl⟩, pathComponent_subset_component a hu.symm⟩
        · have h1 : ρ'.1.comap j = τ := ρ'.2
          have h2 : ρ.1.comap j = τ := ρ.2
          rw [e', PathTransport.comap_gauge, h2] at h1
          exact h1
        · rintro _ ⟨u, rfl⟩
          rw [Function.comp_apply, ← h.vertex_eq, hk]
      refine Quotient.sound ⟨k, ?_, e'⟩
      rintro _ (⟨y, rfl⟩ | ⟨v, rfl⟩)
      exacts [congrFun hkj y, hk v]
    · rintro ⟨c, hc⟩
      obtain ⟨ρ, rfl⟩ := edgeColouring_surjective T c
      rw [← edgeColouring_comap] at hc
      obtain ⟨k, hk, e⟩ := exists_eq_gauge_of_edgeValue_eq T₀ (ρ.comap j) τ fun s =>
        congrFun (congrArg Subtype.val hc) s
      let k' : X → G := Function.extend j k 1
      have hk' : k' ∘ j = k := Function.extend_comp h.injective k 1
      refine ⟨Quotient.mk _ ⟨ρ.gauge k', ?_⟩, Subtype.ext (edgeColouring_gauge ρ fun v => ?_)⟩
      · change (ρ.gauge k').comap j = τ
        rw [PathTransport.comap_gauge, hk', e]
      · by_cases hv : ∃ y, j y = T.toHomeomorph (T.complex.vertex v)
        · obtain ⟨y, hy⟩ := hv
          obtain ⟨u, -, hu⟩ := h.exists_vertex_eq hy.symm
          rw [← hy, ← hu]
          exact (congrFun hk' _).trans (hk u)
        · exact Function.extend_apply' _ _ _ hv
  have hcard : Nat.card ({v : Fin T.numVertices // v ∉ range ι} → G) =
      Nat.card G ^ (T.numVertices - T₀.numVertices) := by
    rw [Nat.card_fun]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin]
    exact congrArg _
      ((Set.card_range_of_injective h.strictMono.injective).trans (Fintype.card_fin _))
  rw [bundleIntegral_eq_finsum_pointed (range j) pt hinj hdisj hmeet _ hC F
    fun ρ k _ hk => hF ρ k hk, hcard, Nat.cast_pow, div_eq_inv_mul, inv_pow]
  congr 1
  refine finsum_eq_of_bijective Ψ hΨ fun q => ?_
  rw [hΦ]
  conv_rhs => rw [← Quotient.out_eq q]
  rfl

end Subspace

end FurtherTheory

end
