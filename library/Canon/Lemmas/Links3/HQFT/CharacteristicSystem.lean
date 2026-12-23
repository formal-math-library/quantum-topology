/-
The characteristic systems of a map on a triangulated space.
-/
import Canon.Lemmas.HQFT.StateSum.Degree
import Canon.Lemmas.Links3.HQFT.VertexPaths
import Canon.Published3.HQFT.Trivialization

/-!
# Characteristic systems

The characteristic systems of a map on a triangulated space are the holonomies for paths from the
images of the vertices to the base point that are constant at the base points.  They form one class.

* `Published3.isCharacteristicSystem_iff`: the paths of a characteristic system.
* `Published3.isCharacteristicSystem_iff_exists`: two of them differ by a function on the vertices.
* `Published3.XTrivialization.exists_paths`: the paths of a trivialization.
* `Published3.XTrivialization.homotopic_of_edgeHolonomy_eq`: they are unique up to homotopy.
* `Published3.XTrivialization.pathsExtend`: paths for a larger space extend them.
* `Published3.basepoints_subset`: the base points of a cobordism with trivialized ends are vertices.
-/

open DefectTQFT

universe u v w'

namespace Published3

section Map

variable {X : Type*} [TopologicalSpace X] {x : X} {M : Type*} [TopologicalSpace M]
  {T : TriangulationB M} {f : C(M, X)} {B : Set M}
  {g : T.complex.toPreAbstractSimplicialComplex.OrdEdge → FundamentalGroup.Concat X x}

/-- If the base points are vertices, the characteristic systems are the holonomies of the edges for
paths that are constant at the base points. -/
theorem isCharacteristicSystem_iff (hB : B ⊆ Set.range T.vertex) :
    IsCharacteristicSystem T f B g ↔
      ∃ δ : ∀ v, Path (f (T.vertex v)) x, (∀ v, T.vertex v ∈ B → ∀ t, δ v t = x) ∧
        edgeHolonomy (MulEquiv.refl _) T f δ = g :=
  VertexPaths.exists_hasEdgeHolonomy_iff _ _ _ hB _

/-- Over a path connected space there is a characteristic system. -/
theorem exists_isCharacteristicSystem [PathConnectedSpace X] (hB : B ⊆ Set.range T.vertex)
    (hf : ∀ p ∈ B, f p = x) :
    ∃ g : T.complex.toPreAbstractSimplicialComplex.OrdEdge → FundamentalGroup.Concat X x,
      IsCharacteristicSystem T f B g := by
  have h (v) : ∃ δ : Path (f (T.vertex v)) x, T.vertex v ∈ B → ∀ t, δ t = x := by
    by_cases hv : T.vertex v ∈ B
    · exact ⟨(Path.refl x).cast (hf _ hv) rfl, fun _ _ => rfl⟩
    · exact ⟨PathConnectedSpace.somePath _ _, fun h => absurd h hv⟩
  choose δ hδ using h
  exact ⟨_, (isCharacteristicSystem_iff hB).2 ⟨δ, hδ, rfl⟩⟩

/-- Two characteristic systems differ by a function on the vertices that is one at the base points.
-/
theorem isCharacteristicSystem_iff_exists (hB : B ⊆ Set.range T.vertex)
    (h : IsCharacteristicSystem T f B g)
    {g' : T.complex.toPreAbstractSimplicialComplex.OrdEdge → FundamentalGroup.Concat X x} :
    IsCharacteristicSystem T f B g' ↔ ∃ γ : Fin T.numVertices → FundamentalGroup.Concat X x,
      (∀ v, T.vertex v ∈ B → γ v = 1) ∧ ∀ e, g' e = γ e.1.1 * g e * (γ e.1.2)⁻¹ := by
  obtain ⟨δ, hδ, rfl⟩ := (isCharacteristicSystem_iff hB).1 h
  rw [isCharacteristicSystem_iff hB]
  constructor
  · rintro ⟨δ', hδ', rfl⟩
    refine ⟨fun v => (FundamentalGroup.Concat.mk ((δ v).symm.trans (δ' v)))⁻¹, fun v hv => ?_,
      fun e => ?_⟩
    · rw [inv_eq_one, show (δ v).symm.trans (δ' v) = Path.refl x from Path.ext (funext fun t => ?_)]
      · rfl
      · rw [Path.trans_apply]
        split_ifs
        · exact hδ v hv _
        · exact hδ' v hv _
    · have h1 (v) : (δ' v).Homotopic ((δ v).trans ((δ v).symm.trans (δ' v))) := by
        rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc,
          Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.refl_trans]
      rw [inv_inv, VertexPaths.edgeHolonomy_congr T (MulEquiv.refl _) f h1]
      exact VertexPaths.edgeHolonomy_trans T (MulEquiv.refl _) f δ _ e
  · rintro ⟨γ, hγ, hg⟩
    have hc (v) : ∃ c : Path x x, FundamentalGroup.Concat.mk c = (γ v)⁻¹ ∧
        (T.vertex v ∈ B → ∀ t, c t = x) := by
      by_cases hv : T.vertex v ∈ B
      · exact ⟨.refl x, by rw [hγ v hv]; rfl, fun _ _ => rfl⟩
      · obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective
          (FundamentalGroup.toPath (γ v)⁻¹.unop)
        exact ⟨c, congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q)) hc,
          fun h => absurd h hv⟩
    choose c hc hx using hc
    refine ⟨fun v => (δ v).trans (c v), fun v hv t => ?_, funext fun e => ?_⟩
    · rw [Path.trans_apply]
      split_ifs
      · exact hδ v hv _
      · exact hx v hv _
    · refine (VertexPaths.edgeHolonomy_trans T (MulEquiv.refl _) f δ c e).trans ?_
      rw [hg, MulEquiv.refl_apply, MulEquiv.refl_apply, hc, hc, inv_inv]

end Map

variable {X : Type v} [TopologicalSpace X] {x : X}

section Manifold

variable {d : ℕ} {M : HQFT.XManifold.{u} X x d}

/-- The characteristic system of a trivialization consists of the holonomies for paths that are
constant at the base points. -/
theorem XTrivialization.exists_paths (τ : XTrivialization M) :
    ∃ δ : ∀ v, Path (M.charMap (τ.T.vertex v)) x,
      (∀ v, τ.T.vertex v ∈ M.basepoints → ∀ t, δ v t = x) ∧
        edgeHolonomy (MulEquiv.refl _) τ.T M.charMap δ = τ.system :=
  (VertexPaths.exists_hasEdgeHolonomy_iff _ _ _ τ.basepoints_subset _).1 τ.isCharacteristicSystem

/-- Paths with equal holonomies are homotopic if they are homotopic at the base points. -/
theorem XTrivialization.homotopic_of_edgeHolonomy_eq {T : TriangulationB M.M}
    (hT : M.basepoints ⊆ Set.range T.vertex) {δ δ' : ∀ v, Path (M.charMap (T.vertex v)) x}
    (hb : ∀ v, T.vertex v ∈ M.basepoints → (δ v).Homotopic (δ' v)) {G : Type*} [Group G]
    {φ : FundamentalGroup.Concat X x ≃* G}
    (h : edgeHolonomy φ T M.charMap δ = edgeHolonomy φ T M.charMap δ') (w : Fin T.numVertices) :
    (δ w).Homotopic (δ' w) := by
  obtain ⟨p, ⟨hp, hpw⟩, -⟩ := M.existsUnique_basepoint (T.vertex w)
  obtain ⟨v, rfl⟩ := hT hp
  refine VertexPaths.homotopic_of_edgeHolonomy_eq T φ M.charMap h (hb v hp) ?_
  rw [← connectedComponent_eq hpw]
  exact mem_connectedComponent

end Manifold

/-- On the edges of a subcomplex the holonomies are those of the restricted paths. -/
theorem edgeHolonomy_restrict {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {f : M → N}
    (hf : Continuous f) {T : TriangulationB M} {T' : TriangulationB N}
    {ι : Fin T.numVertices → Fin T'.numVertices} (hι : IsSubtriangulation f T T' ι) {g : C(M, X)}
    {g' : C(N, X)} (hg : ∀ m, g m = g' (f m)) {δ : ∀ v, Path (g (T.vertex v)) x}
    {δ' : ∀ v, Path (g' (T'.vertex v)) x} (hδ : PathsExtend ι δ δ') {G : Type*} [Group G]
    (φ : FundamentalGroup.Concat X x ≃* G)
    (e : T.complex.toPreAbstractSimplicialComplex.OrdEdge)
    (d : T'.complex.toPreAbstractSimplicialComplex.OrdEdge) (hd : d.1 = (ι e.1.1, ι e.1.2)) :
    edgeHolonomy φ T' g' δ' d = edgeHolonomy φ T g δ e := by
  have h := HQFT.StateSum.edgeDegree_map φ (f := ⟨f, hf⟩) hι.injective hι.mem hι.apply g' g hg δ δ'
    hδ e.2.2
  refine inv_injective ((HQFT.StateSum.edgeDegree_of_mem φ T' g' δ' d.2.2).symm.trans
    (Eq.trans ?_ (h.trans (HQFT.StateSum.edgeDegree_of_mem φ T g δ e.2.2))))
  rw [hd]

/-- The edges of a subcomplex are edges. -/
theorem exists_ordEdge {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {f : M → N}
    {T : TriangulationB M} {T' : TriangulationB N} {ι : Fin T.numVertices → Fin T'.numVertices}
    (hι : IsSubtriangulation f T T' ι)
    (e : T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    ∃ d : T'.complex.toPreAbstractSimplicialComplex.OrdEdge, d.1 = (ι e.1.1, ι e.1.2) :=
  ⟨⟨_, hι.lt _ _ e.2.1 e.2.2, by simpa [Finset.image_insert] using hι.mem _ e.2.2⟩, rfl⟩

/-- Paths for a triangulated manifold extend those of a trivialized submanifold up to homotopy if
they have the same holonomies there and are constant at its base points. -/
theorem XTrivialization.pathsExtend {d : ℕ} {M : HQFT.XManifold.{u} X x d} (τ : XTrivialization M)
    {N : Type u} [TopologicalSpace N] {f : M.M → N} (hf : Continuous f) {T : TriangulationB N}
    {ι : Fin τ.T.numVertices → Fin T.numVertices} (hι : IsSubtriangulation f τ.T T ι)
    {g : C(N, X)} (hg : ∀ m, M.charMap m = g (f m))
    {δ : ∀ v, Path (M.charMap (τ.T.vertex v)) x}
    (hδ : ∀ v, τ.T.vertex v ∈ M.basepoints → ∀ t, δ v t = x)
    (hτ : edgeHolonomy (MulEquiv.refl _) τ.T M.charMap δ = τ.system)
    {δ' : ∀ v, Path (g (T.vertex v)) x}
    (hδ' : ∀ v, τ.T.vertex v ∈ M.basepoints → ∀ t, δ' (ι v) t = x)
    (h : ∀ e d, d.1 = (ι e.1.1, ι e.1.2) →
      edgeHolonomy (MulEquiv.refl _) T g δ' d = τ.system e) : PathsExtend ι δ δ' := by
  have h1 (v) : M.charMap (τ.T.vertex v) = g (T.vertex (ι v)) :=
    (hg _).trans (congrArg g (HQFT.StateSum.vertex_eq_apply (f := ⟨f, hf⟩) hι.apply hι.injective
      v).symm)
  refine fun v => ⟨h1 v, XTrivialization.homotopic_of_edgeHolonomy_eq τ.basepoints_subset
    (φ := MulEquiv.refl _) (δ := fun v => (δ' (ι v)).cast (h1 v) rfl) (fun v hv => ?_)
    (funext fun e => ?_) v⟩
  · rw [show (δ' (ι v)).cast (h1 v) rfl = δ v from
      Path.ext (funext fun t => (hδ' v hv t).trans (hδ v hv t).symm)]
  · obtain ⟨d, hd⟩ := exists_ordEdge hι e
    rw [hτ, ← h e d hd]
    exact (edgeHolonomy_restrict hf hι hg (fun v => ⟨h1 v, .refl _⟩) _ e d hd).symm

variable {W : HQFT.XCobordism.{u} X x 2} {τ₀ : XTrivialization W.xBase₀}
  {τ₁ : XTrivialization W.xBase₁}

/-- The vertices of the incoming surface in a triangulated cobordism. -/
theorem vertex_incoming (F : CobordismTriangulation W τ₀.T τ₁.T) (v) :
    F.T.vertex (F.ι₀ v) = W.incl₀ (τ₀.T.vertex v) :=
  HQFT.StateSum.vertex_eq_apply (f := ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩)
    F.isSubtriangulation₀.apply F.isSubtriangulation₀.injective v

/-- The vertices of the outgoing surface in a triangulated cobordism. -/
theorem vertex_outgoing (F : CobordismTriangulation W τ₀.T τ₁.T) (v) :
    F.T.vertex (F.ι₁ v) = W.incl₁ (τ₁.T.vertex v) :=
  HQFT.StateSum.vertex_eq_apply (f := ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩)
    F.isSubtriangulation₁.apply F.isSubtriangulation₁.injective v

/-- The base points of a cobordism are vertices of the trivialized ends. -/
theorem mem_basepoints_iff (F : CobordismTriangulation W τ₀.T τ₁.T) {p : W.W} :
    p ∈ W.basepoints ↔
      (∃ v, τ₀.T.vertex v ∈ W.xBase₀.basepoints ∧ F.T.vertex (F.ι₀ v) = p) ∨
        ∃ v, τ₁.T.vertex v ∈ W.xBase₁.basepoints ∧ F.T.vertex (F.ι₁ v) = p := by
  simp only [vertex_incoming, vertex_outgoing]
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · obtain ⟨v, rfl⟩ := τ₀.basepoints_subset hq
      exact .inl ⟨v, hq, rfl⟩
    · obtain ⟨v, rfl⟩ := τ₁.basepoints_subset hq
      exact .inr ⟨v, hq, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    exacts [.inl ⟨_, hv, rfl⟩, .inr ⟨_, hv, rfl⟩]

/-- The base points of a cobordism are vertices of every triangulation that extends those of the
trivialized ends. -/
theorem basepoints_subset (F : CobordismTriangulation W τ₀.T τ₁.T) :
    W.basepoints ⊆ Set.range F.T.vertex := fun p hp => by
  obtain ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩ := (mem_basepoints_iff F).1 hp
  exacts [⟨_, rfl⟩, ⟨_, rfl⟩]

end Published3
