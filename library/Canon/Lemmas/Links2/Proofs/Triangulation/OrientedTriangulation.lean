import Canon.Bridge.Proofs.Export.Manifold.TriangulatedLinks
import Canon.Bridge.Proofs.StateSum.Triangulation
import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.Lemmas.Triangulation.OrientationCycle
import Canon.Lemmas.Triangulation.SingularChainValue
import Canon.Other.Proofs.Lemmas.Manifold.TriangulationSplit

/-!
# Oriented triangulations and ordered triangulations of three-manifolds

`Canon.OrientedSingularManifold.IsOrientedTriangulation` says that a homeomorphism from the
realisation of an oriented singular manifold onto an oriented three-manifold triangulates it as an
oriented manifold. The official `DefectTQFT.OrderedTriangulation` is a triangulation with total
order of a closed oriented manifold of any dimension, of class `C¹` on each closed simplex, with the
signs of its top simplices. In dimension three the official ones are the oriented triangulations of
the proofs for which a total order of all vertices orders the simplices and the homeomorphism is of
class `C¹` on each closed simplex.

## Main results

* `Published2.Links.Triangulation.orderedTriangulationEquiv`: the bijection between the official
  ordered triangulations and these oriented triangulations, with the vertices numbered in their
  order. It keeps the simplices, the homeomorphism and the signs.
* `Published2.Links.Triangulation.isOrientedTriangulation_numbered_iff`: the vertices of an oriented
  triangulation may be numbered.
-/

open scoped Manifold

open AlgebraicTopology

noncomputable section

namespace Published2.Links.Triangulation

section Signs

variable {M : Type*} [TopologicalSpace M] {T : TriangulationB M} {d : ℕ}

/-- Signs on the top simplices whose chain is a cycle orient the triangulation. -/
def orientationOfBoundaryEqZero (ε : T.Simplex (d + 1) → ℤˣ)
    (h : singularChainBoundary M (d + 1) (T.signedChain ε) = 0) : T.Orientation (d + 1) where
  sign := ε
  boundary_eq_zero t ht := by
    classical
    rw [finsum_eq_sum_of_fintype]
    by_cases hc : t.card = d + 1
    · rw [TriangulationB.singularChainBoundary_signedChain] at h
      have h' := DFunLike.congr_fun h (TriangulationB.Simplex.toSSet (⟨t, ht, hc⟩ : T.Simplex d))
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single ⟨t, ht, hc⟩, Finsupp.single_eq_same] at h'
      · exact h'
      · intro s _ hs
        exact Finsupp.single_eq_of_ne fun e => hs (TriangulationB.Simplex.injective_toSSet e.symm)
      · exact fun h => absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ => if_neg fun e => hc ?_
      rw [← e]
      exact (s.face i).2.2

end Signs

/-- An oriented triangulation of a closed oriented three-manifold in the sense of the proofs, for
which the simplices are ordered by the numbers of their vertices and the homeomorphism is of class
`C¹` on each closed simplex. -/
structure NumberedTriangulation (X : BordismB.ClosedOrientedManifold 3) where
  /-- The number of vertices. -/
  numVertices : ℕ
  /-- The oriented singular manifold. -/
  manifold : Canon.OrientedSingularManifold (Fin numVertices)
  /-- The homeomorphism from its realisation. -/
  homeomorph : Canon.geometricRealization manifold.toAbstractSimplicialComplex ≃ₜ X.carrier
  /-- The simplices are ordered by the numbers of their vertices. -/
  lt_of_rel : ∀ v w, manifold.rel v w → v < w
  /-- The homeomorphism is of class `C¹` on each closed simplex. -/
  isOfClass : (manifold.toTriangulation homeomorph).IsOfClass (𝓡 3) 1
  /-- The homeomorphism triangulates `X` as an oriented manifold. -/
  isOrientedTriangulation : manifold.IsOrientedTriangulation homeomorph X.orientation.toOther

variable {X : BordismB.ClosedOrientedManifold 3}

/-- The complex of a triangulation of a closed three-manifold is a singular manifold. -/
theorem isSingularManifold_complex (T : TriangulationB X.carrier) :
    T.complex.toPreAbstractSimplicialComplex.IsSingularManifold :=
  have : SecondCountableTopology X.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X.carrier
  Export.isSingularManifold_complex_of_manifold T
    (Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      Canon.manifoldInterior_eq_univ_of_chartedSpace)
    (Canon.manifoldBoundary_eq_empty_iff.2 Canon.manifoldInterior_eq_univ_of_chartedSpace)

/-- The signs of an ordered triangulation orient it. -/
def orientation (τ : DefectTQFT.OrderedTriangulation X) : τ.toTriangulation.Orientation 3 :=
  orientationOfBoundaryEqZero τ.sign <|
    eq_zero_of_mem_singularChainsIn_of_disjoint
      (by rw [ModelWithCorners.Boundaryless.boundary_eq_empty, disjoint_self, Set.bot_eq_empty])
      τ.isFundamentalCycle.2.1 τ.isFundamentalCycle.2.1

/-- An ordered triangulation of a closed oriented three-manifold as an oriented triangulation in the
sense of the proofs. -/
def toNumbered (τ : DefectTQFT.OrderedTriangulation X) : NumberedTriangulation X where
  numVertices := τ.toTriangulation.numVertices
  manifold := (orientation τ).toOtherManifold (isSingularManifold_complex _)
  homeomorph := (orientation τ).otherHomeomorph (isSingularManifold_complex _)
  lt_of_rel _ _ h := h.1
  isOfClass := τ.isOfClass
  isOrientedTriangulation := (orientation τ).isOrientedTriangulation_toOtherManifold
    (isSingularManifold_complex _) τ.isFundamentalCycle

namespace NumberedTriangulation

variable (S : NumberedTriangulation X)

/-- Two vertices are related exactly when they span an edge and are in increasing order. -/
theorem rel_iff (v w : Fin S.numVertices) :
    S.manifold.rel v w ↔ v < w ∧ {v, w} ∈ S.manifold.faces :=
  ⟨fun h => ⟨S.lt_of_rel v w h, S.manifold.mem_of_rel h⟩, fun ⟨h, hf⟩ =>
    (S.manifold.rel_or_rel hf v (by simp) w (by simp) h.ne).resolve_right
      fun h' => h.not_gt (S.lt_of_rel w v h')⟩

/-- A tetrahedron with its vertices in increasing order. -/
def simplex (s : (S.manifold.toTriangulation S.homeomorph).Simplex 3) : S.manifold.Simplex 3 :=
  ⟨s.vertex, fun i j h => (S.rel_iff _ _).2 ⟨s.vertex.strictMono h, (s.edge i j h).2.1⟩,
    (Finset.image_orderEmbOfFin_univ s.1 s.2.2).symm ▸ s.2.1⟩

/-- An oriented triangulation in the sense of the proofs as an ordered triangulation. -/
def toOrdered : DefectTQFT.OrderedTriangulation X where
  toTriangulation := S.manifold.toTriangulation S.homeomorph
  isOfClass := S.isOfClass
  sign s := S.manifold.sign (S.simplex s)
  isFundamentalCycle := by
    have h : (fun s => S.manifold.sign (S.simplex s)) =
        (S.manifold.toTriangulationOrientation S.homeomorph S.lt_of_rel).sign := funext fun s => by
      rw [← S.manifold.sign_toTriangulationOrientation S.homeomorph S.lt_of_rel]
      exact congrArg _ (Subtype.ext (Finset.image_orderEmbOfFin_univ s.1 s.2.2))
    rw [h]
    exact S.isOrientedTriangulation.isFundamentalCycle_singularChain S.lt_of_rel

end NumberedTriangulation

/-- Oriented singular manifolds on one ordered complex with the same signs are equal. -/
theorem manifold_congr {n : ℕ} {K : Canon.OrderedSimplicialComplex (Fin n)}
    {s s' : K.Simplex 3 → ℤˣ} (h : s = s') {h₁ h₂ h₁' h₂'} :
    (⟨K, h₁, s, h₂⟩ : Canon.OrientedSingularManifold (Fin n)) = ⟨K, h₁', s', h₂'⟩ := by
  subst h
  rfl

/-- Numbered triangulations with the same manifold and the same homeomorphism are equal. -/
theorem mk_congr {n : ℕ} {M M' : Canon.OrientedSingularManifold (Fin n)} (h : M = M')
    {e : Canon.geometricRealization M.toAbstractSimplicialComplex ≃ₜ X.carrier}
    {e' : Canon.geometricRealization M'.toAbstractSimplicialComplex ≃ₜ X.carrier} (he : HEq e e')
    {h₁ h₂ h₃ h₁' h₂' h₃'} :
    (⟨n, M, e, h₁, h₂, h₃⟩ : NumberedTriangulation X) = ⟨n, M', e', h₁', h₂', h₃'⟩ := by
  subst h
  cases he
  rfl

/-- **Ordered triangulations of a closed oriented three-manifold are the oriented triangulations of
the proofs** for which the simplices are ordered by the numbers of their vertices and the
homeomorphism is of class `C¹` on each closed simplex. -/
def orderedTriangulationEquiv : DefectTQFT.OrderedTriangulation X ≃ NumberedTriangulation X where
  toFun := toNumbered
  invFun := NumberedTriangulation.toOrdered
  left_inv τ := by
    have h : (fun s => (toNumbered τ).manifold.sign ((toNumbered τ).simplex s)) = τ.sign :=
      funext fun s => congrArg τ.sign (Subtype.ext (Finset.image_orderEmbOfFin_univ s.1 s.2.2))
    cases τ
    unfold NumberedTriangulation.toOrdered
    congr
  right_inv S := by
    have hrel : S.manifold.rel = fun v w => v < w ∧ {v, w} ∈ S.manifold.faces :=
      funext fun v => funext fun w => propext (S.rel_iff v w)
    have hsign : (fun t => S.manifold.sign (S.simplex ⟨t.vertices, t.2.2, t.card_vertices⟩)) =
        S.manifold.sign := funext fun t => congrArg S.manifold.sign <|
      Canon.OrderedSimplicialComplex.Simplex.eq_of_vertices_eq
        (Finset.image_orderEmbOfFin_univ t.vertices t.card_vertices)
    obtain ⟨n, ⟨⟨K, rel, h₁, h₂, h₃, h₄⟩, h₅, sign, h₆⟩, e, h₇, h₈, h₉⟩ := S
    change rel = fun v w : Fin n => v < w ∧ ({v, w} : Finset (Fin n)) ∈ K.faces at hrel
    subst hrel
    exact mk_congr (manifold_congr hsign) (heq_of_eq rfl)

/-- The bijection keeps the simplices. -/
theorem mem_faces_orderedTriangulationEquiv (τ : DefectTQFT.OrderedTriangulation X)
    (s : Finset (Fin τ.toTriangulation.numVertices)) :
    s ∈ (orderedTriangulationEquiv τ).manifold.faces ↔ s ∈ τ.toTriangulation.faces :=
  Iff.rfl

/-- The bijection keeps the homeomorphism. -/
theorem homeomorph_orderedTriangulationEquiv (τ : DefectTQFT.OrderedTriangulation X) :
    (orderedTriangulationEquiv τ).homeomorph = τ.toTriangulation.toHomeomorph :=
  rfl

/-- The bijection keeps the signs. -/
theorem sign_orderedTriangulationEquiv (τ : DefectTQFT.OrderedTriangulation X)
    (t : (orderedTriangulationEquiv τ).manifold.Simplex 3) :
    (orderedTriangulationEquiv τ).manifold.sign t = τ.sign ⟨t.vertices, t.2.2, t.card_vertices⟩ :=
  rfl

section Numbering

variable {V : Type} [DecidableEq V] [Fintype V] {n : ℕ} (S : Canon.OrientedSingularManifold V)
  (f : Fin n ≃ V)

/-- All vertices together are a union of components. -/
theorem isSplitBy_range : S.IsSplitBy (Set.range f.toEmbedding) :=
  fun _ _ _ _ b _ _ => ⟨f.symm b, f.apply_symm_apply b⟩

/-- An oriented singular manifold with its vertices numbered. -/
def numbered : Canon.OrientedSingularManifold (Fin n) :=
  S.part f.toEmbedding (isSplitBy_range S f)

/-- The realisation of the numbered manifold, with the coordinates moved to the old vertices. -/
def numberedHomeomorph :
    Canon.geometricRealization (numbered S f).toAbstractSimplicialComplex ≃ₜ
      Canon.geometricRealization S.toAbstractSimplicialComplex where
  toFun y := ⟨fun v => y.1 (f.symm v), by
    obtain ⟨s, hs, ⟨h₀, h₁⟩, h₂⟩ := Set.mem_iUnion₂.1 y.2
    refine Set.mem_iUnion₂.2 ⟨s.map f.toEmbedding, hs, ⟨fun v => h₀ _, ?_⟩, fun v hv => h₂ _ ?_⟩
    · exact (f.symm.sum_comp fun i => y.1 i).trans h₁
    · exact fun h => hv (by simpa using Finset.mem_map_of_mem f.toEmbedding h)⟩
  invFun x := ⟨fun i => x.1 (f i), by
    obtain ⟨s, hs, ⟨h₀, h₁⟩, h₂⟩ := Set.mem_iUnion₂.1 x.2
    refine Set.mem_iUnion₂.2
      ⟨s.map f.symm.toEmbedding, ?_, ⟨fun v => h₀ _, ?_⟩, fun i hi => h₂ _ ?_⟩
    · show (s.map f.symm.toEmbedding).map f.toEmbedding ∈ S.faces
      simpa [Finset.map_map] using hs
    · exact (f.sum_comp fun v => x.1 v).trans h₁
    · exact fun h => hi (by simpa using Finset.mem_map_of_mem f.symm.toEmbedding h)⟩
  left_inv y := Subtype.ext (funext fun i => congrArg y.1 (f.symm_apply_apply i))
  right_inv x := Subtype.ext (funext fun v => congrArg x.1 (f.apply_symm_apply v))
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    exact (continuous_apply (f.symm v)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply (f i)).comp continuous_subtype_val

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] (h : Canon.geometricRealization S.toAbstractSimplicialComplex ≃ₜ M)

/-- Numbering the vertices does not change whether a homeomorphism is an oriented triangulation. So
an oriented triangulation on any set of vertices comes under `orderedTriangulationEquiv` as soon as
a total order of the vertices extends those of the simplices: number the vertices in this order. -/
theorem isOrientedTriangulation_numbered_iff (o : Canon.ManifoldOrientation (𝓡 3) M) :
    (numbered S f).IsOrientedTriangulation ((numberedHomeomorph S f).trans h) o ↔
      S.IsOrientedTriangulation h o := by
  refine Eq.to_iff (congrArg (Canon.IsFundamentalCycle o) ?_)
  refine Fintype.sum_bijective (Canon.OrderedSimplicialComplex.mapSimplex f.toEmbedding)
    ⟨Canon.OrderedSimplicialComplex.mapSimplex_injective _ 3, fun s =>
      Canon.OrderedSimplicialComplex.exists_mapSimplex_eq (isSplitBy_range S f) s
        ⟨f.symm _, f.apply_symm_apply _⟩⟩ _ _ fun t => ?_
  refine congrArg₂ (fun (a : ℤ) c => a • Canon.SingularSimplex.toChain c) rfl
    (ContinuousMap.ext fun x => congrArg h (Subtype.ext ?_))
  rw [← Canon.OrderedSimplicialComplex.realizationMap_toRealization f.toEmbedding t x]
  funext v
  obtain ⟨i, rfl⟩ := f.surjective v
  refine Eq.trans ?_ (Canon.OrderedSimplicialComplex.realizationMap_apply_embedding
    f.toEmbedding _ i).symm
  exact congrArg _ (f.symm_apply_apply i)

end Numbering

end Published2.Links.Triangulation
