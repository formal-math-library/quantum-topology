/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Degree
import Canon.Lemmas.HQFT.StateSum.Existence.GlueValue
import Canon.Lemmas.StateSum.Graded.GhostCone
import Canon.Lemmas.Triangulation.PiecewiseLinear

/-!
# Renumbering the vertices of a filling

A permutation of the vertices of a filling that keeps the order on every edge gives a filling
with the same triangulation up to the names of the vertices, hence of the same value
(`HQFT.StateSum.Filling.value_renumber`).  In particular, if every neighbour of an end outside it
lies above that end, the end can be put first, in any order that agrees with the mark on its
edges.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
  {σ : Equiv.Perm (Fin T.numVertices)}

variable (T σ) in
/-- The renumbering, as a bijection of the vertices of a triangulation with those of the
renumbered one. -/
def reindexVertex : Fin T.numVertices ≃ Fin (T.reindex σ).numVertices :=
  σ

/-- A set of vertices is a simplex exactly when its renumbered image is one of the renumbered
triangulation. -/
theorem image_mem_reindex_faces_iff (s : Finset (Fin T.numVertices)) :
    s.image (T.reindexVertex σ) ∈ (T.reindex σ).faces ↔ s ∈ T.faces := by
  show (s.image σ).map σ.symm.toEmbedding ∈ T.faces ↔ _
  rw [Finset.map_eq_image, Finset.image_image]
  simp

/-- Every simplex of the renumbered triangulation is the image of a simplex. -/
theorem exists_image_reindexVertex {s : Finset (Fin (T.reindex σ).numVertices)}
    (hs : s ∈ (T.reindex σ).faces) : ∃ t ∈ T.faces, t.image (T.reindexVertex σ) = s := by
  refine ⟨s.image (T.reindexVertex σ).symm, ?_, ?_⟩
  · rw [← image_mem_reindex_faces_iff (σ := σ), Finset.image_image]
    simpa using hs
  · rw [Finset.image_image]
    simp

/-- The renumbered triangulation places the renumbered coordinates where the triangulation places
the coordinates. -/
theorem reindex_apply (y : T.complex.stdRealization) (y' : (T.reindex σ).complex.stdRealization)
    (h : ∀ v, (y' : Fin (T.reindex σ).numVertices → ℝ) (T.reindexVertex σ v) =
      (y : Fin T.numVertices → ℝ) v) :
    (T.reindex σ).toHomeomorph y' = T.toHomeomorph y :=
  congrArg T.toHomeomorph (Subtype.ext (funext h))

/-- The simplices of a renumbered triangulation. -/
def reindexSimplexEquiv (σ : Equiv.Perm (Fin T.numVertices)) (d : ℕ) :
    (T.reindex σ).Simplex d ≃ T.Simplex d where
  toFun s := ⟨s.1.map σ.symm.toEmbedding, s.2.1, (Finset.card_map _).trans s.2.2⟩
  invFun s := ⟨s.1.map σ.toEmbedding, by
    show (s.1.map σ.toEmbedding).map σ.symm.toEmbedding ∈ T.faces
    simpa [Finset.map_map] using s.2.1, (Finset.card_map _).trans s.2.2⟩
  left_inv s := Subtype.ext (by
    change (s.1.map σ.symm.toEmbedding).map σ.toEmbedding = s.1
    ext a
    rw [Finset.mem_map_equiv]
    exact Finset.mem_map' _)
  right_inv s := Subtype.ext (by
    change (s.1.map σ.toEmbedding).map σ.symm.toEmbedding = s.1
    simp [Finset.map_eq_image, Finset.image_image])

variable (hσ : ∀ u v, u < v → {u, v} ∈ T.faces → σ u < σ v)
include hσ

/-- A renumbering that keeps the order on every edge carries the increasing list of the vertices
of a simplex to that of its image. -/
theorem vertex_reindexSimplexEquiv_symm {d : ℕ} (s : T.Simplex d) (i : Fin (d + 1)) :
    ((reindexSimplexEquiv σ d).symm s).vertex i = σ (s.vertex i) := by
  refine (congrFun (Finset.orderEmbOfFin_unique ((reindexSimplexEquiv σ d).symm s).2.2
    (f := fun i => σ (s.vertex i)) (fun j => Finset.mem_map_of_mem σ.toEmbedding
      (Finset.orderEmbOfFin_mem _ _ j)) fun a b hab => ?_) i).symm
  refine hσ _ _ (s.vertex.strictMono hab) (T.down_closed _ s.2.1 _ ?_ (Finset.insert_nonempty _ _))
  exact Finset.insert_subset (Finset.orderEmbOfFin_mem _ _ _)
    (Finset.singleton_subset_iff.2 (Finset.orderEmbOfFin_mem _ _ _))

/-- The singular simplices are unchanged by such a renumbering. -/
theorem toSingular_reindexSimplexEquiv {d : ℕ} (s : (T.reindex σ).Simplex d) :
    s.toSingular = (reindexSimplexEquiv σ d s).toSingular := by
  obtain ⟨s, rfl⟩ := (reindexSimplexEquiv σ d).symm.surjective s
  rw [Equiv.apply_symm_apply]
  ext p
  refine congrArg T.toHomeomorph (Subtype.ext (funext fun v => ?_))
  have hv : (((reindexSimplexEquiv σ d).symm s).vertex : Fin (d + 1) → Fin T.numVertices) =
      fun i => σ (s.vertex i) := funext (vertex_reindexSimplexEquiv_symm hσ s)
  show (stdSimplex.map (((reindexSimplexEquiv σ d).symm s).vertex :
      Fin (d + 1) → Fin T.numVertices) p : Fin T.numVertices → ℝ) (σ v) =
    (stdSimplex.map s.vertex p : Fin T.numVertices → ℝ) v
  rw [hv]
  classical
  have key : ∀ (f : Fin (d + 1) → Fin T.numVertices) (w : Fin T.numVertices),
      (stdSimplex.map f p : Fin T.numVertices → ℝ) w = ∑ i with f i = w, (p : Fin (d + 1) → ℝ) i :=
    fun f w => by simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  refine (key (fun i => σ (s.vertex i)) (σ v)).trans (Eq.trans ?_ (key _ v).symm)
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact σ.injective.eq_iff

/-- Such a renumbering does not change the chain of signs. -/
theorem signedChain_reindex {d : ℕ} (ε : T.Simplex d → ℤˣ) :
    (T.reindex σ).signedChain (fun s => ε (reindexSimplexEquiv σ d s)) = T.signedChain ε :=
  Fintype.sum_equiv (reindexSimplexEquiv σ d) _ _ fun s => by
    rw [Simplex.toSSet, toSingular_reindexSimplexEquiv hσ, Simplex.toSSet]

omit hσ in
/-- A renumbered triangulation is of class `C¹` with the given one. -/
theorem IsOfClass.reindex {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H X] [IsManifold I 1 X]
    (hT : T.IsOfClass I 1) (σ : Equiv.Perm (Fin T.numVertices)) :
    (T.reindex σ).IsOfClass I 1 := by
  refine ⟨le_rfl, fun s hs => ?_⟩
  obtain ⟨g, hg, hgc, hinj⟩ := hT.2 _ (show s.map σ.symm.toEmbedding ∈ T.faces from hs)
  let P : (Fin T.numVertices → ℝ) ≃L[ℝ] (Fin T.numVertices → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ σ).toContinuousLinearEquiv
  have hPc : ∀ y ∈ AbstractSimplicialComplex.closedFace s,
      P y ∈ AbstractSimplicialComplex.closedFace (s.map σ.symm.toEmbedding) := fun y hy =>
    comp_mem_closedFace σ hy
  refine ⟨g ∘ P, fun y hy => hg (reindexHomeomorph T.faces σ y) (hPc _ hy),
    hgc.comp P.contDiff.contMDiff.contMDiffOn fun y hy => hPc y hy, fun (y : Fin T.numVertices → ℝ) hy L hL (v : Fin T.numVertices → ℝ) hv hsum hLv => ?_⟩
  have hinv : ∀ z ∈ AbstractSimplicialComplex.closedFace (s.map σ.symm.toEmbedding),
      P.symm z ∈ AbstractSimplicialComplex.closedFace s := fun z hz => by
    have := comp_mem_closedFace σ.symm hz
    rw [show (s.map σ.symm.toEmbedding).map σ.symm.symm.toEmbedding = s by
      ext a; rw [Finset.mem_map_equiv, Equiv.symm_symm]; exact Finset.mem_map' _] at this
    exact this
  have hd : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) 𝓘(ℝ, Fin T.numVertices → ℝ) P.symm
      (AbstractSimplicialComplex.closedFace (s.map σ.symm.toEmbedding)) (P y)
      (P.symm : (Fin T.numVertices → ℝ) →L[ℝ] (Fin T.numVertices → ℝ)) :=
    P.symm.hasFDerivWithinAt.hasMFDerivWithinAt
  have hL' : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I (g ∘ P)
      (AbstractSimplicialComplex.closedFace s) (P.symm (P y)) L := by
    rw [P.symm_apply_apply]
    exact hL
  have hgd := (hL'.comp (P y) hd fun z hz => hinv z hz).congr_of_eventuallyEq (f₁ := g)
    (Filter.Eventually.of_forall fun z => by simp) (by simp)
  have h0 := hinj (P y) (hPc y hy) _ hgd (P v)
    (fun i hi => hv _ fun h => hi (Finset.mem_map.2 ⟨σ i, h, σ.symm_apply_apply i⟩))
    ((Equiv.sum_comp σ v).trans hsum) (by
      show L (P.symm (P v)) = 0
      rw [P.symm_apply_apply, hLv])
  exact (by simpa using congrArg P.symm h0 : (v : Fin T.numVertices → ℝ) = 0)

end TriangulationB

namespace StateSum

/-- An embedding of ordered complexes that meets every simplex keeps the positional sum. -/
theorem positionalSum_eq_of_surjective_push {k : Type*} [Field k] {J I₀ V V' : Type*} [LT V]
    [LT V'] [DecidableEq V] [DecidableEq V'] {K : PreAbstractSimplicialComplex V}
    {K' : PreAbstractSimplicialComplex V'} [K.IsOrdered] [K'.IsOrdered] {f : V → V'}
    (hf : IsOrdEmbedding f K K') (hE : Function.Surjective (OrdEdge.push hf))
    (hT : Function.Surjective (OrdTriangle.push hf))
    (hS : Function.Surjective (OrdTetrahedron.push hf))
    {gp gn : TetWeights k J I₀} {P : Set (Fin 4 → V)} {P' : Set (Fin 4 → V')}
    {de : V → V → J → k} {de' : V' → V' → J → k} {wt : V → V → V → I₀ → k}
    {wt' : V' → V' → V' → I₀ → k}
    (hP : ∀ σ : K.OrdTetrahedron, f ∘ σ.toFun ∈ P' ↔ σ.toFun ∈ P)
    (hde : ∀ e : K.OrdEdge, de' (f e.1.1) (f e.1.2) = de e.1.1 e.1.2)
    (hwt : ∀ t : K.OrdTriangle,
      wt' (f t.1.1) (f t.1.2.1) (f t.1.2.2) = wt t.1.1 t.1.2.1 t.1.2.2) :
    positionalSum gp gn ∅ de' wt' K' P' = positionalSum gp gn ∅ de wt K P := by
  classical
  have bE : Function.Bijective (OrdEdge.push hf) := ⟨OrdEdge.push_injective hf, hE⟩
  have bT : Function.Bijective (OrdTriangle.push hf) := ⟨OrdTriangle.push_injective hf, hT⟩
  rw [positionalSum, positionalSum]
  refine finsum_eq_of_bijective (fun ℓ => ℓ ∘ OrdEdge.push hf)
    ((Equiv.ofBijective _ bE).symm.arrowCongr (Equiv.refl J)).bijective fun ℓ => ?_
  refine congrArg₂ (· * ·) (finsum_eq_of_bijective (fun s => s ∘ OrdTriangle.push hf)
    ((Equiv.ofBijective _ bT).symm.arrowCongr (Equiv.refl I₀)).bijective fun s => ?_)
    (finprod_eq_of_bijective _ bE fun e => ?_).symm
  · refine congrArg₂ (· * ·) ?_ (finprod_eq_of_bijective _ bT fun t => ?_).symm
    · refine (finprod_eq_of_bijective _ ⟨OrdTetrahedron.push_injective hf, hS⟩ fun σ => ?_).symm
      simp only [Set.mem_empty_iff_false, exists_false, if_false]
      exact (tetScalar_push hf (hP σ) (gp := gp) (gn := gn) ℓ s).symm
    · exact (congrFun (hwt t) _).symm
  · exact (congrFun (hde e) _).symm

end StateSum

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)
  (R : Reps k γ) {W : XCobordism.{u} X x 2} {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}

/-- The path at an equal index, cast twice, is the path cast once. -/
theorem homotopic_cast_cast {ι : Type*} {f : ι → X} (p : ∀ v, Path (f v) x) {u v : ι}
    (huv : u = v) {a b : X} {ha : a = f u} {hb : b = a} {hv : b = f v} {q : Path b x}
    (hp : ((p v).cast hv rfl).Homotopic q) : (((p u).cast ha rfl).cast hb rfl).Homotopic q := by
  subst huv
  exact hp

namespace Filling

variable (F : Filling W m₀ m₁) (σ : Equiv.Perm (Fin F.T.numVertices))
  (hσ : ∀ u v, u < v → {u, v} ∈ F.T.faces → σ u < σ v)

/-- The filling with the vertices renumbered by a permutation that keeps the order on the
edges. -/
def renumber : Filling W m₀ m₁ where
  T := F.T.reindex σ
  isOfClass := F.isOfClass.reindex σ
  sign s := F.sign (TriangulationB.reindexSimplexEquiv σ 3 s)
  isFundamentalCycle := by
    rw [TriangulationB.signedChain_reindex hσ]
    exact F.isFundamentalCycle
  ι₀ := F.T.reindexVertex σ ∘ F.ι₀
  ι₁ := F.T.reindexVertex σ ∘ F.ι₁
  injective₀ := (F.T.reindexVertex σ).injective.comp F.injective₀
  injective₁ := (F.T.reindexVertex σ).injective.comp F.injective₁
  lt₀ u v huv h := hσ _ _ (F.lt₀ u v huv h) (by simpa using F.mem₀ _ h)
  lt₁ u v huv h := hσ _ _ (F.lt₁ u v huv h) (by simpa using F.mem₁ _ h)
  mem₀ s hs := by
    rw [← Finset.image_image]
    exact (TriangulationB.image_mem_reindex_faces_iff _).2 (F.mem₀ s hs)
  mem₁ s hs := by
    rw [← Finset.image_image]
    exact (TriangulationB.image_mem_reindex_faces_iff _).2 (F.mem₁ s hs)
  apply₀ y y' h := F.apply₀ y (TriangulationB.reindexHomeomorph F.T.faces σ y') fun v => h v
  apply₁ y y' h := F.apply₁ y (TriangulationB.reindexHomeomorph F.T.faces σ y') fun v => h v
  path v := (F.path ((F.T.reindexVertex σ).symm v)).cast (congrArg W.charMap (by
    conv_lhs => rw [← (F.T.reindexVertex σ).apply_symm_apply v]
    exact vertex_eq_apply (f := ContinuousMap.id W.W) TriangulationB.reindex_apply
      (F.T.reindexVertex σ).injective _)) rfl
  path₀ v := by
    obtain ⟨h, hp⟩ := F.path₀ v
    exact ⟨h.trans (congrArg W.charMap (vertex_eq_apply (f := ContinuousMap.id W.W)
      TriangulationB.reindex_apply (F.T.reindexVertex σ).injective _).symm),
      homotopic_cast_cast F.path ((F.T.reindexVertex σ).symm_apply_apply (F.ι₀ v)) hp⟩
  path₁ v := by
    obtain ⟨h, hp⟩ := F.path₁ v
    exact ⟨h.trans (congrArg W.charMap (vertex_eq_apply (f := ContinuousMap.id W.W)
      TriangulationB.reindex_apply (F.T.reindexVertex σ).injective _).symm),
      homotopic_cast_cast F.path ((F.T.reindexVertex σ).symm_apply_apply (F.ι₁ v)) hp⟩

include hσ in
/-- Renumbering is an embedding of the ordered complexes. -/
theorem isOrdEmbedding_renumber :
    IsOrdEmbedding (F.T.reindexVertex σ : Fin F.T.numVertices → Fin (F.T.reindex σ).numVertices)
      F.T.complex.toPreAbstractSimplicialComplex
      (F.T.reindex σ).complex.toPreAbstractSimplicialComplex :=
  ⟨(F.T.reindexVertex σ).injective, hσ,
    fun s hs => (TriangulationB.image_mem_reindex_faces_iff s).2 hs⟩

/-- Renumbering keeps the degrees. -/
theorem deg_renumber (u v : Fin F.T.numVertices) (h : {u, v} ∈ F.T.faces) :
    (F.renumber σ hσ).deg φ (F.T.reindexVertex σ u) (F.T.reindexVertex σ v) = F.deg φ u v :=
  edgeDegree_map φ (f := ContinuousMap.id W.W) (F.T.reindexVertex σ).injective
    (F.isOrdEmbedding_renumber σ hσ).mem TriangulationB.reindex_apply
    W.charMap W.charMap (fun _ => rfl) F.path (F.renumber σ hσ).path (fun w =>
      ⟨congrArg W.charMap (vertex_eq_apply (f := ContinuousMap.id W.W)
        TriangulationB.reindex_apply (F.T.reindexVertex σ).injective w).symm,
      homotopic_cast_cast F.path ((F.T.reindexVertex σ).symm_apply_apply w) (hv := rfl)
        (ha := by
          rw [(F.T.reindexVertex σ).symm_apply_apply]
          exact congrArg W.charMap (vertex_eq_apply (f := ContinuousMap.id W.W)
            TriangulationB.reindex_apply (F.T.reindexVertex σ).injective w))
        (Path.Homotopic.refl _)⟩) h

/-- **Renumbering keeps the value.** -/
theorem value_renumber : (F.renumber σ hσ).value φ R = F.value φ R := by
  classical
  funext c₁ c₀
  refine congrArg₂ (· * ·) rfl ?_
  set F' := F.renumber σ hσ
  have hf := F.isOrdEmbedding_renumber σ hσ
  have hf' : ∀ s ∈ (F.T.reindex σ).faces, ∃ t ∈ F.T.faces, t.image (F.T.reindexVertex σ) = s :=
    fun _ => TriangulationB.exists_image_reindexVertex
  have hE : ∀ e, e ∈ Set.range (OrdEdge.push hf) := fun e => by
    obtain ⟨s, hs, h⟩ := hf' _ e.2.2
    exact hf.exists_push_edge e hs h
  have hT : ∀ t, t ∈ Set.range (OrdTriangle.push hf) := fun t => by
    obtain ⟨s, hs, h⟩ := hf' _ t.2.2.2
    exact hf.exists_push_triangle t hs h
  have hS : ∀ t, t ∈ Set.range (OrdTetrahedron.push hf) := fun t => by
    obtain ⟨s, hs, h⟩ := hf' _ t.2.2.2.2
    exact hf.exists_push_tetrahedron t hs h
  refine _root_.StateSum.positionalSum_eq_of_surjective_push hf hE hT hS
    (F.comp_mem_signedOrderings F' hf fun s s' hs => congrArg F.sign (Subtype.ext ?_))
    (fun e => funext fun j => ?_) fun t => funext fun j => ?_
  · show s'.1.map σ.symm.toEmbedding = s.1
    rw [hs]
    show (s.1.image σ).map σ.symm.toEmbedding = s.1
    simp [Finset.map_eq_image, Finset.image_image]
  · by_cases h₀ : e ∈ Set.range (OrdEdge.push F.isOrdEmbedding₀)
    · obtain ⟨a, rfl⟩ := h₀
      exact (F'.edgeWeight_ι₀ φ R c₀ c₁ a j).trans (F.edgeWeight_ι₀ φ R c₀ c₁ a j).symm
    · by_cases h₁ : e ∈ Set.range (OrdEdge.push F.isOrdEmbedding₁)
      · obtain ⟨a, rfl⟩ := h₁
        exact (F'.edgeWeight_ι₁ φ R c₀ c₁ a j).trans (F.edgeWeight_ι₁ φ R c₀ c₁ a j).symm
      · refine (F'.edgeWeight_of_notMem φ R c₀ c₁ (e.push hf) ?_ ?_ j).trans
          (Eq.trans ?_ (F.edgeWeight_of_notMem φ R c₀ c₁ e h₀ h₁ j).symm)
        · exact fun ⟨a, ha⟩ => h₀ ⟨a, OrdEdge.push_injective hf ha⟩
        · exact fun ⟨a, ha⟩ => h₁ ⟨a, OrdEdge.push_injective hf ha⟩
        · exact if_congr (Iff.of_eq (congrArg (j.1 = ·) (F.deg_renumber φ σ hσ _ _ e.2.2))) rfl rfl
  · by_cases h₀ : t ∈ Set.range (OrdTriangle.push F.isOrdEmbedding₀)
    · obtain ⟨a, rfl⟩ := h₀
      exact (F'.triangleWeight_ι₀ φ R c₀ c₁ a j).trans (F.triangleWeight_ι₀ φ R c₀ c₁ a j).symm
    · by_cases h₁ : t ∈ Set.range (OrdTriangle.push F.isOrdEmbedding₁)
      · obtain ⟨a, rfl⟩ := h₁
        exact (F'.triangleWeight_ι₁ φ R c₀ c₁ a j).trans (F.triangleWeight_ι₁ φ R c₀ c₁ a j).symm
      · refine (F'.triangleWeight_of_notMem φ R c₀ c₁ (t.push hf) ?_ ?_ j).trans
          (F.triangleWeight_of_notMem φ R c₀ c₁ t h₀ h₁ j).symm
        · exact fun ⟨a, ha⟩ => h₀ ⟨a, OrdTriangle.push_injective hf ha⟩
        · exact fun ⟨a, ha⟩ => h₁ ⟨a, OrdTriangle.push_injective hf ha⟩

/-- **An end put first in a given order.**  If every neighbour of the vertices `ι` outside them
lies above them, some renumbering that keeps the order on the edges puts them first, ordered as
the injective key `κ` orders them. -/
theorem exists_perm_first {N : ℕ} (ι : Fin N → Fin F.T.numVertices) (hι : Function.Injective ι)
    (κ : Fin N → ℕ) (hκ : Function.Injective κ)
    (hin : ∀ a b, ι a < ι b → {ι a, ι b} ∈ F.T.faces → κ a < κ b)
    (hout : ∀ a v, v ∉ Set.range ι → {ι a, v} ∈ F.T.faces → ι a < v) :
    ∃ σ : Equiv.Perm (Fin F.T.numVertices),
      (∀ u v, u < v → {u, v} ∈ F.T.faces → σ u < σ v) ∧
      (∀ a b, σ (ι a) < σ (ι b) ↔ κ a < κ b) ∧ (∀ a v, v ∉ Set.range ι → σ (ι a) < σ v) ∧
      ∀ u v, u ∉ Set.range ι → v ∉ Set.range ι → (σ u < σ v ↔ u < v) := by
  classical
  let key : Fin F.T.numVertices → ℕ ×ₗ ℕ := fun v =>
    if h : ∃ a, ι a = v then toLex (0, κ h.choose) else toLex (1, (v : ℕ))
  have hkι : ∀ a, key (ι a) = toLex (0, κ a) := fun a => by
    have h : ∃ b, ι b = ι a := ⟨a, rfl⟩
    simp only [key, dif_pos h, hι h.choose_spec]
  have hkv : ∀ v, v ∉ Set.range ι → key v = toLex (1, (v : ℕ)) := fun v hv => dif_neg hv
  have hkey : Function.Injective key := fun u v h => by
    by_cases hu : u ∈ Set.range ι <;> by_cases hv : v ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      rw [hkι, hkι] at h
      exact congrArg ι (hκ (congrArg Prod.snd (toLex.injective h)))
    · obtain ⟨a, rfl⟩ := hu
      rw [hkι, hkv v hv] at h
      exact absurd (congrArg Prod.fst (toLex.injective h)) Nat.zero_ne_one
    · obtain ⟨b, rfl⟩ := hv
      rw [hkι, hkv u hu] at h
      exact absurd (congrArg Prod.fst (toLex.injective h)) Nat.one_ne_zero
    · rw [hkv u hu, hkv v hv] at h
      exact Fin.ext (congrArg Prod.snd (toLex.injective h))
  let S : Finset (ℕ ×ₗ ℕ) := Finset.univ.image key
  let iso : Fin F.T.numVertices ≃o S :=
    S.orderIsoOfFin ((Finset.card_image_of_injective _ hkey).trans (Finset.card_fin _))
  let k' : Fin F.T.numVertices → Fin F.T.numVertices := fun v =>
    iso.symm ⟨key v, Finset.mem_image_of_mem key (Finset.mem_univ v)⟩
  have hk' : ∀ u v, k' u < k' v ↔ key u < key v := fun u v => iso.symm.lt_iff_lt
  let σ : Equiv.Perm (Fin F.T.numVertices) := Equiv.ofBijective k'
    (Finite.injective_iff_bijective.1 fun u v h =>
      hkey (congrArg Subtype.val (iso.symm.injective h)))
  refine ⟨σ, fun u v huv h => (hk' u v).2 ?_, fun a b => ?_, fun a v hv => (hk' _ _).2 ?_,
    fun u v hu hv => (hk' u v).trans ?_⟩
  · by_cases hu : u ∈ Set.range ι <;> by_cases hv : v ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      rw [hkι, hkι, Prod.Lex.toLex_lt_toLex]
      exact Or.inr ⟨rfl, hin a b huv h⟩
    · obtain ⟨a, rfl⟩ := hu
      rw [hkι, hkv v hv, Prod.Lex.toLex_lt_toLex]
      exact Or.inl one_pos
    · obtain ⟨b, rfl⟩ := hv
      exact absurd huv (hout b u hu (Finset.pair_comm u _ ▸ h)).le.not_gt
    · rw [hkv u hu, hkv v hv, Prod.Lex.toLex_lt_toLex]
      exact Or.inr ⟨rfl, huv⟩
  · refine (hk' _ _).trans ?_
    rw [hkι, hkι, Prod.Lex.toLex_lt_toLex]
    simp
  · rw [hkι, hkv v hv, Prod.Lex.toLex_lt_toLex]
    exact Or.inl one_pos
  · rw [hkv u hu, hkv v hv, Prod.Lex.toLex_lt_toLex]
    simp

end Filling

end HQFT.StateSum

end
