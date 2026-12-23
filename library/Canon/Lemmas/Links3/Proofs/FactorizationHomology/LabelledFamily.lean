import Canon.FactorizationHomology.Models.PushStrict
import Canon.HomologyTheories.Proofs.Model.Openness
import Canon.Lemmas.FactorizationHomology.Clopen
import Canon.Other.Proofs.HigherCategory.Manifold.Embedding

/-!
# Families of manifolds as labelled manifolds

The finitary manifolds of the proofs are the official ones. A finite family of manifolds is recorded
by its disjoint union, whose members are the labelled parts. So a continuous family of morphisms of
families, over a map of pointed finite sets, is the same as a continuous family of embeddings of the
labelled parts, which are open by invariance of domain.

## Main definitions

* `Published3.Links.ManifoldDiagram.ofFamily`: the labelled manifold of a family of manifolds.
* `Published3.Links.ManifoldDiagram.toFamily`: the embeddings of labelled parts of a simplex of
  morphisms of families.
* `Published3.Links.ManifoldDiagram.ofEmbeddings`: the simplex of morphisms of families of a family
  of embeddings.

## Main results

* `Published3.Links.ManifoldDiagram.isFinitaryManifold_iff`
* `Published3.Links.ManifoldDiagram.inl_toFamily`, `index_ofEmbeddings`, `ofEmbeddings_inl` and
  `eq_ofEmbeddings`: the two constructions undo each other.
-/

open CategoryTheory TopologicalSpace Topology Simplicial SimplicialCategory
open Canon (SegalGamma LabelledManifold EmbeddingFamily TopologicalSimplex)
open FactorizationHomology (MfldOp)
open FactorizationHomology.MfldOp.Fam (simplexMap)

noncomputable section

namespace Published3.Links.ManifoldDiagram

variable {n : ℕ}

/-- **Finitary manifolds.** A space is a finitary manifold in the sense of the proofs exactly when
it is one in the official sense. -/
theorem isFinitaryManifold_iff {M : Type} [TopologicalSpace M] :
    Canon.IsFinitaryManifold n M ↔ FactorizationHomology.IsFinitaryManifold n M := by
  constructor
  · rintro ⟨hT, ι, _, U, hU, h⟩
    let e := Fintype.equivFin ι
    refine ⟨hT, Fintype.card ι, fun i => U (e.symm i), ?_, fun s hs hne => ?_⟩
    · rw [← hU]
      exact e.symm.iSup_comp (g := U)
    · have hset : (⋂ i ∈ s, (U (e.symm i) : Set M)) =
          (((s.map e.symm.toEmbedding).inf U : Opens M) : Set M) := by
        simp
      rw [hset] at hne ⊢
      exact h _ (by simpa using hs) hne
  · rintro ⟨hT, m, U, hU, h⟩
    refine ⟨hT, Fin m, inferInstance, U, hU, fun s hs hne => ?_⟩
    have hset : ((s.inf U : Opens M) : Set M) = ⋂ i ∈ s, (U i : Set M) := by
      simp
    rw [hset] at hne ⊢
    exact h s hs hne

/-- The disjoint union of a finite family of manifolds, divided into the members, which are labelled
along a map of pointed finite sets. -/
def ofFamily (S : MfldOp.Fam.{0} n) {X : SegalGamma} (φ : SegalGamma.mk S.1 ⟶ X) :
    LabelledManifold n X where
  space := S.total
  finitary := isFinitaryManifold_iff.2
    (FactorizationHomology.isFinitaryManifold_sigma fun i => (S.2 i).2)
  label x := φ.toFun x.1
  label_locallyConstant := (IsLocallyConstant.iff_continuous (fun x : S.total => x.1)).2
    (continuous_sigma fun _ => continuous_const) |>.comp φ.toFun

variable {X : SegalGamma}

/-- The union of the labelled parts of a manifold is a finitary manifold. -/
theorem isFinitaryManifold_support (A : LabelledManifold n X) :
    FactorizationHomology.IsFinitaryManifold n A.support :=
  (isFinitaryManifold_iff.1 A.finitary).of_isClopen
    (A.label_locallyConstant.isClopen_fiber none).compl

variable {S T : MfldOp.Fam.{0} n}

/-- A morphism of families sends a point of a member to the member with the image index. -/
theorem exists_map_inl (f : S ⟶ T) {p : S.total} {j : Fin T.1} (h : f.1.1 p.1 = some j) :
    ∃ q : T.total, f.1.2 (Sum.inl p) = Sum.inl q ∧ q.1 = j := by
  have h' : T.indexPt (f.1.2 (Sum.inl p)) = some j := (f.2.1 (Sum.inl p)).trans h
  rcases hq : f.1.2 (Sum.inl p) with q | q
  · rw [hq] at h'
    exact ⟨q, rfl, Option.some.inj h'⟩
  · rw [hq] at h'
    exact absurd h' (Option.some_ne_none j).symm

/-- A morphism of families sends a member whose image index is the base point to the base point. -/
theorem map_inl_eq_inr (f : S ⟶ T) {p : S.total} (h : f.1.1 p.1 = none) :
    f.1.2 (Sum.inl p) = Sum.inr PUnit.unit := by
  have h' : T.indexPt (f.1.2 (Sum.inl p)) = none := (f.2.1 (Sum.inl p)).trans h
  rcases hq : f.1.2 (Sum.inl p) with q | q
  · rw [hq] at h'
    exact absurd h' (Option.some_ne_none q.1)
  · rfl

/-- A morphism of families sends the base point to the base point. -/
theorem map_inr (f : S ⟶ T) (p : PUnit) : f.1.2 (Sum.inr p) = Sum.inr PUnit.unit := by
  have h' : T.indexPt (f.1.2 (Sum.inr p)) = none := f.2.1 (Sum.inr p)
  rcases hq : f.1.2 (Sum.inr p) with q | q
  · rw [hq] at h'
    exact absurd h' (Option.some_ne_none q.1)
  · rfl

/-- A simplex of morphisms of families has continuous values at points. -/
theorem continuous_eval {d : SimplexCategoryᵒᵖ} (x : (sHom S T).obj d) :
    Continuous fun p : TopologicalSimplex d.unop.len × S.pointed => (simplexMap x p.1).1.2 p.2 :=
  have := MfldOp.Fam.locallyCompactSpace_pointed S
  (ContinuousMap.uncurry ⟨fun t => (simplexMap x t).1.2,
    (MfldOp.Fam.continuous_hom_map S T).comp (simplexMap x).continuous⟩).continuous

variable {φ : SegalGamma.mk S.1 ⟶ X} {ψ : SegalGamma.mk T.1 ⟶ X}

/-- A point with a label is not sent to the base point, and its image has the same label. -/
theorem exists_eval {f : S ⟶ T} (h : ∀ i, (f.1.1 i).bind ψ.toFun = φ.toFun i) {p : S.total}
    (hp : φ.toFun p.1 ≠ none) :
    ∃ q : T.total, f.1.2 (Sum.inl p) = Sum.inl q ∧ ψ.toFun q.1 = φ.toFun p.1 := by
  rcases hj : f.1.1 p.1 with _ | j
  · have h' := h p.1
    rw [hj] at h'
    exact absurd h'.symm hp
  · obtain ⟨q, hq, rfl⟩ := exists_map_inl f hj
    refine ⟨q, hq, ?_⟩
    rw [← h p.1, hj]
    rfl

section ToFamily

variable {d : SimplexCategoryᵒᵖ} (x : (sHom S T).obj d)
  (h : ∀ t i, ((simplexMap x t).1.1 i).bind ψ.toFun = φ.toFun i)

include h in
/-- The image of a labelled point is no base point. -/
theorem isLeft_eval (t : TopologicalSimplex d.unop.len) (p : (ofFamily S φ).support) :
    ((simplexMap x t).1.2 (Sum.inl p.1)).isLeft := by
  obtain ⟨q, hq, -⟩ := exists_eval (h t) p.2
  rw [hq]
  rfl

/-- The image of a labelled point has its label. -/
theorem label_eval (t : TopologicalSimplex d.unop.len) (p : (ofFamily S φ).support) :
    ψ.toFun (((simplexMap x t).1.2 (Sum.inl p.1)).getLeft (isLeft_eval x h t p)).1 =
      φ.toFun p.1.1 := by
  obtain ⟨q, hq, hq'⟩ := exists_eval (h t) p.2
  simpa only [hq, Sum.getLeft_inl] using hq'

/-- The family of maps of the labelled parts given by a simplex of morphisms of families whose
index maps keep the labels. -/
def evalMap :
    C(TopologicalSimplex d.unop.len × (ofFamily S φ).support, (ofFamily T ψ).support) where
  toFun p := ⟨((simplexMap x p.1).1.2 (Sum.inl p.2.1)).getLeft (isLeft_eval x h p.1 p.2),
    fun h' => p.2.2 ((label_eval x h p.1 p.2).symm.trans h')⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (IsEmbedding.inl : IsEmbedding (Sum.inl : T.total → T.pointed)).continuous_iff.2 ?_
    have hv : Continuous fun p : (ofFamily S φ).support => (Sum.inl p.1 : S.pointed) :=
      continuous_inl.comp continuous_subtype_val
    exact ((continuous_eval x).comp (continuous_fst.prodMk (hv.comp continuous_snd))).congr
      fun p => (Sum.inl_getLeft _ (isLeft_eval x h p.1 p.2)).symm

/-- The maps of the labelled parts are the given maps. -/
theorem inl_evalMap (t : TopologicalSimplex d.unop.len) (p : (ofFamily S φ).support) :
    (Sum.inl (evalMap x h (t, p)).1 : T.pointed) = (simplexMap x t).1.2 (Sum.inl p.1) :=
  Sum.inl_getLeft _ (isLeft_eval x h t p)

/-- The embeddings of the labelled parts given by a simplex of morphisms of families whose index
maps keep the labels. -/
def toFamily : EmbeddingFamily (ofFamily S φ) (ofFamily T ψ) d.unop.len where
  toFun := evalMap x h
  isOpenEmbedding t := by
    refine HomologyTheories.isOpenEmbedding_of_injective (n := n) (isFinitaryManifold_support _)
      (isFinitaryManifold_support _)
      ((evalMap x h).continuous.comp (Continuous.prodMk_right t)) fun p q hpq => ?_
    have hpq' := congrArg (fun r : (ofFamily T ψ).support => (Sum.inl r.1 : T.pointed)) hpq
    simp only [inl_evalMap] at hpq'
    have hmem : ∀ p : (ofFamily S φ).support, (Sum.inl p.1 : S.pointed) ∈
        (simplexMap x t).1.2 ⁻¹' Set.range (Sum.inl : T.total → T.pointed) := fun p =>
      ⟨_, inl_evalMap x h t p⟩
    have := @(simplexMap x t).2.2.injective ⟨_, hmem p⟩ ⟨_, hmem q⟩ (Subtype.ext hpq')
    exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val this))
  label_eq := label_eval x h

/-- The embeddings of the labelled parts are the given maps. -/
theorem inl_toFamily (t : TopologicalSimplex d.unop.len) (p : (ofFamily S φ).support) :
    (Sum.inl ((toFamily x h).toFun (t, p)).1 : T.pointed) = (simplexMap x t).1.2 (Sum.inl p.1) :=
  inl_evalMap x h t p

end ToFamily

section Extend

variable {β : SegalGamma.mk S.1 ⟶ SegalGamma.mk T.1} {ι : SegalGamma.mk T.1 ⟶ SegalGamma.mk T.1}
  {l : ℕ} (F : EmbeddingFamily (ofFamily S β) (ofFamily T ι) l)

open Classical in
/-- The map of pointed disjoint unions that extends an embedding of labelled parts by the base
point. -/
def extend (t : TopologicalSimplex l) : S.pointed → T.pointed :=
  Sum.elim (fun p => if h : β.toFun p.1 = none then Sum.inr PUnit.unit else
    Sum.inl (F.toFun (t, ⟨p, h⟩)).1) fun _ => Sum.inr PUnit.unit

/-- The extended map on the labelled parts. -/
theorem extend_inl_of_ne (t : TopologicalSimplex l) (p : (ofFamily S β).support) :
    extend F t (Sum.inl p.1) = Sum.inl (F.toFun (t, p)).1 :=
  dif_neg p.2

/-- The extended map sends the part at the base point to the base point. -/
theorem extend_inl_of_eq (t : TopologicalSimplex l) {p : S.total} (h : β.toFun p.1 = none) :
    extend F t (Sum.inl p) = Sum.inr PUnit.unit :=
  dif_pos h

/-- The extended map depends continuously on the parameter and the point. -/
theorem continuous_extend :
    Continuous fun p : TopologicalSimplex l × S.pointed => extend F p.1 p.2 := by
  refine ProdSumDom.continuous_prod_sum (ProdSumDom.continuous_prod_sigma fun i => ?_)
    continuous_const
  by_cases h : β.toFun i = none
  · exact continuous_const.congr fun p => (extend_inl_of_eq F p.1 (p := ⟨i, p.2⟩) h).symm
  · have hi : Continuous fun y : S.2 i => (⟨⟨i, y⟩, h⟩ : (ofFamily S β).support) :=
      IsInducing.subtypeVal.continuous_iff.2 (continuous_sigmaMk (σ := fun i => S.2 i))
    exact (continuous_inl.comp (continuous_subtype_val.comp
      (F.toFun.continuous.comp (continuous_fst.prodMk (hi.comp continuous_snd))))).congr
        fun p => (extend_inl_of_ne F p.1 ⟨⟨i, p.2⟩, h⟩).symm

/-- The extended map is an embedding away from the base point. -/
theorem isEmbedding_extend (t : TopologicalSimplex l) :
    IsEmbedding ((Set.range (Sum.inl : T.total → T.pointed)).restrictPreimage (extend F t)) := by
  have hp : ∀ a : extend F t ⁻¹' Set.range (Sum.inl : T.total → T.pointed),
      ∃ p : (ofFamily S β).support, Sum.inl p.1 = a.1 := by
    rintro ⟨p | p, q, hq⟩
    · by_cases h : β.toFun p.1 = none
      · rw [extend_inl_of_eq F t h] at hq
        exact absurd hq Sum.inl_ne_inr
      · exact ⟨⟨p, h⟩, rfl⟩
    · exact absurd hq Sum.inl_ne_inr
  choose k hk using hp
  have hinl : IsEmbedding fun p : (ofFamily S β).support => (Sum.inl p.1 : S.pointed) :=
    IsEmbedding.inl.comp IsEmbedding.subtypeVal
  have hk' : IsEmbedding k := by
    refine IsEmbedding.of_comp (hinl.continuous_iff.2 ?_) hinl.continuous ?_
    · exact continuous_subtype_val.congr fun a => (hk a).symm
    · exact (funext hk : (fun p : (ofFamily S β).support => (Sum.inl p.1 : S.pointed)) ∘ k =
        Subtype.val) ▸ IsEmbedding.subtypeVal
  have hT : IsEmbedding fun q : (ofFamily T ι).support => (Sum.inl q.1 : T.pointed) :=
    IsEmbedding.inl.comp IsEmbedding.subtypeVal
  refine IsEmbedding.of_comp
    ((continuous_extend F).comp (Continuous.prodMk_right t)).restrictPreimage
    continuous_subtype_val ?_
  refine (congrArg IsEmbedding (funext fun a => ?_)).mp
    (hT.comp ((F.isOpenEmbedding t).isEmbedding.comp hk'))
  exact (extend_inl_of_ne F t (k a)).symm.trans (congrArg (extend F t) (hk a))

variable (hι : ι = 𝟙 (SegalGamma.mk T.1))

include hι in
/-- The extended map lies over the map of pointed finite sets. -/
theorem indexPt_extend (t : TopologicalSimplex l) (p : S.pointed) :
    T.indexPt (extend F t p) = (S.indexPt p).bind β.toFun := by
  subst hι
  rcases p with p | p
  · by_cases h : β.toFun p.1 = none
    · rw [extend_inl_of_eq F t h]
      exact h.symm
    · exact (congrArg T.indexPt (extend_inl_of_ne F t ⟨p, h⟩)).trans (F.label_eq t ⟨p, h⟩)
  · rfl

/-- The continuous family of morphisms of families, over a map of pointed finite sets, given by a
family of embeddings of the labelled parts. -/
def extendHom : C(TopologicalSimplex l, S ⟶ T) :=
  ⟨fun t => ⟨(β.toFun, ⟨extend F t, (continuous_extend F).comp (Continuous.prodMk_right t)⟩),
    indexPt_extend F hι t, isEmbedding_extend F t⟩,
    MfldOp.Fam.continuous_hom_of
      (ContinuousMap.curry ⟨_, continuous_extend F⟩).continuous (IsLocallyConstant.const _)⟩

end Extend

section OfEmbeddings

variable {β : SegalGamma.mk S.1 ⟶ SegalGamma.mk T.1} {ι : SegalGamma.mk T.1 ⟶ SegalGamma.mk T.1}
  (hι : ι = 𝟙 (SegalGamma.mk T.1)) {d : SimplexCategoryᵒᵖ}
  (F : EmbeddingFamily (ofFamily S β) (ofFamily T ι) d.unop.len)

/-- The simplex of morphisms of families, over a map of pointed finite sets, given by a family of
embeddings of the labelled parts. -/
def ofEmbeddings : (sHom S T).obj d :=
  (TopCat.toSSetObjEquiv (TopCat.of (S ⟶ T)) d).symm (extendHom F hι)

/-- The morphisms of the simplex are the extended maps. -/
theorem simplexMap_ofEmbeddings (t : TopologicalSimplex d.unop.len) :
    simplexMap (ofEmbeddings hι F) t = extendHom F hι t :=
  congrArg (fun g : C(TopologicalSimplex d.unop.len, S ⟶ T) => g t)
    (Equiv.apply_symm_apply (TopCat.toSSetObjEquiv (TopCat.of (S ⟶ T)) d) (extendHom F hι))

/-- The index maps of the simplex are the given map of pointed finite sets. -/
theorem index_ofEmbeddings (t : TopologicalSimplex d.unop.len) :
    (simplexMap (ofEmbeddings hι F) t).1.1 = β.toFun :=
  congrArg (fun f : S ⟶ T => f.1.1) (simplexMap_ofEmbeddings hι F t)

/-- The morphisms of the simplex are the given embeddings on the labelled parts. -/
theorem ofEmbeddings_inl (t : TopologicalSimplex d.unop.len) (p : (ofFamily S β).support) :
    (simplexMap (ofEmbeddings hι F) t).1.2 (Sum.inl p.1) = Sum.inl (F.toFun (t, p)).1 :=
  (congrArg (fun f : S ⟶ T => f.1.2 (Sum.inl p.1)) (simplexMap_ofEmbeddings hι F t)).trans
    (extend_inl_of_ne F t p)

/-- A simplex of morphisms of families is determined by its index map and its embeddings of the
labelled parts. -/
theorem eq_ofEmbeddings (x : (sHom S T).obj d) (h₁ : ∀ t, (simplexMap x t).1.1 = β.toFun)
    (h₂ : ∀ t (p : (ofFamily S β).support),
      (simplexMap x t).1.2 (Sum.inl p.1) = Sum.inl (F.toFun (t, p)).1) : x = ofEmbeddings hι F := by
  refine MfldOp.Fam.simplexMap_injective (ContinuousMap.ext fun t => ?_)
  rw [simplexMap_ofEmbeddings]
  refine Subtype.ext (Prod.ext (h₁ t) (ContinuousMap.ext fun p => ?_))
  rcases p with p | p
  · by_cases h : β.toFun p.1 = none
    · exact (map_inl_eq_inr _ ((congrFun (h₁ t) p.1).trans h)).trans (extend_inl_of_eq F t h).symm
    · exact (h₂ t ⟨p, h⟩).trans (extend_inl_of_ne F t ⟨p, h⟩).symm
  · exact map_inr _ p

end OfEmbeddings

section Sigma

variable {l : ℕ} {φ' : SegalGamma.mk S.1 ⟶ X} {ψ' : SegalGamma.mk T.1 ⟶ X}

/-- Two families of embeddings with the same values are equal. -/
theorem embeddingFamily_ext {F G : EmbeddingFamily (ofFamily S φ) (ofFamily T ψ) l}
    (h : ∀ t p, (Sum.inl (F.toFun (t, p)).1 : T.pointed) = Sum.inl (G.toFun (t, p)).1) : F = G :=
  EmbeddingFamily.ext (ContinuousMap.ext fun p =>
    Subtype.ext (Sum.inl_injective (h p.1 p.2)))

/-- Two families of embeddings with the same values between manifolds with the same labels are
equal, with their source and target. -/
theorem sigma_ext (hφ : φ = φ') (hψ : ψ = ψ')
    (F : EmbeddingFamily (ofFamily S φ) (ofFamily T ψ) l)
    (F' : EmbeddingFamily (ofFamily S φ') (ofFamily T ψ') l)
    (h : ∀ t (p : S.total) (hp : φ.toFun p.1 ≠ none) (hp' : φ'.toFun p.1 ≠ none),
      (Sum.inl (F.toFun (t, ⟨p, hp⟩)).1 : T.pointed) = Sum.inl (F'.toFun (t, ⟨p, hp'⟩)).1) :
    (⟨ofFamily S φ, ofFamily T ψ, F⟩ : Σ A B : LabelledManifold n X, EmbeddingFamily A B l) =
      ⟨ofFamily S φ', ofFamily T ψ', F'⟩ := by
  subst hφ hψ
  rw [embeddingFamily_ext fun t p => h t p.1 p.2 p.2]

/-- Families of embeddings that are equal, with their source and target, between manifolds with the
same labels have the same values. -/
theorem eval_eq_of_sigma_eq (hφ : φ = φ') (hψ : ψ = ψ')
    {F : EmbeddingFamily (ofFamily S φ) (ofFamily T ψ) l}
    {F' : EmbeddingFamily (ofFamily S φ') (ofFamily T ψ') l}
    (h : (⟨ofFamily S φ, ofFamily T ψ, F⟩ : Σ A B : LabelledManifold n X, EmbeddingFamily A B l) =
      ⟨ofFamily S φ', ofFamily T ψ', F'⟩) (t) {p : S.total} (hp : φ.toFun p.1 ≠ none)
    (hp' : φ'.toFun p.1 ≠ none) :
    (F.toFun (t, ⟨p, hp⟩)).1 = (F'.toFun (t, ⟨p, hp'⟩)).1 := by
  subst hφ hψ
  obtain rfl : F = F' := by
    simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using h
  rfl

end Sigma

end Published3.Links.ManifoldDiagram
