import Canon.Lemmas.Links3.Proofs.FactorizationHomology.ManifoldDiagram

/-!
# The labelled parts of a manifold

The proofs write a finite family of manifolds as one manifold with labelled parts. Up to equivalence
these are the objects of the official category of families of manifolds, and the spaces of
embeddings are the products over the labels of the official spaces of embeddings of the parts.

## Main definitions

* `Published3.Links.ManifoldDiagram.embeddingsHomeomorph`: embeddings that preserve the labels are
  families of embeddings of the parts.

## Main results

* `Published3.Links.ManifoldDiagram.labelledManifold_agreement`
* `Published3.Links.ManifoldDiagram.embeddingFamily_agreement`
* `Published3.Links.ManifoldDiagram.embeddingSpace_agreement`
-/

open CategoryTheory TopologicalSpace Topology Simplicial SSet Opposite
open Canon (SegalGamma LabelledManifold EmbeddingFamily TopologicalSimplex manifoldDiagram)
open FactorizationHomology (MfldOp Emb)
open InfinityCat (IsInvertibleEdge)

noncomputable section

namespace Published3.Links.ManifoldDiagram

variable {n : ℕ} {X : SegalGamma}

/-- The inclusion of a labelled part in the union of the labelled parts. -/
def ofPart (A : LabelledManifold n X) (k : Fin X.card) : C((parts A).2 k, A.support) where
  toFun x := ⟨x.1, fun h => Option.some_ne_none k (x.2.symm.trans h)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The inclusion of a labelled part is an embedding. -/
theorem isEmbedding_ofPart (A : LabelledManifold n X) (k : Fin X.card) :
    IsEmbedding (ofPart A k) :=
  .of_comp (ofPart A k).continuous continuous_subtype_val IsEmbedding.subtypeVal

/-- The union of the labelled parts is their disjoint union. -/
def totalHomeomorph (A : LabelledManifold n X) : (parts A).total ≃ₜ A.support :=
  (HomologyTheories.isOpenEmbedding_of_injective (n := n) (f := fun x => ofPart A x.1 x.2)
    (FactorizationHomology.isFinitaryManifold_sigma fun k => ((parts A).2 k).2)
    (isFinitaryManifold_support A) (continuous_sigma fun k => (ofPart A k).continuous)
    (by
      rintro ⟨k, x, hx⟩ ⟨k', x', hx'⟩ h
      obtain rfl : x = x' := congrArg Subtype.val h
      obtain rfl : k = k' := Option.some.inj (hx.symm.trans hx')
      rfl)).toHomeomorphOfSurjective fun x => by
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 x.2
    exact ⟨⟨k, x.1, hk⟩, rfl⟩

variable (A B : LabelledManifold n X)

/-- The official spaces of embeddings of the parts with the same labels. -/
abbrev PartEmbeddings : Type :=
  ∀ k, Emb ((parts A).2 k) ((parts B).2 k)

variable {A B}

/-- An embedding that preserves the labels restricts to embeddings of the parts. -/
def restrictParts (f : Embeddings A B) : PartEmbeddings A B := fun k =>
  ⟨⟨fun x => ⟨(f.1 (ofPart A k x)).1, (f.2.2 _).trans x.2⟩,
      (continuous_subtype_val.comp (f.1.continuous.comp (ofPart A k).continuous)).subtype_mk _⟩,
    .of_comp ((continuous_subtype_val.comp
        (f.1.continuous.comp (ofPart A k).continuous)).subtype_mk _) (ofPart B k).continuous
      (f.2.1.isEmbedding.comp (isEmbedding_ofPart A k))⟩

/-- The map of labelled points given by embeddings of the parts. -/
def glueMap (g : PartEmbeddings A B) (x : A.support) : B.support :=
  totalHomeomorph B (Sigma.map id (fun k => g k) ((totalHomeomorph A).symm x))

/-- The map of labelled points on a part. -/
theorem glueMap_ofPart (g : PartEmbeddings A B) (k : Fin X.card) (x : (parts A).2 k) :
    glueMap g (ofPart A k x) = ofPart B k (g k x) :=
  congrArg (fun z => totalHomeomorph B (Sigma.map id (fun k => g k) z))
    ((totalHomeomorph A).symm_apply_apply ⟨k, x⟩)

/-- Every labelled point lies in a part. -/
theorem exists_ofPart (x : A.support) : ∃ k y, ofPart A k y = x :=
  let ⟨⟨k, y⟩, h⟩ := (totalHomeomorph A).surjective x
  ⟨k, y, h⟩

/-- The map of labelled points depends continuously on the embeddings. -/
theorem continuous_glueMap :
    Continuous fun p : PartEmbeddings A B × A.support => glueMap p.1 p.2 := by
  have h : Continuous fun p : PartEmbeddings A B × (parts A).total =>
      totalHomeomorph B (Sigma.map id (fun k => p.1 k) p.2) := by
    refine ProdSumDom.continuous_prod_sigma fun k => ?_
    have := ((parts A).2 k).2.locallyCompactSpace
    have h₁ : Continuous fun p : PartEmbeddings A B × (parts A).2 k => (p.1 k).1 :=
      continuous_induced_dom.comp ((continuous_apply k).comp continuous_fst)
    exact (ofPart B k).continuous.comp (h₁.eval continuous_snd)
  exact h.comp (continuous_fst.prodMk ((totalHomeomorph A).symm.continuous.comp continuous_snd))

/-- Embeddings of the parts give an embedding that preserves the labels. -/
def glueParts (g : PartEmbeddings A B) : Embeddings A B :=
  have hg : Continuous (glueMap g) :=
    (continuous_glueMap (A := A) (B := B)).comp (f := fun x => (g, x)) (Continuous.prodMk_right g)
  ⟨⟨glueMap g, hg⟩, HomologyTheories.isOpenEmbedding_of_injective (n := n)
      (isFinitaryManifold_support _) (isFinitaryManifold_support _) hg
      ((totalHomeomorph B).injective.comp ((Function.injective_id.sigma_map
        fun k => (g k).2.injective).comp (totalHomeomorph A).symm.injective)), fun x => by
    obtain ⟨k, y, rfl⟩ := exists_ofPart x
    exact (congrArg (fun z : B.support => B.label z.1) (glueMap_ofPart g k y)).trans
      ((g k y).2.trans y.2.symm)⟩

/-- The space of embeddings that preserve the labels is the product over the labels of the official
spaces of embeddings of the parts. -/
def embeddingsHomeomorph (A B : LabelledManifold n X) : Embeddings A B ≃ₜ PartEmbeddings A B where
  toFun := restrictParts
  invFun := glueParts
  left_inv f := Subtype.ext (ContinuousMap.ext fun x => by
    obtain ⟨k, y, rfl⟩ := exists_ofPart x
    exact glueMap_ofPart (restrictParts f) k y)
  right_inv g := funext fun k => DFunLike.ext _ _ fun x =>
    (isEmbedding_ofPart B k).injective (glueMap_ofPart g k x)
  continuous_toFun := by
    have := (isFinitaryManifold_support A).locallyCompactSpace
    refine continuous_pi fun k => continuous_induced_rng.2
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    refine (isEmbedding_ofPart B k).continuous_iff.2 ?_
    have h : Continuous fun p : Embeddings A B × (parts A).2 k => p.1.1 :=
      continuous_subtype_val.comp continuous_fst
    exact h.eval ((ofPart A k).continuous.comp continuous_snd)
  continuous_invFun :=
    (ContinuousMap.continuous_of_continuous_uncurry _ continuous_glueMap).subtype_mk _

/-- Continuous families of embeddings that preserve the labels are continuous families of
embeddings of the parts. -/
def embeddingFamilyEquiv (A B : LabelledManifold n X) (l : ℕ) :
    EmbeddingFamily A B l ≃ C(TopologicalSimplex l, PartEmbeddings A B) :=
  (familyEquiv A B l).symm.trans
    ((Homeomorph.refl (TopologicalSimplex l)).arrowCongr (embeddingsHomeomorph A B)).toEquiv

/-- **Families of embeddings.** A family of embeddings between labelled manifolds consists of a
continuous family in the official space of embeddings for every pair of parts with the same
label. -/
theorem embeddingFamily_agreement (A B : LabelledManifold n X) (l : ℕ) :
    ∃ e : EmbeddingFamily A B l ≃
        C(TopologicalSimplex l, ∀ k, Emb ((parts A).2 k) ((parts B).2 k)),
      ∀ F t k x, ofPart B k (e F t k x) = F.toFun (t, ofPart A k x) :=
  ⟨embeddingFamilyEquiv A B l, fun _ _ _ _ => rfl⟩

/-- **Spaces of embeddings.** The space of embeddings between labelled manifolds is the singular
simplicial set of the product of the official spaces of embeddings of the parts with the same
label. -/
theorem embeddingSpace_agreement (A B : LabelledManifold n X) :
    ∃ e : Canon.embeddingSpace A B ≅
        TopCat.toSSet.obj (TopCat.of (∀ k, Emb ((parts A).2 k) ((parts B).2 k))),
      ∀ (d : SimplexCategoryᵒᵖ) (F : EmbeddingFamily A B d.unop.len) (t k x),
        ofPart B k (TopCat.toSSetObjEquiv _ d (e.hom.app d F) t k x) =
          F.toFun (t, ofPart A k x) :=
  ⟨NatIso.ofComponents (fun d => ((embeddingFamilyEquiv A B d.unop.len).trans
    (TopCat.toSSetObjEquiv (TopCat.of (PartEmbeddings A B)) d).symm).toIso) fun _ => rfl,
    fun _ _ _ _ _ => rfl⟩

/-- **Labelled manifolds.** Under the equivalence of the official category of manifolds with the
relative nerve of the diagram of labelled manifolds, a family of manifolds goes to its disjoint
union with the members as labelled parts. Every labelled manifold is equivalent to the image of the
family of its parts. -/
theorem labelledManifold_agreement :
    (∀ S : (MfldOp.{0} n) _⦋0⦌, (toRelative n).app (op ⦋0⦌) S =
      (Canon.RelativeNerve.fibreIncl (manifoldDiagram n)
        (SegalGamma.mk (MfldOp.family S).1)).app (op ⦋0⦌)
          (labelledVertex (ofFamily (MfldOp.family S) (𝟙 _)))) ∧
      ∀ A : LabelledManifold n X, ∃ S : (MfldOp.{0} n) _⦋0⦌, MfldOp.family S = parts A ∧
        ∃ e : Edge ((toRelative n).app (op ⦋0⦌) S)
          ((Canon.RelativeNerve.fibreIncl (manifoldDiagram n) X).app (op ⦋0⦌)
            (labelledVertex A)), IsInvertibleEdge e :=
  ⟨fun S => (congrArg relativeSimplex (CoherentNerve.eq_ofNerve_zero S)).trans
      (relativeSimplex_familyVertex (MfldOp.family S)),
    fun A => ⟨familyVertex (parts A), rfl, exists_isInvertibleEdge_parts A⟩⟩

end Published3.Links.ManifoldDiagram
