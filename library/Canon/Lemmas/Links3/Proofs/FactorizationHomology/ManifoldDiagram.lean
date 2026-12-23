import Canon.FactorizationHomology.Models.MappingSpaces
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration
import Canon.Lemmas.Links3.Proofs.FactorizationHomology.RelativeLift
import Canon.Lemmas.Links3.Proofs.InfinityCat.UniqueSimplices
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.Edge
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.IsoInvariance

/-!
# Two forms of the category of manifolds and embeddings

The official symmetric monoidal category of manifolds has finite families of manifolds as objects.
The proofs use a diagram over finite pointed sets whose values are categories of manifolds with
labelled parts. The relative nerve of this diagram is equivalent to the official category.

## Main results

* `Published3.Links.ManifoldDiagram.manifoldDiagram_agree`
-/

open CategoryTheory TopologicalSpace Topology Simplicial SimplicialCategory SSet Opposite
open Canon (SegalGamma LabelledManifold EmbeddingFamily TopologicalSimplex manifoldDiagram)
open FactorizationHomology (MfldOp)
open InfinityCat (IsInvertibleEdge)

noncomputable section

namespace Published3.Links.ManifoldDiagram

variable {n : ℕ} {X : SegalGamma}

section Kan

/-- The space of open embeddings of the labelled parts which preserve the labels, with the
compact-open topology. -/
abbrev Embeddings (A B : LabelledManifold n X) : Type :=
  {f : C(A.support, B.support) // IsOpenEmbedding f ∧ ∀ x, B.label (f x).1 = A.label x.1}

/-- The simplices of the space of embeddings are the continuous families of embeddings. -/
def familyEquiv (A B : LabelledManifold n X) (l : ℕ) :
    C(TopologicalSimplex l, Embeddings A B) ≃ EmbeddingFamily A B l where
  toFun g :=
    have := (isFinitaryManifold_support A).locallyCompactSpace
    { toFun := ContinuousMap.uncurry ⟨fun s => (g s).1, continuous_subtype_val.comp g.continuous⟩
      isOpenEmbedding := fun s => (g s).2.1
      label_eq := fun s x => (g s).2.2 x }
  invFun F := ⟨fun s => ⟨F.toFun.curry s, F.isOpenEmbedding s, F.label_eq s⟩,
    F.toFun.curry.continuous.subtype_mk _⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The simplicial set of families of embeddings is that of a space, so it is a Kan complex. -/
instance kanComplex_embeddingSpace (A B : LabelledManifold n X) :
    KanComplex (Canon.embeddingSpace A B) := by
  let e : TopCat.toSSet.obj (TopCat.of (Embeddings A B)) ≅ Canon.embeddingSpace A B :=
    NatIso.ofComponents (fun d =>
      ((TopCat.toSSetObjEquiv (TopCat.of (Embeddings A B)) d).trans
        (familyEquiv A B d.unop.len)).toIso) fun θ => rfl
  exact Canon.kanComplex_of_iso e

/-- The mapping objects of the category of labelled manifolds are Kan complexes. -/
instance kanComplex_sHom (A B : ForgetEnrichment SSet.{0} (LabelledManifold n X)) :
    KanComplex (sHom A B) :=
  kanComplex_embeddingSpace (ForgetEnrichment.to SSet.{0} A) (ForgetEnrichment.to SSet.{0} B)

/-- The values of the diagram of labelled manifolds are quasicategories. -/
instance quasicategory_manifoldDiagram : Quasicategory ((manifoldDiagram n).obj X) :=
  inferInstanceAs (Quasicategory
    (SimplicialNerve (ForgetEnrichment SSet.{0} (LabelledManifold n X))))

/-- The relative nerve of the diagram of labelled manifolds is a quasicategory. -/
instance quasicategory_relativeNerve : Quasicategory (Canon.relativeNerve (manifoldDiagram n)) :=
  Canon.RelativeNerve.quasicategory_relativeNerve _ fun _ => inferInstance

end Kan

section Parts

/-- The family of the labelled parts of a manifold. -/
def parts (A : LabelledManifold n X) : MfldOp.Fam.{0} n :=
  ⟨X.card, fun k => ⟨TopCat.of {x : A.space // A.label x = some k},
    (isFinitaryManifold_iff.1 A.finitary).of_isClopen
      (A.label_locallyConstant.isClopen_fiber (some k))⟩⟩

/-- A point of a labelled part as a point of the manifold. -/
def partsMap (A : LabelledManifold n X) (p : (ofFamily (parts A) (𝟙 X)).support) : A.support :=
  ⟨p.1.2.1, fun h => Option.some_ne_none _ (p.1.2.2.symm.trans h)⟩

/-- A point of a labelled part has the label of the part. -/
theorem label_partsMap (A : LabelledManifold n X) (p : (ofFamily (parts A) (𝟙 X)).support) :
    A.label (partsMap A p).1 = (ofFamily (parts A) (𝟙 X)).label p.1 :=
  p.1.2.2

/-- The map from the disjoint union of the labelled parts is continuous. -/
theorem continuous_partsMap (A : LabelledManifold n X) : Continuous (partsMap A) :=
  ((continuous_sigma fun _ => continuous_subtype_val :
    Continuous fun q : (parts A).total => q.2.1).comp continuous_subtype_val).subtype_mk _

/-- Every labelled point lies in one labelled part. -/
theorem bijective_partsMap (A : LabelledManifold n X) : Function.Bijective (partsMap A) := by
  constructor
  · rintro ⟨⟨k, x, hx⟩, hp⟩ ⟨⟨k', x', hx'⟩, hp'⟩ h
    obtain rfl : x = x' := congrArg Subtype.val h
    obtain rfl : k = k' := Option.some.inj (hx.symm.trans hx')
    rfl
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hx
    exact ⟨⟨⟨k, x, hk⟩, Option.some_ne_none k⟩, rfl⟩

/-- The labelled points are the disjoint union of the labelled parts. -/
def partsHomeomorph (A : LabelledManifold n X) :
    (ofFamily (parts A) (𝟙 X)).support ≃ₜ A.support :=
  (HomologyTheories.isOpenEmbedding_of_injective (n := n) (isFinitaryManifold_support _)
    (isFinitaryManifold_support _) (continuous_partsMap A)
      (bijective_partsMap A).1).toHomeomorphOfSurjective (bijective_partsMap A).2

end Parts

section Vertices

variable {A B : LabelledManifold n X}

/-- The morphism of labelled manifolds given by an open embedding that preserves the labels. -/
def homOfFamily (F : EmbeddingFamily A B 0) :
    ForgetEnrichment.of SSet.{0} A ⟶ ForgetEnrichment.of SSet.{0} B :=
  (homEquiv' (ForgetEnrichment.of SSet.{0} A) (ForgetEnrichment.of SSet.{0} B)).symm
    (show (Canon.embeddingSpace A B) _⦋0⦌ from F)

/-- Embeddings that are inverse to each other give inverse morphisms. -/
theorem homOfFamily_comp (F : EmbeddingFamily A B 0) (G : EmbeddingFamily B A 0)
    (h : F.comp G = EmbeddingFamily.id A 0) : homOfFamily F ≫ homOfFamily G = 𝟙 _ := by
  let A' := ForgetEnrichment.of SSet.{0} A
  let B' := ForgetEnrichment.of SSet.{0} B
  refine (homEquiv' _ _).injective ((CoherentNerve.homEquiv'_comp _ _).trans
    (Eq.trans ?_ (CoherentNerve.homEquiv'_id _).symm))
  exact (congrArg₂ EmbeddingFamily.comp ((homEquiv' A' B').apply_symm_apply F)
    ((homEquiv' B' A').apply_symm_apply G)).trans h

/-- Labelled manifolds with homeomorphic labelled parts are isomorphic. -/
def isoOfHomeomorph (e : A.support ≃ₜ B.support) (he : ∀ x, B.label (e x).1 = A.label x.1) :
    ForgetEnrichment.of SSet.{0} A ≅ ForgetEnrichment.of SSet.{0} B where
  hom := homOfFamily
    (Canon.manifoldDiagram.constFamily ⟨e, e.continuous⟩ e.isOpenEmbedding he 0)
  inv := homOfFamily
    (Canon.manifoldDiagram.constFamily ⟨e.symm, e.symm.continuous⟩ e.symm.isOpenEmbedding
      (fun x => (he (e.symm x)).symm.trans (congrArg (fun y : B.support => B.label y.1)
        (e.apply_symm_apply x))) 0)
  hom_inv_id := homOfFamily_comp _ _
    (EmbeddingFamily.ext (ContinuousMap.ext fun p => e.symm_apply_apply p.2))
  inv_hom_id := homOfFamily_comp _ _
    (EmbeddingFamily.ext (ContinuousMap.ext fun p => e.apply_symm_apply p.2))

/-- The vertex of a value of the diagram given by a labelled manifold. -/
def labelledVertex (A : LabelledManifold n X) : ((manifoldDiagram n).obj X) _⦋0⦌ :=
  (CoherentNerve.ofNerve (ForgetEnrichment SSet.{0} (LabelledManifold n X))).app (op ⦋0⦌)
    (nerveEquiv.symm (ForgetEnrichment.of SSet.{0} A))

/-- Isomorphic labelled manifolds are joined by an invertible edge. -/
theorem exists_isInvertibleEdge
    (i : ForgetEnrichment.of SSet.{0} A ≅ ForgetEnrichment.of SSet.{0} B) :
    ∃ e : Edge (labelledVertex A) (labelledVertex B), IsInvertibleEdge e := by
  refine ⟨(nerve.edgeMk i.hom).map (CoherentNerve.ofNerve _), IsInvertibleEdge.map ?_ _⟩
  refine ⟨nerve.edgeMk i.inv, nerve.edgeMk i.inv, ?_, ?_⟩
  · rw [← nerve.edgeMk_id]
    exact (nerve.nonempty_compStruct_iff _ _ _).2 i.hom_inv_id
  · rw [← nerve.edgeMk_id]
    exact (nerve.nonempty_compStruct_iff _ _ _).2 i.inv_hom_id

/-- A vertex of the relative nerve is a vertex of a value of the diagram. -/
theorem eq_fibreIncl (s : Canon.RelativeNerve.Simplex (manifoldDiagram n) 0) :
    s = (Canon.RelativeNerve.fibreIncl (manifoldDiagram n) (s.base.obj 0)).app (op ⦋0⦌)
      (s.fibre 0) := by
  obtain ⟨base, fibre, compat⟩ := s
  obtain ⟨X, rfl⟩ : ∃ X, base = (Functor.const _).obj X := ⟨base.obj 0, ComposableArrows.ext₀ rfl⟩
  refine Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun j => ?_))
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact (((manifoldDiagram n).obj X).map_id_apply _ (fibre 0)).symm.trans
    (congrArg (fun k => ((manifoldDiagram n).obj X).map k (fibre 0)) (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ _)))

/-- A vertex of the relative nerve is given by a labelled manifold. -/
theorem exists_eq_fibreIncl (s : Canon.RelativeNerve.Simplex (manifoldDiagram n) 0) :
    ∃ (X : SegalGamma) (A : LabelledManifold n X), s =
      (Canon.RelativeNerve.fibreIncl (manifoldDiagram n) X).app (op ⦋0⦌) (labelledVertex A) :=
  ⟨s.base.obj 0, _, (eq_fibreIncl s).trans (congrArg
    ((Canon.RelativeNerve.fibreIncl (manifoldDiagram n) (s.base.obj 0)).app (op ⦋0⦌))
      (CoherentNerve.eq_ofNerve_zero (s.fibre 0)))⟩

/-- The vertex of the official category given by a family of manifolds. -/
def familyVertex (S : MfldOp.Fam.{0} n) : (MfldOp.{0} n) _⦋0⦌ :=
  (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋0⦌) (nerveEquiv.symm S)

/-- The image of a family of manifolds is its disjoint union with the members as parts. -/
theorem relativeSimplex_familyVertex (S : MfldOp.Fam.{0} n) :
    relativeSimplex (familyVertex S) = (Canon.RelativeNerve.fibreIncl (manifoldDiagram n)
      (SegalGamma.mk S.1)).app (op ⦋0⦌) (labelledVertex (ofFamily S (𝟙 (SegalGamma.mk S.1)))) := by
  refine (eq_fibreIncl _).trans (congrArg
    ((Canon.RelativeNerve.fibreIncl (manifoldDiagram n) (SegalGamma.mk S.1)).app (op ⦋0⦌)) ?_)
  exact (CoherentNerve.eq_ofNerve_zero _).trans
    (congrArg (fun φ => labelledVertex (X := SegalGamma.mk S.1) (ofFamily S φ))
      ((chain (familyVertex S)).map_id 0))

/-- A vertex of the relative nerve is equivalent to the image of the family of its parts. -/
theorem exists_isInvertibleEdge_parts (A : LabelledManifold n X) :
    ∃ e : Edge (relativeSimplex (familyVertex (parts A)) :
        (Canon.relativeNerve (manifoldDiagram n)) _⦋0⦌)
      ((Canon.RelativeNerve.fibreIncl (manifoldDiagram n) X).app (op ⦋0⦌)
        (labelledVertex A)), IsInvertibleEdge e := by
  rw [relativeSimplex_familyVertex]
  obtain ⟨e, he⟩ := exists_isInvertibleEdge (isoOfHomeomorph (partsHomeomorph A) (label_partsMap A))
  exact ⟨e.map (Canon.RelativeNerve.fibreIncl (manifoldDiagram n) X), he.map _⟩

end Vertices

/-- A labelled manifold that is the disjoint union of a family of manifolds comes from a family
indexed by its own labels. -/
theorem exists_family {S : MfldOp.Fam.{0} n} {A : LabelledManifold n X}
    (h : (⟨SegalGamma.mk S.1, ofFamily S (𝟙 _)⟩ : Σ X, LabelledManifold n X) = ⟨X, A⟩) :
    ∃ M : Fin X.card → FactorizationHomology.Mfld.{0} n, S = ⟨X.card, M⟩ ∧
      A = ofFamily ⟨X.card, M⟩ (𝟙 X) := by
  cases h
  exact ⟨S.2, rfl, rfl⟩

/-- A simplex of the relative nerve whose vertices are images of families of manifolds is the image
of a simplex with these families at its vertices. -/
theorem exists_lift {m : ℕ} (τ : Canon.RelativeNerve.Simplex (manifoldDiagram n) m)
    (x : (⦋0⦌ ⟶ ⦋m⦌) → (MfldOp.{0} n) _⦋0⦌) (hx : ∀ v, relativeSimplex (x v) = τ.pull v) :
    ∃ σ : (MfldOp.{0} n) _⦋m⦌, relativeSimplex σ = τ ∧
      ∀ v : ⦋0⦌ ⟶ ⦋m⦌, (MfldOp.{0} n).map v.op σ = x v := by
  have hM : ∀ i : Fin (m + 1), ∃ M : Fin (τ.base.obj i).card → FactorizationHomology.Mfld.{0} n,
      vertexFamily (x (SimplexCategory.const _ _ i)) ⟨0⟩ = ⟨(τ.base.obj i).card, M⟩ ∧
        (fibreFunctor τ i).obj ⟨⟨Fin.last _⟩⟩ = ForgetEnrichment.of SSet.{0}
          (ofFamily ⟨(τ.base.obj i).card, M⟩ (𝟙 (τ.base.obj i))) := fun i => by
    refine exists_family (Eq.trans ?_ (congrArg (fun s : Canon.RelativeNerve.Simplex
      (manifoldDiagram n) 0 => (⟨s.base.obj 0, EnrichedFunctor.obj (s.fibre 0) ⟨⟨0⟩⟩⟩ :
        Σ X, LabelledManifold n X)) (hx (SimplexCategory.const _ _ i))))
    exact congrArg (fun φ => (⟨SegalGamma.mk _, ofFamily _ φ⟩ : Σ X, LabelledManifold n X))
      ((chain (x (SimplexCategory.const _ _ i))).map_id 0).symm
  choose M hM hM' using hM
  have hτ := relativeSimplex_liftSimplex τ M hM'
  refine ⟨liftSimplex τ M hM', hτ, fun v => eq_of_relativeSimplex_eq ?_ fun a => ?_⟩
  · exact (relativeSimplex_map _ v.op).trans ((congrArg (fun s => s.pull v) hτ).trans (hx v).symm)
  · obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
    obtain rfl : a = ⟨0⟩ := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
    exact (hM i).symm

/-- **Manifolds and embeddings.** The official symmetric monoidal category of finitary manifolds is
equivalent to the relative nerve of the diagram of labelled manifolds of the proofs, by a map over
finite pointed sets. -/
theorem manifoldDiagram_agree (n : ℕ) :
    InfinityCat.IsEquivalence (toRelative n) ∧
      ∀ (m : SimplexCategoryᵒᵖ) (σ : (MfldOp.{0} n).obj m), ((toRelative n).app m σ).base =
        ((MfldOp.proj n).app m σ : ComposableArrows InfinityCat.FinPtd.{1} m.unop.len) ⋙
          InfinityCat.FinPtd.toSegal := by
  refine ⟨UniqueSimplices.isEquivalence (toRelative n) (fun d σ σ' h hv => ?_)
    (fun m τ x hx => exists_lift τ x hx) fun y => ?_, fun _ _ => rfl⟩
  · exact eq_of_relativeSimplex_eq h fun a => congrArg (fun S : (MfldOp.{0} n) _⦋0⦌ =>
      vertexFamily S ⟨0⟩) (hv (SimplexCategory.const _ _ a.down))
  · obtain ⟨X, A, rfl⟩ := exists_eq_fibreIncl y
    exact ⟨_, exists_isInvertibleEdge_parts A⟩

end Published3.Links.ManifoldDiagram
