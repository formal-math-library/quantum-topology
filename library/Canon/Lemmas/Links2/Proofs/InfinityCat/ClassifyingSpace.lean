import Canon.Bridge.Proofs.TensorCat.TC.Universe.Nerve.Core
import Canon.InfinityCat.ClassifyingDiagram
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.InfinityCat.NerveMapping
import Canon.Lemmas.Quasicategory.CoreNerve

/-!
# The classifying diagram of a category

The proofs use the simplicial space `Canon.classifyingSpace' A` of a small category `A`, whose space
in degree `a` is the nerve of the groupoid of chains of length `a` in `A` and their isomorphisms.
The official `InfinityCat.classifyingDiagram` takes a simplicial set and has in degree `a` the core
of the simplicial set of maps from the `a`-simplex.  For the nerve of a category the two agree: a
chain of chains is a functor on pairs of indices, that is a map from a product of two simplices to
the nerve.

## Main results

* `toMaps`: chains of chains as simplices of maps from a simplex, an isomorphism.
* `comparison`, `comparison_naturality`: the comparison in one degree, natural in the category and
  in the degree.
* `iso`: the two simplicial spaces are isomorphic, for every small category.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat

universe w

namespace Published2.Links.ClassifyingSpace

section Maps

variable (A : Type w) [SmallCategory A]

/-- An operator to `[a]` and a chain of chains of length `a` give the chain of the entries that the
operator picks. -/
def entries (a : SimplexCategory) :
    SSet.stdSimplex.{w}.obj a ⊗ nerve (ComposableArrows A a.len) ⟶ nerve A where
  app _ := ↾fun p =>
    Functor.prod' (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone.functor p.2 ⋙
      evaluationUncurried _ _
  naturality _ _ _ := rfl

/-- A chain of chains of length `a` as a simplex of the maps from the `a`-simplex to the nerve: its
value on an operator is the chain of the entries that the operator picks. -/
noncomputable def toMaps (a : SimplexCategory) :
    nerve (ComposableArrows A a.len) ⟶ (ihom (SSet.stdSimplex.{w}.obj a)).obj (nerve A) :=
  MonoidalClosed.curry (entries A a)

variable {A}

/-- The chains of length `k` of chains of length `a` are the functors on pairs of indices. -/
def pairs (a k : ℕ) :
    ComposableArrows (ComposableArrows A a) k ≃ (Fin (k + 1) × ULift.{w} (Fin (a + 1)) ⥤ A) :=
  Functor.curryingEquiv.trans
    { toFun F := (𝟭 _).prod ULift.orderIso.monotone.functor ⋙ F
      invFun F := (𝟭 _).prod ULift.orderIso.symm.monotone.functor ⋙ F
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The simplex of maps given by a chain of chains, in terms of its functor on pairs of indices. -/
theorem toMaps_app {a k : ℕ} (G : ComposableArrows (ComposableArrows A a) k) :
    (toMaps A ⦋a⦌).app (op ⦋k⦌) G = mapSimplex
      (((SSet.stdSimplex.isoNerve.{w} a).hom ▷ Δ[k]) ≫ prismMap _ k ≫ nerveMap (pairs a k G)) := by
  have hG := (SSet.yonedaEquiv (X := nerve (ComposableArrows A a))).apply_symm_apply G
  refine (congrArg _ hG.symm).trans ?_
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine (MonoidalClosed.curry_natural_left _ _).symm.trans (congrArg MonoidalClosed.curry ?_)
  ext n ⟨θ, ψ⟩
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (G.map ((SSet.stdSimplex.objEquiv ψ).toOrderHom.monotone.functor.map f)).naturality
    ((SSet.stdSimplex.objEquiv θ).toOrderHom.monotone.functor.map f)

theorem bijective_toMaps_app (a k : ℕ) : Function.Bijective ((toMaps A ⦋a⦌).app (op ⦋k⦌)) := by
  let E : Δ[a] ⊗ Δ[k] ≅ nerve (Fin (k + 1) × ULift.{w} (Fin (a + 1))) :=
    whiskerRightIso (SSet.stdSimplex.isoNerve.{w} a) Δ[k] ≪≫ prismIso _ k
  have key : ∀ G, (toMaps A ⦋a⦌).app (op ⦋k⦌) G = mapSimplex (E.hom ≫ nerveMap (pairs a k G)) :=
    fun G => (toMaps_app G).trans (congrArg mapSimplex (Category.assoc _ _ _).symm)
  refine ⟨fun G G' h => ?_, fun s => ?_⟩
  · exact (pairs a k).injective (NerveCone.nerveMap_injective
      ((cancel_epi E.hom).1 (mapSimplex_injective ((key G).symm.trans (h.trans (key G'))))))
  · obtain ⟨m, rfl⟩ := mapSimplex_surjective s
    refine ⟨(pairs a k).symm (functorOfNerveMap (E.inv ≫ m)), (key _).trans ?_⟩
    rw [Equiv.apply_symm_apply, nerveMap_functorOfNerveMap, Iso.hom_inv_id_assoc]

instance isIso_toMaps (a : SimplexCategory) : IsIso (toMaps A a) := by
  have h : ∀ k, IsIso ((toMaps A a).app k) := fun k =>
    (isIso_iff_bijective _).2 (bijective_toMaps_app a.len k.unop.len)
  exact NatIso.isIso_of_isIso_app _

/-- The reading of chains of chains as maps is natural in the category and in the length. -/
theorem toMaps_naturality {A B : Cat.{w, w}} {a b : SimplexCategory} (F : A ⟶ B) (θ : b ⟶ a) :
    nerveMap (Canon.chainsFunctor' F θ) ≫ toMaps B b =
      toMaps A a ≫ (MonoidalClosed.pre (SSet.stdSimplex.map θ)).app (nerve A) ≫
        (ihom (SSet.stdSimplex.obj b)).map (nerveMap F.toFunctor) := by
  unfold toMaps
  rw [MonoidalClosed.curry_pre_app_assoc, ← MonoidalClosed.curry_natural_left,
    ← MonoidalClosed.curry_natural_right]
  congr 1
  ext n ⟨ψ, G⟩
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (F.toFunctor.map_comp _ _).symm

end Maps

section Core

variable (C : Type w) [SmallCategory C]

/-- For the nerve of a category the official core is the maximal Kan subcomplex: both consist of the
chains of isomorphisms. -/
theorem core_eq_coherentCore : core (nerve C) = SSet.coherentCore (nerve C) := by
  have key : ∀ a : ComposableArrows C 1,
      IsInvertibleEdge (SSet.Edge.mk' (X := nerve C) a) ↔ IsIso a.hom := fun a => by
    have e : (SSet.Edge.mk' (X := nerve C) a).edge = (nerve.edgeMk a.hom).edge :=
      (ComposableArrows.mk₁_hom a).symm
    exact ⟨fun h => isIso_of_isInvertibleEdge_edgeMk _ (isInvertibleEdge_of_edge_eq e h),
      fun _ => isInvertibleEdge_of_edge_eq e.symm (isInvertibleEdge_edgeMk_of_isIso a.hom)⟩
  exact le_antisymm (fun m σ hσ => SSet.coherentCoreNerve.mem_of_isoEdges σ fun i j f =>
      (key _).1 (hσ (SimplexCategory.mkOfLe i j (leOfHom f))))
    fun m σ hσ _ => (key _).2 (SSet.coherentCoreNerve.isoEdges_of_mem σ hσ _ _ _)

/-- The nerve of the groupoid of isomorphisms of a category, as simplices of the official core of
its nerve. -/
noncomputable def ofCore : nerve (Core C) ⟶ (core (nerve C) : SSet.{w}) :=
  SSet.coherentCoreNerve.toCore ≫ SSet.Subcomplex.homOfLE (core_eq_coherentCore C).ge

theorem isIso_ofCore : IsIso (ofCore C) := by
  have := SSet.coherentCoreNerve.isIso_toCore (D := C)
  have : IsIso (SSet.Subcomplex.homOfLE (core_eq_coherentCore C).ge) :=
    ⟨SSet.Subcomplex.homOfLE (core_eq_coherentCore C).le, rfl, rfl⟩
  exact IsIso.comp_isIso

end Core

/-- The comparison in one degree: from the nerve of the groupoid of chains of a category to the
official classifying diagram of the nerve of the category. -/
noncomputable def comparison (p : Cat.{w, w} × SimplexCategoryᵒᵖ) :
    Canon.coreNerve'.{w}.obj p ⟶ (classifyingDiagram (nerve p.1)).obj p.2 :=
  ofCore _ ≫ coreMap (toMaps p.1 p.2.unop)

/-- The comparison is natural in the category and in the degree. -/
theorem comparison_naturality {p q : Cat.{w, w} × SimplexCategoryᵒᵖ} (f : p ⟶ q) :
    Canon.coreNerve'.{w}.map f ≫ comparison q =
      comparison p ≫ (classifyingDiagram (nerve p.1)).map f.2 ≫
        (classifyingDiagramMap (nerveMap f.1.toFunctor)).app q.2 :=
  (cancel_mono (core ((ihom (SSet.stdSimplex.{w}.obj q.2.unop)).obj (nerve q.1))).ι).1
    (congrArg (nerveMap (Core.inclusion _) ≫ ·) (toMaps_naturality f.1 f.2.unop))

/-- **Nerves of groupoids of chains.**  The functor of the proofs that sends a category and a degree
to the nerve of the groupoid of chains of that length has the values of the official classifying
diagram of the nerve of the category. -/
theorem isIso_comparison (p : Cat.{w, w} × SimplexCategoryᵒᵖ) : IsIso (comparison p) :=
  have h : IsIso (coreMap (toMaps p.1 p.2.unop)) :=
    ⟨coreMap (inv (toMaps p.1 p.2.unop)), by
      rw [← coreMap_comp, IsIso.hom_inv_id, coreMap_id], by
      rw [← coreMap_comp, IsIso.inv_hom_id, coreMap_id]⟩
  @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_ofCore (ComposableArrows p.1 p.2.unop.len)) h

/-- **Classifying diagrams of categories.**  The simplicial space of the proofs is the official
classifying diagram of the nerve, for every small category. -/
noncomputable def iso (A : Cat.{w, w}) :
    Canon.classifyingSpace' A ≅ classifyingDiagram (nerve A) :=
  NatIso.ofComponents (fun a => @asIso _ _ _ _ (comparison (A, a)) (isIso_comparison (A, a)))
    fun {a b} θ => (comparison_naturality (p := (A, a)) (q := (A, b)) (𝟙 A, θ)).trans
      (congrArg (comparison (A, a) ≫ ·) (Category.comp_id _))

end Published2.Links.ClassifyingSpace
