import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.AlgebraSegal
import Canon.InfinityCat.ModulePair
import Canon.Lemmas.InfinityCat.CatElements.EdgeTransport
import Canon.Lemmas.InfinityCat.ModuleCategory.FoldColimits
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Basic

/-!
# Functors that preserve colimits separately on the values of a diagram

Let `G` be a diagram of finite families of presentable infinity-categories.  A functor out of the
elements of its products that inverts transport preserves colimits separately on the value at the
start of an edge as soon as it does so on that at the end, if the edge forgets no member.

## Main results

* `InfinityCat.PrLTensor.preservesColimitsSeparately_productAt_of_edge`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory SimplicialCategory
  Opposite
open FurtherTheory FurtherTheory.PrLAlgebra

noncomputable section

namespace InfinityCat

namespace PresentableFamily

/-- **Substitution.** A functor that preserves colimits separately still does so after a multilinear
map of families that forgets no member. -/
theorem preservesColimitsSeparately_productHom_comp {X Y : CatFamily.{u}} {f : X ⟶ Y}
    (hf : IsMultilinear.{w} f) (hidx : ∀ i, CatFamily.index f i ≠ none) {Z : SSet.{u}}
    {g : piSSet Y.member ⟶ Z} (hg : PreservesColimitsSeparately.{w} g) :
    PreservesColimitsSeparately.{w} (X := X.member) (CatFamily.productHom f ≫ g) := by
  choose π hπ using fun i => Option.ne_none_iff_exists'.1 (hidx i)
  refine preservesColimitsSeparately_lift_comp (X := X.member) (Y := Y.member) _ hg π
    (fun i x => ?_) fun i x p hp => ?_
  · exact (congrArg (fun a => SSet.PreservesSmallColimits.{w} (a ≫ CatFamily.operation f (π i)))
      (piSSetInsert_comp_reindex (X := X.member)
        (fun q : {q : Fin X.card // CatFamily.index f q = some (π i)} => q.1)
        Subtype.val_injective ⟨i, hπ i⟩ x)).mpr (hf (π i) _ _)
  · have hq : ∀ q : {q : Fin X.card // CatFamily.index f q = some p}, q.1 ≠ i := fun q hq =>
      hp (Option.some.inj (q.2.symm.trans ((congrArg (CatFamily.index f) hq).trans (hπ i))))
    exact ⟨_, (congrArg (· ≫ CatFamily.operation f p)
      (piSSetInsert_comp_reindex_of_ne (X := X.member) _ i hq x)).trans (SSet.const_comp _ _)⟩

end PresentableFamily

namespace PrLTensor

/-- After the functor at an edge over an active map a functor that preserves colimits separately
still does so. -/
theorem preservesColimitsSeparately_functor_comp {x y : PrLTensor.{w, u} _⦋0⦌} (e : Edge x y)
    (he : TwoPointed.active (ComposableArrows.hom (proj.{w, u}.app _ e.edge))) {Z : SSet.{u}}
    {g : piSSet (PresentableFamily.toCatFamily (vertexFamily y)).member ⟶ Z}
    (hg : PreservesColimitsSeparately.{w} g) :
    PreservesColimitsSeparately.{w} (X := (PresentableFamily.toCatFamily (vertexFamily x)).member)
      ((CatInfty.functor (e.map opValue)).hom ≫ g) := by
  obtain ⟨X, rfl⟩ := CoherentNerve.exists_eq_vertexOf x
  obtain ⟨Y, rfl⟩ := CoherentNerve.exists_eq_vertexOf y
  obtain ⟨φ, hφ⟩ := CoherentNerve.exists_nerveEdge_eq e
  obtain rfl : CoherentNerve.nerveEdge φ = e := Edge.ext hφ
  have hml : PresentableFamily.IsMultilinear.{w} φ.1 := by
    have := φ.2 (𝟙 _)
    simp only [op_id, CategoryTheory.Functor.map_id, Set.mem_ofPred_eq] at this
    exact (congrArg PresentableFamily.IsMultilinear.{w}
      ((homEquiv' _ _).symm_apply_apply _)).mp this
  have hidx : ∀ i, CatFamily.index φ.1 i ≠ none :=
    (congrArg (fun z : ComposableArrows FinPtd.{u + 1} 1 => TwoPointed.active z.hom)
      (proj_homEdge φ)).mp he
  exact (congrArg (fun a => PreservesColimitsSeparately.{w} (X := (PresentableFamily.toCatFamily
    (vertexFamily (CoherentNerve.vertexOf X))).member) (a ≫ g)) (mapOf_homEdge φ)).mpr
      (PresentableFamily.preservesColimitsSeparately_productHom_comp hml hidx hg)

variable {K E : SSet.{u}} (G : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ PrLTensor.{w, u})

/-- **The condition at the end of an active edge is enough**: a functor out of the elements that
inverts coCartesian edges preserves colimits separately on the value at the start of an edge over an
active map if it does so on that at its end. -/
theorem preservesColimitsSeparately_productAt_of_edge [Quasicategory E]
    {F : catElements (products G) ⟶ E} (hF : ∀ a, IsCoCartesianEdge (catElements.proj _) a →
      E.IsInvertibleEdge (F.app _ a)) {s t : K _⦋0⦌} (a : Edge s t)
    (ha : TwoPointed.active (ComposableArrows.hom (proj.{w, u}.app _ (G.app _ ⟨a.edge⟩))))
    (ht : PreservesColimitsSeparately.{w} (productAt G t ≫ F)) :
    PreservesColimitsSeparately.{w} (productAt G s ≫ F) := by
  let b : Edge (X := SSet.uliftFunctor.{u + 1, u}.obj K) ⟨s⟩ ⟨t⟩ :=
    Edge.mk ⟨a.edge⟩ (congrArg ULift.up a.src_eq) (congrArg ULift.up a.tgt_eq)
  have h := preservesColimitsSeparately_functor_comp (b.map G) ha ht
  obtain ⟨T, hT⟩ :=
    (isCoCartesianFibration_catElementsProj (products G)).exists_isAssociatedFunctor a
  have h₁ := areNaturallyEquivalent_fibreInclusion_comp_associated (products G) a T hT
  obtain ⟨H, ⟨-, hH⟩, hH₀, hH₁⟩ := hT
  have h₂ : AreNaturallyEquivalent ((fibre (catElements.proj (products G)) s).ι ≫ F)
      (T ≫ (fibre (catElements.proj (products G)) t).ι ≫ F) := by
    refine ⟨H ≫ F, by rw [← Category.assoc, hH₀], by rw [← Category.assoc, hH₁, Category.assoc],
      fun k => ?_⟩
    refine (isInvertibleEdge_iff_edge _).2 ?_
    exact (congrArg E.IsInvertibleEdge (SSet.yonedaEquiv_comp _ _)).mpr (hF _ (hH k))
  have h₃ := (h₂.comp_left (elements.fibreInclusion CatObj.forget (products G) s)).trans
    (h₁.comp_right ((fibre (catElements.proj (products G)) t).ι ≫ F))
  exact fun i x => (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
    (h₃.comp_left (piSSetInsert i x))).2 (h i x)

/-- The two conditions only depend on the functor up to natural equivalence. -/
theorem inverts_and_separately_of_areNaturallyEquivalent [Quasicategory K] [Quasicategory E]
    {F F' : catElements (products G) ⟶ E} (h : AreNaturallyEquivalent F F')
    (hF : (∀ a, IsCoCartesianEdge (catElements.proj (products G)) a →
      E.IsInvertibleEdge (F.app _ a)) ∧ ∀ s, PreservesColimitsSeparately.{w} (productAt G s ≫ F)) :
    (∀ a, IsCoCartesianEdge (catElements.proj (products G)) a →
      E.IsInvertibleEdge (F'.app _ a)) ∧
        ∀ s, PreservesColimitsSeparately.{w} (productAt G s ≫ F') := by
  have := (isCoCartesianFibration_catElementsProj (products G)).1
  have := quasicategory_of_innerFibration (catElements.proj (products G))
  refine ⟨fun a ha => ?_, fun s i x => ?_⟩
  · exact (isInvertibleEdge_iff_edge _).1 ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent h
      (Edge.mk' a)).1 ((isInvertibleEdge_iff_edge _).2 (hF.1 a ha)))
  · exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
      ((h.comp_left (productAt G s)).comp_left (piSSetInsert i x))).1 (hF.2 s i x)

end PrLTensor

end InfinityCat
