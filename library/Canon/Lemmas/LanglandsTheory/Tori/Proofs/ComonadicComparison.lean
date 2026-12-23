import Canon.Lemmas.InfinityCat.CounitUniversal
import Canon.Lemmas.InfinityCat.Monadicity.Comonadic
import Canon.Lemmas.InfinityCat.Monadicity.Proofs.ComparisonMonadic
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowInvertible
import Canon.Lemmas.InfinityCat.UniversalArrowIso

/-!
# A functor over two comonadic functors

Let `v` be comonadic and let `l ≫ v` be comonadic as well, over a common base.  If the comparison
`g ≫ l ⟶ g'` of the two cofree functors is invertible, then `l` is an equivalence.  No adjoint of
`l` is asked for, and no limit beyond those that split objects have.  This is how a transform over
the base of a smooth atlas follows from the transform over the atlas.

See more: Lurie, *Higher algebra*, Proposition 4.7.3.16.

## Main results

* `LanglandsTheory.isEquivalence_of_monadic`: the monadic form, in universal arrows.
* `LanglandsTheory.isEquivalence_of_comonadic`: the comonadic form, in the comparison of cofree
  functors.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory

attribute [local instance] TwoCells.homCategoryQCat InfinityCat.Adjunction.quasicategory_obj

/-- A universal arrow only depends on the map up to equality. -/
theorem isUniversalArrow_of_eq {C D : SSet.{u}} {G G' : D ⟶ C} (h : G = G') {c : C _⦋0⦌}
    {d : D _⦋0⦌} {e : Edge c (G.app _ d)} {e' : Edge c (G'.app _ d)} (he : e.edge = e'.edge)
    (hu : IsUniversalArrow G e) : IsUniversalArrow G' e' := by
  subst h
  rwa [← Edge.ext he]

/-- **A map over two monadic functors** that carries universal arrows to universal arrows is an
equivalence. -/
theorem isEquivalence_of_monadic {C D E : SSet.QCat.{u}} {F : C ⟶ E} {U : E ⟶ C}
    (adj : InfinityCat.Adjunction F U) (hU : IsConservative U.hom)
    (hUsplit : ∀ V : SimplicialObjectIn E.obj, IsGSplit U.hom V → HasPreservedRealization U.hom V)
    (K : D ⟶ E) (hK : IsConservative (K.hom ≫ U.hom))
    (hKsplit : ∀ V : SimplicialObjectIn D.obj, IsGSplit (K.hom ≫ U.hom) V →
      HasPreservedRealization (K.hom ≫ U.hom) V)
    (hfree : ∀ x : C.obj _⦋0⦌, ∃ (d : D.obj _⦋0⦌) (e : Edge x ((K.hom ≫ U.hom).app _ d)),
      IsUniversalArrow (K.hom ≫ U.hom) e ∧ IsUniversalArrow U.hom (d := K.hom.app _ d) e) :
    InfinityCat.IsEquivalence K.hom := by
  have := Monadicity.quasicategory_monadModules adj.monad
  have hforget := adj.comparison_forget
  have hcomp := adj.isEquivalence_comparison hU hUsplit
  have heq : (K.hom ≫ adj.comparison) ≫ monadModulesForget C.obj adj.monad = K.hom ≫ U.hom := by
    rw [Category.assoc, hforget]
  refine hcomp.of_comp_right (isEquivalence_of_universalArrows_of_splitResolutions
    (K.hom ≫ adj.comparison) (monadModulesForget C.obj adj.monad) (heq.symm ▸ hK)
    (heq.symm ▸ hKsplit) (fun x => ?_) Monadicity.isColimitCocone_of_comp_monadModulesForget
    fun m => ?_)
  · obtain ⟨d, e, he, hUe⟩ := hfree x
    obtain ⟨e₀, η, η₁, he₀, hη, ⟨s⟩, hiso⟩ := adj.exists_free_comparison x
    obtain ⟨γ, hγ, hγe⟩ := he₀.exists_iso hUe
    have hv : ∀ z : E.obj _⦋0⦌, (monadModulesForget C.obj adj.monad).app _
        (adj.comparison.app _ z) = U.hom.app _ z :=
      fun z => congrArg (fun φ : E.obj ⟶ C.obj => φ.app (op ⦋0⦌) z) hforget
    let e' : Edge x ((monadModulesForget C.obj adj.monad).app _
      (adj.comparison.app _ (K.hom.app _ d))) := e.ofEq rfl (hv (K.hom.app _ d)).symm
    refine ⟨d, e', isUniversalArrow_of_eq heq.symm rfl he, ?_⟩
    obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 hγe
    refine IsUniversalArrow.of_isInvertibleEdge
      (Monadicity.isUniversalArrow_monadModulesForget η η₁ s hiso)
      (γ.map adj.comparison)
      (((isInvertibleEdge_iff_edge γ).2
        ((SSet.isInvertibleEdge_iff_isIso_homMk γ).2 hγ)).map adj.comparison)
      (t.ofEq hη.symm ?_ rfl)
    exact (congrArg (fun φ : E.obj ⟶ C.obj => φ.app _ γ.edge) hforget).symm
  · obtain ⟨h, hh, hs, hx⟩ := Monadicity.exists_freeResolution adj.monad m
    exact ⟨h, hh, hs, fun k => (hx k).imp fun _ ⟨e, he, _⟩ => ⟨e, he⟩⟩

/-- **A functor over two comonadic functors with invertible comparison of cofree functors is an
equivalence.** -/
theorem isEquivalence_of_comonadic {C D E : SSet.QCat.{u}} {l : D ⟶ E} {v : E ⟶ C}
    {g : C ⟶ D} {g' : C ⟶ E}
    (adj₁ : Bicategory.Adjunction (l ≫ v) g) (adj₂ : Bicategory.Adjunction v g')
    (hv : IsConservative v.hom)
    (hvtot : ∀ V : CosimplicialObjectIn E.obj, IsFSplit v.hom V →
      HasPreservedTotalization v.hom V)
    (hlv : IsConservative (l ≫ v).hom)
    (hlvtot : ∀ V : CosimplicialObjectIn D.obj, IsFSplit (l ≫ v).hom V →
      HasPreservedTotalization (l ≫ v).hom V)
    (θ : g ≫ l ⟶ g') [IsIso θ]
    (hθ : Bicategory.whiskerRight θ v ≫ adj₂.counit =
      (Bicategory.associator g l v).hom ≫ adj₁.counit) :
    InfinityCat.IsEquivalence l.hom := by
  obtain ⟨hv', hvtot'⟩ := (comonadic_conditions_iff_opposite v.hom).1 ⟨hv, hvtot⟩
  obtain ⟨hlv', hlvtot'⟩ := (comonadic_conditions_iff_opposite (l ≫ v).hom).1 ⟨hlv, hlvtot⟩
  have hmap : opFunctor.map l.hom ≫ opFunctor.map v.hom = opFunctor.map (l ≫ v).hom :=
    (opFunctor.map_comp _ _).symm
  obtain ⟨adj⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨adj₂⟩
  suffices InfinityCat.IsEquivalence (qcatOpMap l).hom by
    have := this.op.iso_comp_iso (opFunctorCompOpFunctorIso.app D.obj).symm
      (opFunctorCompOpFunctorIso.app E.obj)
    exact (congrArg InfinityCat.IsEquivalence
      ((congrArg (_ ≫ ·) (map_map_doubleOp l.hom)).trans (Iso.inv_hom_id_assoc _ _))).mp this
  refine isEquivalence_of_monadic adj.op hv' hvtot' (qcatOpMap l) ?_ ?_ fun x' => ?_
  · exact (congrArg IsConservative hmap).mpr hlv'
  · exact hmap.symm ▸ hlvtot'
  obtain ⟨x, rfl⟩ : ∃ x, opObjEquiv.symm x = x' := ⟨opObjEquiv x', Equiv.symm_apply_apply _ _⟩
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq (E := C.obj) (x := (l ≫ v).hom.app _ (g.hom.app _ x))
    (y := x) (TwoCells.app adj₁.counit x)
  obtain ⟨m, hm⟩ := TwoCells.exists_homMk_eq (E := E.obj) (x := (g ≫ l).hom.app _ x)
    (y := g'.hom.app _ x) (TwoCells.app θ x)
  have hmi : IsInvertibleEdge m := (isInvertibleEdge_iff_edge m).2
    ((SSet.isInvertibleEdge_iff_isIso_homMk m).2 ((congrArg (fun a => IsIso a) hm).mpr
      (@TwoCells.isIso_app C E (g ≫ l) g' θ ‹_› x)))
  refine ⟨opObjEquiv.symm (g.hom.app _ x), InfinityCat.opEdge ε,
    isUniversalArrow_of_eq hmap.symm rfl (TwoCells.isUniversalArrow_opEdge_of_counit adj₁ x
      (Edge.id _) (isInvertibleEdge_id _) ε ?_),
    TwoCells.isUniversalArrow_opEdge_of_counit adj₂ x m hmi ε ?_⟩
  · rw [Edge.map_id]
    exact hε.trans ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans
      (Category.id_comp _)).symm
  · have h : TwoCells.app (Bicategory.whiskerRight θ v ≫ adj₂.counit) x =
        TwoCells.app ((Bicategory.associator g l v).hom ≫ adj₁.counit) x :=
      congrArg (fun c => TwoCells.app c x) hθ
    refine hε.trans (Eq.trans ?_ (congrArg (fun a => (HoCat.functor v).map a ≫ _) hm).symm)
    refine Eq.symm ((congrArg (· ≫ _) (TwoCells.app_whiskerRight θ v x).symm).trans
      ((TwoCells.app_comp _ _ x).symm.trans (h.trans ((TwoCells.app_comp _ _ x).trans ?_))))
    exact (congrArg (· ≫ _) (TwoCells.app_associator_hom g l v x)).trans (Category.id_comp _)

end LanglandsTheory
