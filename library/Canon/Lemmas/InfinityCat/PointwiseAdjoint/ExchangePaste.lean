import Canon.Lemmas.InfinityCat.ExchangeComposite
import Canon.Lemmas.InfinityCat.HoTwoCells
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeFinal

/-!
# Exchange maps of a square after an equivalence

Let `F₁` be equivalent to `F` followed by an equivalence `b₁`, and let a commutative square under
`F₁` carry the counits of a right adjoint of `F₁` to final objects over their targets.  Then the
square obtained by pasting has an invertible exchange map from any right adjoint of `F`.  So base
change for a map follows from base change for a replacement of it.

## Main results

* `InfinityCat.Adjunction.isExchangeEquivalence_of_equivalence_comp`: the pasted square.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.Adjunction

open TwoCells

attribute [local instance] Adjunction.quasicategory_obj

variable {C D D₁ C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {F₁ : C ⟶ D₁} {G₁ : D₁ ⟶ C}
  {F' : C' ⟶ D'} {G' : D' ⟶ C'}

/-- **The pasting of an invertible triangle over an equivalence with a commutative square** that
keeps counits final has an invertible exchange map. -/
theorem isExchangeEquivalence_of_equivalence_comp (adj : InfinityCat.Adjunction F G)
    (adj₁ : InfinityCat.Adjunction F₁ G₁) (adj' : InfinityCat.Adjunction F' G')
    {b₁ : D ⟶ D₁} (hb₁ : IsEquivalence b₁.hom) {α₁ : C.obj ⊗ Δ[1] ⟶ D₁.obj}
    (α₁₀ : ι₀ ≫ α₁ = F₁.hom) (α₁₁ : ι₁ ≫ α₁ = (F ≫ b₁).hom)
    (hα₁ : IsInvertibleTransformation α₁) (a : C ⟶ C') (b₂ : D₁ ⟶ D')
    (w : F₁.hom ≫ b₂.hom = a.hom ≫ F'.hom)
    (hfin : ∀ z : D₁.obj _⦋0⦌, IsStronglyFinal
      ((overObjects.mapSquare a.hom b₂.hom w rfl).app _ (adj₁.counitObject z)))
    {b : D ⟶ D'} (hb : b₁ ≫ b₂ = b) {α : C.obj ⊗ Δ[1] ⟶ D'.obj} (hα : α₁ ≫ b₂.hom = α) :
    IsExchangeEquivalence adj adj' a b α := by
  subst hb hα
  have α₀ : ι₀ ≫ α₁ ≫ b₂.hom = (a ≫ F').hom := by
    rw [← Category.assoc, α₁₀]
    exact w
  have α₁' : ι₁ ≫ α₁ ≫ b₂.hom = (F ≫ b₁ ≫ b₂).hom := by
    rw [← Category.assoc, α₁₁]
    exact Category.assoc _ _ _
  obtain ⟨d, d₀, d₁, hd, -⟩ := exists_isExchangeMap_component adj adj' a (b₁ ≫ b₂)
    (α₁ ≫ b₂.hom) α₀ α₁'
  refine ⟨d, hd, (isInvertibleTransformation_iff_isIso (f := G ≫ a) (g := (b₁ ≫ b₂) ≫ G') d d₀
    d₁).2 fun y => ?_⟩
  let τ := homotopyNatTrans (f := F₁) (g := F ≫ b₁) α₁ α₁₀ α₁₁
  have : IsIso τ := NatTrans.isIso_iff_isIso_app τ |>.2 fun K => by
    obtain ⟨c, rfl⟩ := HomotopyCategory.mk_surjective K
    exact (isInvertibleTransformation_iff_isIso (f := F₁) (g := F ≫ b₁) α₁ α₁₀ α₁₁).1 hα₁ c
  have hi : HoCat.functor (F ≫ b₁) = HoCat.functor F ⋙ HoCat.functor b₁ :=
    (Operators.mapHomotopyCategory_congr_comp (f := F.hom) (g := b₁.hom) rfl).symm
  let i : HoCat.functor F₁ ≅ HoCat.functor F ⋙ HoCat.functor b₁ := asIso τ ≪≫ eqToIso hi
  have : (HoCat.functor b₁).IsEquivalence := isEquivalence_hoFunctor_map hb₁
  -- the image of the counit over the equivalence
  obtain ⟨ε₁, hε₁⟩ := exists_homMk_eq (E := D₁.obj) (x := F₁.hom.app _ (G.hom.app _ y))
    (y := b₁.hom.app _ y)
    (HoCat.component (f := F₁) (g := F ≫ b₁) α₁ α₁₀ α₁₁ (G.hom.app _ y) ≫
      (HoCat.functor b₁).map
        (adj.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk y)))
  have hε₁' : IsStronglyFinal (SSet.yonedaEquiv (overObjects.pointOfEdge ε₁)) := by
    refine (adj₁.isStronglyFinal_pointOfEdge_iff ε₁).2 ?_
    have h := isIso_homEquiv_map_counit adj.homotopyCategoryAdjunction
      adj₁.homotopyCategoryAdjunction (HoCat.functor b₁) i (HomotopyCategory.mk y)
    refine Eq.mpr (congrArg (fun m => IsIso (adj₁.homotopyCategoryAdjunction.homEquiv _ _ m))
      (hε₁.trans ?_)) h
    refine Eq.symm ((Category.assoc (τ.app _) ((eqToIso hi).hom.app _) _).trans ?_)
    exact eq_of_heq (heq_comp rfl rfl rfl HEq.rfl (eqToIso_hom_app_comp_heq hi _ _))
  -- its image under the square
  have hwy : b₂.hom.app _ (F₁.hom.app _ (G.hom.app _ y)) =
      F'.hom.app _ (a.hom.app _ (G.hom.app _ y)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app w (Opposite.op ⦋0⦌)) (G.hom.app _ y)
  let ε : Edge (F'.hom.app _ (a.hom.app _ (G.hom.app _ y))) ((b₁ ≫ b₂).hom.app _ y) :=
    (ε₁.map b₂.hom).ofEq hwy rfl
  have hε : IsStronglyFinal (SSet.yonedaEquiv (overObjects.pointOfEdge ε)) := by
    have hc := adj₁.isStronglyFinal_counitObject (b₁.hom.app _ y)
    obtain ⟨e⟩ := hε₁'.nonempty_edge (adj₁.counitObject (b₁.hom.app _ y))
    have h := (hfin (b₁.hom.app _ y)).of_edge_from ((hc.isInvertibleEdge hε₁' e).map
      (overObjects.mapSquare a.hom b₂.hom w rfl))
    rw [← SSet.yonedaEquiv_comp] at h
    exact (congrArg (fun φ => IsStronglyFinal (SSet.yonedaEquiv φ))
      (overObjects.pointOfEdge_mapSquare ε₁ ε rfl)).mp h
  refine (isIso_component_iff_isStronglyFinal adj adj' α₀ α₁' d₀ d₁ hd y ε ?_).2 hε
  let c := TwoCells.componentEdge (f := F₁) (g := F ≫ b₁) α₁ α₁₀ α₁₁ (G.hom.app _ y)
  let c' := TwoCells.componentEdge (f := a ≫ F') (g := F ≫ b₁ ≫ b₂) (α₁ ≫ b₂.hom) α₀ α₁'
    (G.hom.app _ y)
  have hc' : (c.map b₂.hom).ofEq hwy rfl = c' := Edge.ext rfl
  have h₁ : eqToHom (congrArg HomotopyCategory.mk hwy.symm) ≫
      HomotopyCategory.homMk (c.map b₂.hom).toTruncated = HomotopyCategory.homMk c'.toTruncated :=
    (eqToHom_comp_homMk (c.map b₂.hom) hwy (congrArg HomotopyCategory.mk hwy.symm)).trans
      (congrArg (fun e => HomotopyCategory.homMk (Edge.toTruncated e)) hc')
  have hb : HoCat.functor b₁ ⋙ HoCat.functor b₂ = HoCat.functor (b₁ ≫ b₂) :=
    Operators.mapHomotopyCategory_congr_comp rfl
  have h₂ : HomotopyCategory.homMk (ε₁.map b₂.hom).toTruncated =
      HomotopyCategory.homMk (c.map b₂.hom).toTruncated ≫ (HoCat.functor b₂).map
        ((HoCat.functor b₁).map
          (adj.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk y))) :=
    (congrArg (HoCat.functor b₂).map hε₁).trans ((HoCat.functor b₂).map_comp _ _)
  refine (eqToHom_comp_homMk (ε₁.map b₂.hom) hwy (congrArg HomotopyCategory.mk hwy.symm)).symm.trans
    ?_
  refine (congrArg (eqToHom _ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) h₁).trans (eq_of_heq (heq_comp rfl rfl rfl HEq.rfl
    (Functor.hcongr_hom hb
      (adj.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk y)))))

end InfinityCat.Adjunction
