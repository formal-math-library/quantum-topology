import Canon.Lemmas.InfinityCat.ExchangeComposite
import Canon.Lemmas.InfinityCat.HoTwoCells
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeFinal

/-!
# Exchange maps of a square whose second source is changed along an equivalence

Let `F'` be an equivalence `E` followed by `F''`.  A commutative square with invertible exchange
map to `F'` gives one to `F''` by following its first side with `E`.  So base change for a
replacement of the source of a map gives base change for the map.

## Main results

* `InfinityCat.Adjunction.isExchangeEquivalence_of_target_equivalence`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- If `L'` is a fully faithful, essentially surjective `E` followed by `L''` and the adjunct of
`m` under `L'` is invertible, so is its adjunct under `L''`. -/
theorem isIso_homEquiv_of_equivalence_comp {C C' D : Type*} [Category C] [Category C']
    [Category D] {L' : C ⥤ D} {R' : D ⥤ C} {L'' : C' ⥤ D} {R'' : D ⥤ C'} (adj' : L' ⊣ R')
    (adj'' : L'' ⊣ R'') (E : C ⥤ C') [E.IsEquivalence] (i : L' ≅ E ⋙ L'') {x : C} {z : D}
    (m : L'.obj x ⟶ z) (hm : IsIso (adj'.homEquiv x z m)) :
    IsIso (adj''.homEquiv (E.obj x) z (i.inv.app x ≫ m)) := by
  let g := adj''.homEquiv (E.obj x) z (i.inv.app x ≫ m)
  have key : ∀ {c : C} (k : c ⟶ x),
      (adj''.homEquiv (E.obj c) z).symm (E.map k ≫ g) = i.inv.app c ≫ L'.map k ≫ m := fun k => by
    rw [adj''.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
    exact (i.inv.naturality_assoc k m)
  have inj : ∀ {c : C} (k k' : c ⟶ x), E.map k ≫ g = E.map k' ≫ g → k = k' := fun k k' h => by
    have h' := congrArg (adj''.homEquiv _ z).symm h
    rw [key, key, cancel_epi] at h'
    have h'' := congrArg (adj'.homEquiv _ z) h'
    rwa [adj'.homEquiv_naturality_left, adj'.homEquiv_naturality_left, cancel_mono] at h''
  let c := E.objPreimage (R''.obj z)
  let j : E.obj c ≅ R''.obj z := E.objObjPreimageIso _
  let f := adj'.homEquiv x z m
  let n : L'.obj c ⟶ z := i.hom.app c ≫ (adj''.homEquiv (E.obj c) z).symm j.hom
  let k : c ⟶ x := adj'.homEquiv c z n ≫ inv f
  have hk : L'.map k ≫ m = n := (adj'.homEquiv c z).injective (by
    rw [adj'.homEquiv_naturality_left]
    simp [k, f])
  have hkg : E.map k ≫ g = j.hom := (adj''.homEquiv (E.obj c) z).symm.injective (by
    rw [key, hk, Iso.inv_hom_id_app_assoc])
  refine ⟨j.inv ≫ E.map k, ?_, ?_⟩
  · let l : x ⟶ x := E.preimage (g ≫ j.inv ≫ E.map k)
    have hl : E.map l = g ≫ j.inv ≫ E.map k := E.map_preimage _
    have : l = 𝟙 x := inj l (𝟙 x) (by
      rw [hl, E.map_id, Category.id_comp, Category.assoc, Category.assoc, hkg, Iso.inv_hom_id,
        Category.comp_id])
    exact hl.symm.trans (this ▸ E.map_id x)
  · rw [Category.assoc]
    exact (congrArg (j.inv ≫ ·) hkg).trans j.inv_hom_id

namespace Adjunction

open TwoCells

attribute [local instance] Adjunction.quasicategory_obj

variable {C D C₁ C₂ D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {E : C₁ ⟶ C₂} {F₂ : C₂ ⟶ D'}
  {G₁ : D' ⟶ C₁} {G₂ : D' ⟶ C₂}

/-- **A square with invertible exchange map to `E ≫ F₂`** gives one to `F₂`, its first side
followed by the equivalence `E`. -/
theorem isExchangeEquivalence_of_target_equivalence (adj : InfinityCat.Adjunction F G)
    {F₁ : C₁ ⟶ D'} (adj₁ : InfinityCat.Adjunction F₁ G₁) (adj₂ : InfinityCat.Adjunction F₂ G₂)
    (hF : E ≫ F₂ = F₁) (hE : IsEquivalence E.hom) (a : C ⟶ C₁) (b : D ⟶ D')
    (w : F.hom ≫ b.hom = a.hom ≫ F₁.hom)
    (h : IsExchangeEquivalence adj adj₁ a b (fst _ Δ[1] ≫ (a ≫ F₁).hom)) :
    IsExchangeEquivalence adj adj₂ (a ≫ E) b (fst _ Δ[1] ≫ ((a ≫ E) ≫ F₂).hom) := by
  subst hF
  refine adj.isExchangeEquivalence_of_isStronglyFinal adj₂ (a ≫ E) b
    (w.trans (Category.assoc _ _ _).symm) fun y => ?_
  let ε : Edge ((E ≫ F₂).hom.app _ (a.hom.app _ (G.hom.app _ y))) (b.hom.app _ y) :=
    ((adj.counitArrow y).map b.hom).ofEq
      (ConcreteCategory.congr_hom (NatTrans.congr_app w (Opposite.op ⦋0⦌)) (G.hom.app _ y)) rfl
  let ε₂ : Edge (F₂.hom.app _ ((a ≫ E).hom.app _ (G.hom.app _ y))) (b.hom.app _ y) :=
    ε.ofEq rfl rfl
  have h₁ := adj.isStronglyFinal_mapSquare_counitObject adj₁ a b w h y
  rw [counitObject_eq_pointOfEdge, ← SSet.yonedaEquiv_comp,
    overObjects.pointOfEdge_mapSquare (adj.counitArrow y) ε rfl,
    adj₁.isStronglyFinal_pointOfEdge_iff ε] at h₁
  rw [counitObject_eq_pointOfEdge, ← SSet.yonedaEquiv_comp,
    overObjects.pointOfEdge_mapSquare (adj.counitArrow y) ε₂ rfl,
    adj₂.isStronglyFinal_pointOfEdge_iff ε₂]
  have : (HoCat.functor E).IsEquivalence := isEquivalence_hoFunctor_map hE
  have hi : HoCat.functor (E ≫ F₂) = HoCat.functor E ⋙ HoCat.functor F₂ :=
    (Operators.mapHomotopyCategory_congr_comp (f := E.hom) (g := F₂.hom) rfl).symm
  have := isIso_homEquiv_of_equivalence_comp adj₁.homotopyCategoryAdjunction
    adj₂.homotopyCategoryAdjunction (HoCat.functor E) (eqToIso hi)
    (x := HomotopyCategory.mk (a.hom.app _ (G.hom.app _ y)))
    (z := HomotopyCategory.mk (b.hom.app _ y)) (HomotopyCategory.homMk ε.toTruncated) h₁
  refine (congrArg (fun t => IsIso (adj₂.homotopyCategoryAdjunction.homEquiv _ _ t)) ?_).mp this
  exact eq_of_heq (eqToIso_hom_app_comp_heq hi.symm _ _)

end Adjunction

end InfinityCat
