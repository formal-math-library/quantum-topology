import Canon.Bordism.Higher.BoundaryTheory
import Canon.HigherCat.InvertibleTheories
import Canon.HigherCat.LaxArrow
import Canon.Lemmas.FurtherTheory.BordismLooping.InducedFunctor
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance

/-!
# Extensions of maps of `Γ`-objects by symmetric monoidal functors

A symmetric monoidal functor out of `A` extends a map `c : P ⟶ T` along `i : P ⟶ A` when its
restriction along `i` lies in the path component of `c`. Such functors are obtained from maps of
`Γ`-objects into a target with a levelwise weak equivalence from `T`.

## Main definitions

* `FurtherTheory.constPath A`: the map to the constant paths.

## Main results

* `FurtherTheory.isWeakEquivalence_precomp_app`: restriction along a levelwise weak equivalence.
* `FurtherTheory.π₀_mk_precomp_ev`: the restrictions along the two ends of a homotopy.
* `FurtherTheory.exists_symmMonoidalFunctor_of_map`: the functor that a map into `T'` gives.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FurtherTheory

variable {n : ℕ}

/-- The map of a `Γ`-object to its paths that gives the constant ones. -/
def constPath (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : A ⟶ pathGamma A where
  app m :=
    { app := fun K => pathSpace.const ((A.obj m).obj K)
      naturality := fun _ _ φ => (pathSpace.const_map ((A.obj m).map φ)).symm }
  naturality _ _ f := by
    ext K : 2
    exact (pathSpace.const_map ((A.map f).app K)).symm

/-- Both ends of a constant path are the point. -/
theorem constPath_ev (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (i : Fin 2) :
    constPath A ≫ pathGamma.ev A i = 𝟙 A := by
  ext m K : 4
  exact pathSpace.const_ev _ i

section Restriction

variable {A A' A'' T : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- Restricting along two maps is restricting along their composite. -/
theorem objMap_precomp_comp (f : A ⟶ A') (g : A' ⟶ A'') (Z : (symmMonoidalFun A'' T).Obj) :
    objMap (symmMonoidalFun.precomp f T) (objMap (symmMonoidalFun.precomp g T) Z) =
      objMap (symmMonoidalFun.precomp (f ≫ g) T) Z :=
  rfl

/-- Restricting the functor of a map gives the functor of the composite. -/
theorem objMap_precomp_ofNatTrans (f : A ⟶ A') (g : A' ⟶ T) :
    objMap (symmMonoidalFun.precomp f T) (symmMonoidalFun.ofNatTrans g) =
      symmMonoidalFun.ofNatTrans (f ≫ g) := by
  refine (coherentNat.precomp_ofNatTrans _ _).trans ?_
  unfold symmMonoidalFun.ofNatTrans
  congr 1

/-- The functor of a map, followed by another map, is the functor of the composite. -/
theorem postcompObj_ofNatTrans (f : A ⟶ A') (g : A' ⟶ T) :
    symmMonoidalFun.postcompObj g (symmMonoidalFun.ofNatTrans f) =
      symmMonoidalFun.ofNatTrans (f ≫ g) := by
  refine (coherentNat.postcomp_ofNatTrans _ _).trans ?_
  unfold symmMonoidalFun.ofNatTrans
  congr 1

/-- Restriction along a levelwise weak equivalence is a weak equivalence of spaces of symmetric
monoidal functors into a target with Kan levels. -/
theorem isWeakEquivalence_precomp_app (f : A ⟶ A')
    (hf : ∀ m K, IsWeakEquivalence ((f.app m).app K))
    (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K)) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((symmMonoidalFun.precomp f T).app K) :=
  HigherFusion.coherentNat.isWeakEquivalence_precomp (Functor.uncurry.map f ▷ _)
    (fun d => (hf d.1 d.2).tensor_right _) fun d => kT d.1 d.2

/-- The restrictions of one symmetric monoidal functor along the two ends of a homotopy lie in one
path component. -/
theorem π₀_mk_precomp_ev (β : A ⟶ pathGamma A') (Z : (symmMonoidalFun A' T).Obj)
    (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K)) :
    SSet.π₀.mk (X := (symmMonoidalFun A T).core)
        (objMap (symmMonoidalFun.precomp (β ≫ pathGamma.ev A' 0) T) Z) =
      SSet.π₀.mk (objMap (symmMonoidalFun.precomp (β ≫ pathGamma.ev A' 1) T) Z) := by
  have h := (isWeakEquivalence_precomp_app (constPath A')
    (fun m K => isWeakEquivalence_pathSpace_const _) kT (op (zeroIndex n))).bijective_mapπ₀.1
    (a₁ := SSet.π₀.mk (objMap (symmMonoidalFun.precomp (pathGamma.ev A' 0) T) Z))
    (a₂ := SSet.π₀.mk (objMap (symmMonoidalFun.precomp (pathGamma.ev A' 1) T) Z)) (by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      refine congrArg SSet.π₀.mk ?_
      refine (objMap_precomp_comp (constPath A') (pathGamma.ev A' 0) Z).trans
        (Eq.trans ?_ (objMap_precomp_comp (constPath A') (pathGamma.ev A' 1) Z).symm)
      rw [constPath_ev, constPath_ev])
  exact congrArg (SSet.mapπ₀ ((symmMonoidalFun.precomp β T).app (op (zeroIndex n)))) h

end Restriction

/-- A map `Z : A ⟶ T'` that extends `c : P ⟶ T` followed by a levelwise weak equivalence
`w : T ⟶ T'` up to homotopy comes from a symmetric monoidal functor from `A` to `T` that extends
`c`. -/
theorem exists_symmMonoidalFunctor_of_map {P A T T' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K))
    (kT' : ∀ m K, SSet.KanComplex ((T'.obj m).obj K)) {i : P ⟶ A} {c : P ⟶ T} (w : T ⟶ T')
    (hw : ∀ m K, IsWeakEquivalence ((w.app m).app K)) (Z : A ⟶ T') (β : P ⟶ pathGamma T')
    (hβ₀ : β ≫ pathGamma.ev T' 0 = i ≫ Z) (hβ₁ : β ≫ pathGamma.ev T' 1 = c ≫ w) :
    ∃ Φ : (symmMonoidalFun A T).Obj,
      SSet.π₀.mk (X := (symmMonoidalFun P T).core) (objMap (symmMonoidalFun.precomp i T) Φ) =
        SSet.π₀.mk (symmMonoidalFun.ofNatTrans c) ∧
      SSet.π₀.mk (X := (symmMonoidalFun A T').core) (symmMonoidalFun.postcompObj w Φ) =
        SSet.π₀.mk (symmMonoidalFun.ofNatTrans Z) := by
  obtain ⟨q, hq⟩ := (isWeakEquivalence_precomp_app w hw kT
    (op (zeroIndex n))).bijective_mapπ₀.2 (SSet.π₀.mk (symmMonoidalFun.ofNatTrans (𝟙 T)))
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective q
  rw [SSet.mapπ₀_mk] at hq
  refine ⟨objMap (symmMonoidalFun.precomp Z T) v, ?_, ?_⟩
  · have h₁ := π₀_mk_precomp_ev β v kT
    rw [hβ₀, hβ₁] at h₁
    refine h₁.trans ((congrArg (SSet.mapπ₀ ((symmMonoidalFun.precomp c T).app
      (op (zeroIndex n)))) hq).trans ?_)
    rw [SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk ((objMap_precomp_ofNatTrans c (𝟙 T)).trans
      (congrArg symmMonoidalFun.ofNatTrans (Category.comp_id c)))
  · have h := (isWeakEquivalence_precomp_app w hw kT' (op (zeroIndex n))).bijective_mapπ₀.1
      (a₁ := SSet.π₀.mk (symmMonoidalFun.postcompObj w v))
      (a₂ := SSet.π₀.mk (symmMonoidalFun.ofNatTrans (𝟙 T'))) (by
        rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
        exact (congrArg (SSet.mapπ₀ (symmMonoidalFun.postcomp T w)) hq).trans
          (congrArg SSet.π₀.mk ((postcompObj_ofNatTrans (𝟙 T) w).trans
            ((congrArg symmMonoidalFun.ofNatTrans ((Category.id_comp w).trans
              (Category.comp_id w).symm)).trans (objMap_precomp_ofNatTrans w (𝟙 T')).symm))))
    refine (congrArg (SSet.mapπ₀ ((symmMonoidalFun.precomp Z T').app (op (zeroIndex n))))
      h).trans ?_
    rw [SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk ((objMap_precomp_ofNatTrans Z (𝟙 T')).trans
      (congrArg symmMonoidalFun.ofNatTrans (Category.comp_id Z)))

end FurtherTheory

namespace HigherBord

variable {P A T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1} (i : P ⟶ A) (c : P ⟶ T)
  (G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ)))

/-- The functor `G` on homotopy categories is that of a morphism of symmetric monoidal
`(∞, 1)`-categories from `A` to `T` which extends `c : P ⟶ T` along `i : P ⟶ A` up to homotopy,
as one obtains from the universal property when `i` is a completion. A morphism into `T` is
represented, as usual, by a map `Z` into a symmetric monoidal Segal space `T'` with a levelwise
weak equivalence `w` from `T`; the homotopy `β` between `i ≫ Z` and `c ≫ w` is a map into the
paths in `T'`, so it is natural in `Γ` and in the level; and `G` followed by the functor of `w` is
the functor of `Z`. As `Z` and `w` are maps of `Γ`-objects, `G` is symmetric monoidal for the
structures that symmetric monoidal Segal spaces `A` and `T` give their homotopy categories. -/
def IsInducedBySymmetricMonoidalMap : Prop :=
  ∃ (T' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (w : T ⟶ T') (Z : A ⟶ T')
    (β : P ⟶ pathGamma T'),
    IsSymmetricMonoidal T' ∧ (∀ m K, IsWeakEquivalence ((w.app m).app K)) ∧
    β ≫ pathGamma.ev T' 0 = i ≫ Z ∧ β ≫ pathGamma.ev T' 1 = c ≫ w ∧
    Nonempty (G ⋙ hoCat.map (w.app (1 : ℕ)) ≅ hoCat.map (Z.app (1 : ℕ)))

variable {i c G} in
/-- The functor of a morphism of symmetric monoidal Segal spaces is symmetric monoidal, for all
structures that these spaces induce. -/
theorem IsInducedBySymmetricMonoidalMap.nonempty_braided
    (h : IsInducedBySymmetricMonoidalMap i c G)
    (hA : IsSymmetricMonoidal A) (hT : IsSymmetricMonoidal T)
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    [MonoidalCategory (hoCat (T.obj (1 : ℕ)))] [SymmetricCategory (hoCat (T.obj (1 : ℕ)))]
    (hsA : Nonempty (InducedComparisons A)) (hsT : Nonempty (InducedComparisons T)) :
    Nonempty G.Braided := by
  obtain ⟨T', w, Z, _, hT', hw, _, _, ⟨γ⟩⟩ := h
  exact FurtherTheory.nonempty_braided_of_comp_hoCat_map_iso hA hT hT' w hw Z γ hsA hsT

end HigherBord
