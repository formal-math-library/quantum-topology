import Canon.InfinityCat.CommutativeModules
import Canon.Lemmas.InfinityCat.SemiInertPush

/-!
# The domain of a module simplex as a nerve

For a chain `σ` of pointed finite sets, the simplicial set of semi-inert maps out of the chain,
on which a simplex of modules over commutative algebras is defined, is the nerve of the category
of semi-inert maps out of the members of `σ`.

## Main definitions

* `InfinityCat.SemiInertOver.toDomain`, `InfinityCat.SemiInertOver.ofDomain`: the two maps.

## Main results

* `InfinityCat.SemiInertOver.ofDomain_toDomain`, `InfinityCat.SemiInertOver.toDomain_ofDomain`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

theorem FinPtd.IsSemiInert.eqToHom_comp {m m' k : FinPtd.{w}} (e : m' = m) {f : m ⟶ k}
    (hf : FinPtd.IsSemiInert f) : FinPtd.IsSemiInert (eqToHom e ≫ f) := by
  subst e
  rwa [eqToHom_refl, Category.id_comp]

namespace SemiInertOver

variable {n : ℕ} {σ : ComposableArrows FinPtd.{w} n}

variable (σ) in
/-- A semi-inert map over a chain as a semi-inert map. -/
def toArrows : SemiInertOver σ ⥤ FinPtd.SemiInertArrow.{w} where
  obj a := ⟨Arrow.mk a.obj.hom, a.property⟩
  map g := ObjectProperty.homMk (Arrow.homMk (σ.map g.hom.left) g.hom.right g.hom.w)
  map_id _ := ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ (σ.map_id _) rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ (σ.map_comp _ _) rfl)

variable (σ) in
/-- The positions along a chain of semi-inert maps, as a simplex. -/
def toSimplex : nerve (SemiInertOver σ) ⟶ Δ[n] where
  app m := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k ↦ lev ((x : ComposableArrows (SemiInertOver σ) m.unop.len).obj k), fun _ _ h ↦
      leOfHom ((x : ComposableArrows (SemiInertOver σ) m.unop.len).map (homOfLE h)).hom.left⟩)
  naturality _ _ _ := rfl

variable (σ) in
/-- The nerve of the semi-inert maps over a chain maps to the domain of module simplices. -/
noncomputable def toDomain : nerve (SemiInertOver σ) ⟶
    (matchedPairs (yonedaEquiv.symm σ : Δ[n] ⟶ NFin.{w}) semiInertArrows.source : SSet.{w}) :=
  Subcomplex.lift (lift (toSimplex σ) (nerveMap (toArrows σ))) (by
    rintro m - ⟨x, rfl⟩
    refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun k l f ↦ heq_of_eq ?_
    exact congrArg σ.map (Subsingleton.elim _ _))

/-- The semi-inert map over the chain of a simplex of the domain at a position. -/
def domainObj {m : ℕ} (θ : Fin (m + 1) →o Fin (n + 1))
    (s : ComposableArrows FinPtd.SemiInertArrow.{w} m)
    (h : ∀ k, σ.obj (θ k) = (s.obj k).obj.left) (k : Fin (m + 1)) : SemiInertOver σ :=
  ⟨{ left := θ k, right := (s.obj k).obj.right, hom := eqToHom (h k) ≫ (s.obj k).obj.hom },
    FinPtd.IsSemiInert.eqToHom_comp (h k) (s.obj k).property⟩

/-- A simplex of the domain as a chain of semi-inert maps over the chain. -/
def domainFunctor {m : ℕ} (θ : Fin (m + 1) →o Fin (n + 1))
    (s : ComposableArrows FinPtd.SemiInertArrow.{w} m)
    (h : θ.monotone.functor ⋙ σ = s ⋙ ObjectProperty.ι _ ⋙ Arrow.leftFunc) :
    ComposableArrows (SemiInertOver σ) m where
  obj := domainObj θ s (Functor.congr_obj h)
  map {k l} f := ObjectProperty.homMk
    { left := homOfLE (θ.monotone (leOfHom f))
      right := (s.map f).hom.right
      w := by
        have e : σ.map (homOfLE (θ.monotone (leOfHom f))) ≫ eqToHom (Functor.congr_obj h l) =
            eqToHom (Functor.congr_obj h k) ≫ (s.map f).hom.left :=
          (congrArg (· ≫ eqToHom _) (Functor.congr_hom h f)).trans (by
            rw [Category.assoc, Category.assoc]
            erw [eqToHom_trans, eqToHom_refl, Category.comp_id]
            rfl)
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (s.obj l).obj.hom) e).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Arrow.w (s.map f).hom)).trans
            (Category.assoc _ _ _).symm))) }
  map_id k := ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
    (congrArg (fun g ↦ g.hom.right) (s.map_id k)))
  map_comp f g := ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
    (congrArg (fun g ↦ g.hom.right) (s.map_comp f g)))

variable (σ) in
/-- The domain of module simplices over a chain maps to the nerve of the semi-inert maps over
it. -/
def ofDomain : (matchedPairs (yonedaEquiv.symm σ : Δ[n] ⟶ NFin.{w}) semiInertArrows.source :
    SSet.{w}) ⟶ nerve (SemiInertOver σ) where
  app _ := ↾fun p ↦ domainFunctor (stdSimplex.asOrderHom p.1.1) p.1.2 p.2
  naturality _ _ _ := rfl

theorem mk_eqToHom_comp {m m' k : FinPtd.{w}} (e : m' = m) (f : m ⟶ k) :
    Arrow.mk (eqToHom e ≫ f) = Arrow.mk f := by
  subst e
  simp

theorem eqToHom_arrow_left {a b : Arrow FinPtd.{w}} (e : a = b) :
    (eqToHom e).left = eqToHom (congrArg (fun x : Arrow FinPtd.{w} ↦ x.left) e) := by
  subst e
  rfl

theorem eqToHom_arrow_right {a b : Arrow FinPtd.{w}} (e : a = b) :
    (eqToHom e).right = eqToHom (congrArg (fun x : Arrow FinPtd.{w} ↦ x.right) e) := by
  subst e
  rfl

variable (σ) in
theorem ofDomain_toDomain : ofDomain σ ≫ toDomain σ = 𝟙 _ := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext ?_
  refine Prod.ext ?_ ?_
  · exact stdSimplex.ext _ _ fun _ ↦ rfl
  refine CategoryTheory.Functor.ext (fun k ↦ ObjectProperty.FullSubcategory.ext
    (mk_eqToHom_comp _ _)) fun k l f ↦ ?_
  refine (ObjectProperty.ι _).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  refine Arrow.hom_ext _ _ ?_ ?_
  · rw [Arrow.comp_left, Arrow.comp_left, eqToHom_arrow_left, eqToHom_arrow_left]
    exact Functor.congr_hom p.2 f
  · rw [Arrow.comp_right, Arrow.comp_right, eqToHom_arrow_right, eqToHom_arrow_right]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (σ) in
theorem ofDomain_toSimplex : ofDomain σ ≫ toSimplex σ =
    (matchedPairs (SSet.yonedaEquiv.symm σ : Δ[n] ⟶ NFin.{w}) semiInertArrows.source).ι ≫
      fst _ _ := by
  have h : toDomain σ ≫ (matchedPairs (SSet.yonedaEquiv.symm σ : Δ[n] ⟶ NFin.{w})
      semiInertArrows.source).ι ≫ fst _ _ = toSimplex σ := by
    rfl
  exact (congrArg (ofDomain σ ≫ ·) h).symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (ofDomain_toDomain σ)).trans (Category.id_comp _)))

variable (σ) in
theorem ofDomain_toArrows : ofDomain σ ≫ nerveMap (toArrows σ) =
    (matchedPairs (SSet.yonedaEquiv.symm σ : Δ[n] ⟶ NFin.{w}) semiInertArrows.source).ι ≫
      snd _ semiInertArrows.{w} := by
  have h : toDomain σ ≫ (matchedPairs (SSet.yonedaEquiv.symm σ : Δ[n] ⟶ NFin.{w})
      semiInertArrows.source).ι ≫ snd _ semiInertArrows.{w} = nerveMap (toArrows σ) := by
    rfl
  exact (congrArg (ofDomain σ ≫ ·) h).symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (ofDomain_toDomain σ)).trans (Category.id_comp _)))

variable (σ) in
theorem toDomain_ofDomain : toDomain σ ≫ ofDomain σ = 𝟙 _ := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) fun k l f ↦ ?_
  · exact ObjectProperty.FullSubcategory.ext (congrArg (Comma.mk _ _) (Category.id_comp _))
  · refine (ObjectProperty.ι _).map_injective ?_
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    refine CommaMorphism.ext (Subsingleton.elim _ _) ?_
    rw [Comma.comp_right, Comma.comp_right, Comma.eqToHom_right, Comma.eqToHom_right]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end SemiInertOver

end InfinityCat
