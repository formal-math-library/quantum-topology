import Canon.Lemmas.InfinityCat.CommutativeModules.Keep
import Canon.Lemmas.InfinityCat.CommutativeModules.PairFamily
import Canon.Lemmas.InfinityCat.KanExtension.ReflectivePairing

/-!
# Semi-inert maps along a functor to pointed finite sets

For a functor `γ` from a category `J` to pointed finite sets, the semi-inert maps out of its values
form a category.  Its nerve is the domain of the families of maps that give maps from the nerve of
`J` to modules over commutative algebras, and the null maps are reflective in it (Lurie, *Higher
algebra*, Construction 3.3.3.1).

## Main definitions and results

* `InfinityCat.SemiInertAlong γ`: the category, with `base`, `toArrows` and `ofPairs`.
* `InfinityCat.SemiInertAlong.existsUnique_forgetImage`: the reflection of the null maps.
* `InfinityCat.SemiInertAlong.exists_ofFamily`: maps to modules from families.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The semi-inert maps out of the values of a functor to pointed finite sets. -/
abbrev SemiInertAlong {J : Type u} [Category.{0} J] (γ : J ⥤ FinPtd.{u}) : Type u :=
  ObjectProperty.FullSubcategory fun a : Comma γ (𝟭 FinPtd.{u}) ↦ FinPtd.IsSemiInert a.hom

namespace SemiInertAlong

variable {J : Type u} [Category.{0} J] (γ : J ⥤ FinPtd.{u})

/-- The functor, as a map to the nerve of pointed finite sets. -/
abbrev chain : nerve J ⟶ NFin.{u} :=
  nerveMap γ

/-- The objects at which the maps start. -/
abbrev base : SemiInertAlong γ ⥤ J :=
  ObjectProperty.ι _ ⋙ Comma.fst _ _

/-- The maps as semi-inert maps. -/
def toArrows : SemiInertAlong γ ⥤ FinPtd.SemiInertArrow.{u} where
  obj a := ⟨Arrow.mk a.obj.hom, a.property⟩
  map g := ObjectProperty.homMk (Arrow.homMk (γ.map g.hom.left) g.hom.right g.hom.w)
  map_id _ := ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ (γ.map_id _) rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ (γ.map_comp _ _) rfl)

/-- The targets of the maps. -/
abbrev target : SemiInertAlong γ ⥤ FinPtd.{u} :=
  ObjectProperty.ι _ ⋙ Comma.snd _ _

/-- The targets, as a map to the nerve of pointed finite sets. -/
abbrev ends : nerve (SemiInertAlong γ) ⟶ NFin.{u} :=
  nerveMap (target γ)

variable {γ}

/-- A chain of objects and one of semi-inert maps out of their values, as a chain of their
category. -/
def pairFunctor {m : ℕ} (x : ComposableArrows J m)
    (s : ComposableArrows FinPtd.SemiInertArrow.{u} m)
    (h : x ⋙ γ = s ⋙ ObjectProperty.ι _ ⋙ Arrow.leftFunc) :
    ComposableArrows (SemiInertAlong γ) m where
  obj k := ⟨{ left := x.obj k
              right := (s.obj k).obj.right
              hom := eqToHom (Functor.congr_obj h k) ≫ (s.obj k).obj.hom },
    FinPtd.IsSemiInert.eqToHom_comp (Functor.congr_obj h k) (s.obj k).property⟩
  map {k l} f := ObjectProperty.homMk
    { left := x.map f
      right := (s.map f).hom.right
      w := by
        have e : γ.map (x.map f) ≫ eqToHom (Functor.congr_obj h l) =
            eqToHom (Functor.congr_obj h k) ≫ (s.map f).hom.left :=
          (congrArg (· ≫ eqToHom _) (Functor.congr_hom h f)).trans (by
            rw [Category.assoc, Category.assoc]
            erw [eqToHom_trans, eqToHom_refl, Category.comp_id]
            rfl)
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (s.obj l).obj.hom) e).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Arrow.w (s.map f).hom)).trans
            (Category.assoc _ _ _).symm))) }
  map_id k := ObjectProperty.hom_ext _ (CommaMorphism.ext (x.map_id k)
    (congrArg (fun g ↦ g.hom.right) (s.map_id k)))
  map_comp f g := ObjectProperty.hom_ext _ (CommaMorphism.ext (x.map_comp f g)
    (congrArg (fun g ↦ g.hom.right) (s.map_comp f g)))

variable (γ)

/-- The domain of families of modules maps to the nerve of the semi-inert maps. -/
def ofPairs : (matchedPairs (chain γ) semiInertArrows.source : SSet.{u}) ⟶
    nerve (SemiInertAlong γ) where
  app _ := ↾fun p ↦ pairFunctor p.1.1 p.1.2 p.2
  naturality _ _ _ := rfl

theorem ofPairs_toArrows : ofPairs γ ≫ nerveMap (toArrows γ) =
    (matchedPairs (chain γ) semiInertArrows.source).ι ≫ snd _ semiInertArrows.{u} := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  refine CategoryTheory.Functor.ext (fun k ↦ ObjectProperty.FullSubcategory.ext
    (SemiInertOver.mk_eqToHom_comp _ _)) fun k l f ↦ ?_
  refine (ObjectProperty.ι _).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  refine Arrow.hom_ext _ _ ?_ ?_
  · rw [Arrow.comp_left, Arrow.comp_left, SemiInertOver.eqToHom_arrow_left,
      SemiInertOver.eqToHom_arrow_left]
    exact Functor.congr_hom p.2 f
  · rw [Arrow.comp_right, Arrow.comp_right, SemiInertOver.eqToHom_arrow_right,
      SemiInertOver.eqToHom_arrow_right]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A chain of semi-inert maps is given by its objects and its semi-inert maps. -/
theorem ofPairs_app {m : SimplexCategoryᵒᵖ} (z : (nerve (SemiInertAlong γ)).obj m) :
    (ofPairs γ).app m ⟨((nerveMap (base γ)).app m z, (nerveMap (toArrows γ)).app m z), rfl⟩ =
      z := by
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) fun k l f ↦ ?_
  · exact ObjectProperty.FullSubcategory.ext (congrArg (Comma.mk _ _) (Category.id_comp _))
  · refine (ObjectProperty.ι _).map_injective ?_
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    refine CommaMorphism.ext ?_ ?_
    · rw [Comma.comp_left, Comma.comp_left, Comma.eqToHom_left, Comma.eqToHom_left]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · rw [Comma.comp_right, Comma.comp_right, Comma.eqToHom_right, Comma.eqToHom_right]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {γ}

/-! ### The reflection of the null maps -/

/-- The null map obtained by forgetting the image. -/
noncomputable def forgetImage (a : SemiInertAlong γ) : SemiInertAlong γ :=
  ⟨{ left := a.obj.left, right := FinPtd.keepObj (fun z ↦ ∀ i, a.obj.hom i ≠ some z),
     hom := fun _ ↦ none }, FinPtd.IsNull.isSemiInert fun _ ↦ rfl⟩

/-- The image is forgotten. -/
theorem comp_toKeep (a : SemiInertAlong γ) :
    a.obj.hom ≫ FinPtd.toKeep (fun z ↦ ∀ i, a.obj.hom i ≠ some z) = fun _ ↦ none := by
  funext i
  change (a.obj.hom i).bind _ = none
  cases h : a.obj.hom i with
  | none => rfl
  | some z => exact FinPtd.toKeep_of_not (fun z ↦ ∀ j, a.obj.hom j ≠ some z) fun hz ↦ hz i h

/-- The arrow to it. -/
noncomputable def toForgetImage (a : SemiInertAlong γ) : a ⟶ forgetImage a :=
  ObjectProperty.homMk
    { left := 𝟙 _
      right := FinPtd.toKeep _
      w := ((congrArg (· ≫ _) (γ.map_id _)).trans (Category.id_comp _)).trans
        (comp_toKeep a).symm }

/-- Forgetting the image is a reflection among the null maps. -/
theorem isReflection_toForgetImage (a : SemiInertAlong γ) :
    Reflective.IsReflection (fun b : SemiInertAlong γ ↦ FinPtd.IsNull b.obj.hom)
      (toForgetImage a) := by
  refine ⟨fun _ ↦ rfl, fun {c} hc g ↦ ?_⟩
  have hw : γ.map g.hom.left ≫ c.obj.hom = a.obj.hom ≫ g.hom.right := g.hom.w
  have hnull : γ.map g.hom.left ≫ c.obj.hom = fun _ ↦ none := by
    funext i
    change ((γ.map g.hom.left) i).bind c.obj.hom = none
    cases (γ.map g.hom.left) i with
    | none => rfl
    | some y => exact hc y
  obtain ⟨t, ht, huniq⟩ := FinPtd.existsUnique_toKeep (fun z ↦ ∀ i, a.obj.hom i ≠ some z)
    g.hom.right fun z hz ↦ by
      obtain ⟨i, hi⟩ := not_forall_not.1 hz
      have h := congrFun (hw.symm.trans hnull) i
      change (a.obj.hom i).bind g.hom.right = none at h
      rwa [hi] at h
  refine ⟨ObjectProperty.homMk
    { left := g.hom.left
      right := t
      w := by
        refine hnull.trans ?_
        funext i
        rfl },
    ObjectProperty.hom_ext _ (CommaMorphism.ext (Category.id_comp _) ht), fun s hs ↦ ?_⟩
  refine ObjectProperty.hom_ext _ (CommaMorphism.ext ?_ ?_)
  · exact (Category.id_comp _).symm.trans (congrArg (fun f : a ⟶ c ↦ f.hom.left) hs)
  · exact huniq _ (congrArg (fun f : a ⟶ c ↦ f.hom.right) hs)

/-! ### Maps to modules -/

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- **A map on semi-inert maps gives a map to modules.** -/
theorem exists_ofFamily (a : nerve J ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}))
    (G : nerve (SemiInertAlong γ) ⟶ C) (hG : G ≫ q = ends γ)
    (hnull : ∀ d (z : (nerve (SemiInertAlong γ)).obj d),
      (nerveMap (toArrows γ)).app d z ∈ semiInertArrows.null.obj d →
        G.app d z = (algebraEval q).app d
          (a.app d ((nerveMap (base γ)).app d z), (ends γ).app d z))
    (hinert : ∀ (t : (nerve J) _⦋0⦌) (z : (nerve (SemiInertAlong γ)) _⦋1⦌),
      (nerveMap (base γ)).app _ z = (nerve J).σ 0 t →
        NFin.IsInertEdge ((ends γ).app _ z) → IsCoCartesianEdge q (G.app _ z)) :
    ∃ φ : nerve J ⟶ commutativeModules q, φ ≫ commutativeModules.toFinPointed q = chain γ ∧
      φ ≫ commutativeModules.toAlgebras q = a ∧
      ∀ d (z : (nerve (SemiInertAlong γ)).obj d) hz, commutativeModules.value
        (φ.app d ((nerveMap (base γ)).app d z)) ((nerveMap (toArrows γ)).app d z) hz =
          G.app d z := by
  have h₂ : ∀ d (p : (matchedPairs (chain γ) semiInertArrows.source : SSet.{u}).obj d),
      (nerveMap (toArrows γ)).app d ((ofPairs γ).app d p) = p.1.2 := fun d p ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (ofPairs_toArrows γ) d) p
  have h₃ : ∀ d (p : (matchedPairs (chain γ) semiInertArrows.source : SSet.{u}).obj d),
      (ends γ).app d ((ofPairs γ).app d p) = semiInertArrows.target.app d p.1.2 :=
    fun d p ↦ (congrArg (semiInertArrows.target.app d) (h₂ d p) :)
  obtain ⟨φ, h₁, h₄, h₅⟩ := commutativeModules.exists_ofPairs (q := q) (chain γ) a
    (ofPairs γ ≫ G) (by
      rw [Category.assoc, hG]
      exact SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun p ↦ h₃ d p)
    (fun d p hp ↦ (hnull d _ ((congrArg (· ∈ semiInertArrows.null.obj d) (h₂ d p)).mpr hp)).trans
      (congrArg (fun t ↦ (algebraEval q).app d (a.app d p.1.1, t)) (h₃ d p)))
    fun t p hp hi ↦ hinert t _ hp ((congrArg NFin.IsInertEdge (h₃ _ p)).mpr hi)
  exact ⟨φ, h₁, h₄, fun d z hz ↦ (h₅ d _ _ hz rfl).trans (congrArg (G.app d) (ofPairs_app γ z))⟩

end SemiInertAlong

end InfinityCat
