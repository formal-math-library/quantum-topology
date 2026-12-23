import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.TheoremA
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Small

/-!
# Sections over small categories of any universe

A category that is small and locally small for a universe is isomorphic to a small category of this
universe. So sections of the diagrams on the latter give sections of the diagrams on the former.

* `FurtherProofs.MultifusionClassification.nonempty_smallSections`
-/

universe u v w p

open CategoryTheory HigherFusion

noncomputable section

namespace FurtherProofs.MultifusionClassification

/-- A small category isomorphic to a category that is small and locally small. -/
def Shrunk (P : Type p) [Small.{u} P] : Type u := Shrink.{u} P

namespace Shrunk

variable (P : Type p) [SmallCategory P] [Small.{u} P] [LocallySmall.{u} P]

instance : SmallCategory (Shrunk.{u} P) where
  Hom x y := Shrink.{u} ((equivShrink P).symm x ⟶ (equivShrink P).symm y)
  id _ := equivShrink _ (𝟙 _)
  comp f g := equivShrink _ ((equivShrink _).symm f ≫ (equivShrink _).symm g)

/-- The isomorphism to the category. -/
def out : Shrunk.{u} P ⥤ P where
  obj x := (equivShrink P).symm x
  map f := (equivShrink _).symm f
  map_id _ := Equiv.symm_apply_apply _ _
  map_comp _ _ := Equiv.symm_apply_apply _ _

/-- The isomorphism from the category. -/
def into : P ⥤ Shrunk.{u} P where
  obj x := equivShrink P x
  map {x y} f := equivShrink _ (eqToHom ((equivShrink P).symm_apply_apply x) ≫ f ≫
    eqToHom ((equivShrink P).symm_apply_apply y).symm)
  map_id x := congrArg (equivShrink _) (by simp)
  map_comp {x y z} f g := congrArg (equivShrink _) (by simp)

theorem into_out : into.{u} P ⋙ out P = 𝟭 P :=
  CategoryTheory.Functor.ext (equivShrink P).symm_apply_apply
    fun _ _ _ => Equiv.symm_apply_apply _ _

instance : (out.{u} P).Faithful where
  map_injective h := (equivShrink _).symm.injective h

theorem out_into_obj (x : Shrunk.{u} P) : (out P ⋙ into P).obj x = x :=
  (equivShrink P).apply_symm_apply x

theorem out_into : out.{u} P ⋙ into P = 𝟭 (Shrunk.{u} P) :=
  CategoryTheory.Functor.ext (out_into_obj P) fun x y f => by
    apply (out P).map_injective
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Equiv.symm_apply_apply _ _

variable {P}

/-- The category is contractible if the other one is. -/
theorem contracts (hP : Contracts P) : Contracts (Shrunk.{u} P) :=
  hP.of_equivalence (CategoryTheory.Equivalence.mk (into P) (out P) (eqToIso (into_out P).symm)
    (eqToIso (out_into P)))

variable {Q : Type p} [SmallCategory Q] [Small.{u} Q] [LocallySmall.{u} Q] {V : Type w}
  [Category.{v} V]

/-- Functors between the categories as functors between the other ones. -/
abbrev conj (r : Q ⥤ P) : Shrunk.{u} Q ⥤ Shrunk.{u} P := out Q ⋙ r ⋙ into P

/-- Natural transformations between functors on the categories as ones on the other ones. -/
def conjHom {F : P ⥤ V} {G : Q ⥤ V} {r : Q ⥤ P} (η : r ⋙ F ⟶ G) :
    conj.{u} r ⋙ out P ⋙ F ⟶ out Q ⋙ G :=
  eqToHom (congrArg (fun t => out Q ⋙ r ⋙ t ⋙ F) (into_out P)) ≫ Functor.whiskerLeft (out Q) η

theorem conjHom_app {F : P ⥤ V} {G : Q ⥤ V} {r : Q ⥤ P} (η : r ⋙ F ⟶ G) (q : Shrunk.{u} Q) :
    (conjHom.{u} η).app q = eqToHom (congrArg F.obj (Functor.congr_obj (into_out P) _)) ≫
      η.app ((out Q).obj q) := by
  simp [conjHom]

end Shrunk

/-- Sections are restricted in the same way along equal functors. -/
theorem Sections.map_congr {V : Type w} [Category.{v} V] {θ : IdInvolution V} (S : Sections.{u} θ)
    {P Q : Type u} [SmallCategory P] [SmallCategory Q] (hP : Contracts P) (hQ : Contracts Q)
    {F : P ⥤ V} {G : Q ⥤ V} {r r' : Q ⥤ P} {η : r ⋙ F ⟶ G} {η' : r' ⋙ F ⟶ G} (h : r = r')
    (hη : ∀ q, η.app q = eqToHom (congrArg F.obj (Functor.congr_obj h q)) ≫ η'.app q) :
    S.map hP hQ r η = S.map hP hQ r' η' := by
  subst h
  congr 1
  ext q
  simpa using hη q

/-- Sections of small categories give sections of small categories in any universe. -/
theorem nonempty_smallSections {V : Type w} [Category.{v} V] {θ : IdInvolution V}
    (S : Sections.{u} θ) : Nonempty (SmallSections.{u, v, w, p} θ) :=
  ⟨{  obj := fun {P} _ _ _ hP F => S.obj (Shrunk.contracts.{u} hP) (Shrunk.out P ⋙ F)
      map := fun hP hQ _ _ r η => S.map (Shrunk.contracts hP) (Shrunk.contracts hQ)
        (Shrunk.conj r) (Shrunk.conjHom η)
      const := fun {P} _ _ _ hP _ _ c => S.const (Shrunk.contracts hP)
        (Functor.whiskerLeft (Shrunk.out P) c)
      map_id := fun {P} _ _ _ hP F =>
        (S.map_congr _ _ (Shrunk.out_into P) fun q => by simp [Shrunk.conjHom_app]).trans
          (S.map_id _ _)
      map_comp := fun {P Q R} _ _ _ _ _ _ _ _ _ hP hQ hR F G H r η s ζ =>
        (S.map_comp _ _ _ _ _ _ _).trans <| S.map_congr _ _
          (congrArg (fun t => Shrunk.out R ⋙ s ⋙ t ⋙ r ⋙ Shrunk.into P) (Shrunk.into_out Q))
          fun q => by
            have h := eqToHom_naturality η.app
              (Functor.congr_obj (Shrunk.into_out.{u} Q) (s.obj ((Shrunk.out R).obj q)))
            simp only [Functor.id_obj, Functor.comp_obj] at h
            simp [Shrunk.conjHom_app, reassoc_of% h]
      comp_const := fun {P} _ _ _ hP F X Y f c => S.comp_const _ _ _
      const_map := fun {P Q} _ _ _ _ _ _ hP hQ F G X c r η =>
        (S.const_map _ _ _ _ _).trans <| congrArg (S.const _) <| by
          ext q
          have h := eqToHom_naturality c.app
            (Functor.congr_obj (Shrunk.into_out.{u} P) (r.obj ((Shrunk.out Q).obj q)))
          simp only [Functor.id_obj, Functor.comp_obj] at h
          simp [Shrunk.conjHom_app, reassoc_of% h]
      map_onFunctor := fun {P} _ _ _ hP F =>
        (S.map_congr _ _ (Shrunk.out_into P) fun q => by simp [Shrunk.conjHom_app, onFunctor]).trans
          (S.map_onFunctor _ _) }⟩

end FurtherProofs.MultifusionClassification
