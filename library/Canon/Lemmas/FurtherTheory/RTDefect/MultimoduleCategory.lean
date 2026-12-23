/-
The category of cyclic multimodules.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.MultimoduleMap

/-!
# The category of cyclic multimodules

The cyclic multimodules over a list of signed algebras of a ribbon category form a category, whose
morphisms respect the actions and the rotations.  Along an equivalence of ribbon categories it is
equivalent to that of the images of the algebras.

## Main definitions

* `FurtherTheory.RTDefect.CyclicMultimodule.Hom`: the morphisms.
* `FurtherTheory.RTDefect.CyclicMultimodule.isoMk`: isomorphisms.
* `FurtherTheory.RTDefect.CyclicMultimodule.mapFunctor`: the images under a ribbon functor.

## Main results

* `FurtherTheory.RTDefect.CyclicMultimodule.isEquivalence_mapFunctor`: the equivalence.
-/

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal

noncomputable section

universe u v w v' w' t

namespace FurtherTheory.RTDefect.CyclicMultimodule

section Category

variable {k : Type u} [CommRing k] {B : LinearRibbonCat.{v, w} k} {L : Type t} {alg : L → Mon B.Obj}
  {n : ℕ} {list : Fin n → L × ℤˣ}

/-- A morphism of cyclic multimodules respects the actions and the rotations. -/
@[ext]
structure Hom (M N : CyclicMultimodule B alg list) where
  /-- The morphism of the objects. -/
  hom : M.obj ⟶ N.obj
  act_comp (i : Fin n) : (M.act i rfl).smul ≫ hom = _ ◁ hom ≫ (N.act i rfl).smul
  rotation_comp (p : ℕ) (hp : p ≤ n) (h : ∀ i, list ((finRotate n ^ p) i) = list i) :
    (M.rotation p hp h).hom ≫ hom = hom ≫ (N.rotation p hp h).hom

@[simps]
instance : Category (CyclicMultimodule B alg list) where
  Hom := Hom
  id M := ⟨𝟙 M.obj, by simp, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, fun i => by
    rw [reassoc_of% f.act_comp i, g.act_comp, MonoidalCategory.whiskerLeft_comp_assoc],
    fun p hp h => by
      rw [reassoc_of% f.rotation_comp p hp h, g.rotation_comp, Category.assoc]⟩

@[ext]
theorem hom_ext {M N : CyclicMultimodule B alg list} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- An isomorphism of the objects that respects the actions and the rotations. -/
@[simps]
def isoMk {M N : CyclicMultimodule B alg list} (e : M.obj ≅ N.obj)
    (h : ∀ i, (M.act i rfl).smul ≫ e.hom = _ ◁ e.hom ≫ (N.act i rfl).smul)
    (h' : ∀ p hp h, (M.rotation p hp h).hom ≫ e.hom = e.hom ≫ (N.rotation p hp h).hom) :
    M ≅ N where
  hom := ⟨e.hom, h, h'⟩
  inv := ⟨e.inv, fun i => by
    rw [← cancel_epi (_ ◁ e.hom), ← reassoc_of% h i]
    simp, fun p hp h => by
    rw [← cancel_epi e.hom, ← reassoc_of% h' p hp h]
    simp⟩

end Category

/-- A morphism respects two actions if its image respects their images. -/
private theorem comp_of_imageAct {C D : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [Category* D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D)
    [F.Braided] [F.Faithful] {A M N : C} {A' : D} {a : A ⊗ M ⟶ M} {b : A ⊗ N ⟶ N} {f : M ⟶ N}
    {s : A' ⟶ F.obj A} (hs : IsIso s)
    (h : (s ▷ F.obj M ≫ imageAct F a) ≫ F.map f = A' ◁ F.map f ≫ s ▷ F.obj N ≫ imageAct F b) :
    a ≫ f = A ◁ f ≫ b := by
  rw [whisker_exchange_assoc, Category.assoc, cancel_epi, imageAct, imageAct, μ_natural_right_assoc,
    Category.assoc, cancel_epi] at h
  exact F.map_injective (by rw [F.map_comp, F.map_comp, h])

section Map

variable {k : Type u} [CommRing k] {B : LinearRibbonCat.{v, w} k} {k' : Type u} [CommRing k']
  {B' : LinearRibbonCat.{v', w'} k'} (F : B.Obj ⥤ B'.Obj) [F.Braided]
  (hF : ∀ X, B'.twist.hom.app (F.obj X) = F.map (B.twist.hom.app X)) {L : Type t}
  {alg : L → Mon B.Obj} {alg' : L → Mon B'.Obj} (e : ∀ l, alg' l ⟶ F.mapMon.obj (alg l)) {n : ℕ}
  {list : Fin n → L × ℤˣ}

/-- The images of cyclic multimodules and their morphisms. -/
@[simps]
def mapFunctor : CyclicMultimodule B alg list ⥤ CyclicMultimodule B' alg' list where
  obj M := M.map F hF e
  map f := ⟨F.map f.hom, fun i => (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (imageAct_comp_map F (f.act_comp i))).trans (whisker_exchange_assoc _ _ _).symm),
    fun p hp h => (F.map_comp _ _).symm.trans
      ((congrArg F.map (f.rotation_comp p hp h)).trans (F.map_comp _ _))⟩
  map_id _ := hom_ext (F.map_id _)
  map_comp _ _ := hom_ext (F.map_comp _ _)

instance [F.Faithful] : (mapFunctor (list := list) F hF e).Faithful where
  map_injective h := hom_ext (F.map_injective (congrArg Hom.hom h))

/-- The image of a signed algebra under an isomorphism. -/
private theorem isIso_signedMap [∀ l, IsIso (e l)] (a : L × ℤˣ) : IsIso (signedMap F e a).hom := by
  have h (l : L) : IsIso (e l).hom := inferInstanceAs (IsIso ((Mon.forget _).map (e l)))
  obtain ⟨l, ε⟩ := a
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact h l
  · exact h l

theorem full_mapFunctor [F.Full] [F.Faithful] [∀ l, IsIso (e l)] :
    (mapFunctor (list := list) F hF e).Full where
  map_surjective {M N} g := by
    obtain ⟨f, hf⟩ := F.map_surjective (X := M.obj) (Y := N.obj) g.hom
    refine ⟨⟨f, fun i => ?_, fun p hp h => F.map_injective ?_⟩, hom_ext hf⟩
    · have h := g.act_comp i
      rw [← hf] at h
      exact comp_of_imageAct F (isIso_signedMap F e (list i)) h
    · have h' := g.rotation_comp p hp h
      rw [← hf] at h'
      exact (F.map_comp _ _).trans (h'.trans (F.map_comp _ _).symm)

end Map

/-- The image of the image of an action under the inverse of an equivalence. -/
private theorem imageAct_imageAct_counit {C D : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [Category* D] [MonoidalCategory D] [BraidedCategory D] (E : C ≌ D)
    [E.functor.Braided] [E.inverse.Braided] [E.IsMonoidal] {A : C} {A' M : D} (a : A' ⊗ M ⟶ M)
    {s : A' ⟶ E.functor.obj A} {t : A ⟶ E.inverse.obj A'}
    (h : s ≫ E.functor.map t ≫ E.counitIso.hom.app A' = 𝟙 A') :
    (s ▷ _ ≫ imageAct E.functor (t ▷ _ ≫ imageAct E.inverse a)) ≫ E.counitIso.hom.app M =
      A' ◁ E.counitIso.hom.app M ≫ a := by
  have h' : E.functor.map (E.inverse.map a) ≫ E.counitIso.hom.app M =
      E.counitIso.hom.app (A' ⊗ M) ≫ a := E.counitIso.hom.naturality a
  simp only [imageAct, Functor.map_comp, Category.assoc]
  rw [h', E.functor_map_μ_inverse_comp_counitIso_hom_app_tensor_assoc, ← μ_natural_left_assoc,
    Functor.Monoidal.μ_δ_assoc, MonoidalCategory.tensorHom_def, Category.assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, h]
  simp

/-- An isomorphism to the image of an object and its mate. -/
private theorem comp_unitIso_counitIso {C D : Type*} [Category* C] [Category* D] (E : C ≌ D)
    {X : C} {Y : D} {f : Y ⟶ E.functor.obj X} {g : E.functor.obj X ⟶ Y} (h : f ≫ g = 𝟙 Y) :
    f ≫ E.functor.map (E.unitIso.hom.app X ≫ E.inverse.map g) ≫ E.counitIso.hom.app Y = 𝟙 Y := by
  simp [h]

section Equivalence

variable {k : Type u} [CommRing k] {B : LinearRibbonCat.{v, w} k} {k' : Type u} [CommRing k']
  {B' : LinearRibbonCat.{v', w'} k'} (E : B.Obj ≌ B'.Obj) [E.functor.Braided]
  (hE : PreservesTwist E.functor B.twist B'.twist) {L : Type t} {alg : L → Mon B.Obj}
  {alg' : L → Mon B'.Obj} (e : ∀ l, alg' l ≅ E.functor.mapMon.obj (alg l)) {n : ℕ}
  {list : Fin n → L × ℤˣ}

/-- **The category of cyclic multimodules** is invariant under equivalences. -/
theorem isEquivalence_mapFunctor : (mapFunctor (list := list) E.functor (fun X => (hE X).symm)
    fun l => (e l).hom).IsEquivalence where
  full := full_mapFunctor _ _ _
  essSurj := ⟨fun N => by
    let _ := inverseBraided E
    have : E.IsMonoidal := isMonoidal_inverseMonoidal E
    have hE' : PreservesTwist E.inverse B'.twist B.twist := hE.inverse E
    refine ⟨N.map E.inverse (fun Y => (hE' Y).symm) fun l =>
      E.mapMon.unitIso.hom.app (alg l) ≫ E.inverse.mapMon.map (e l).inv,
      ⟨isoMk (E.counitIso.app N.obj) (fun i => ?_) fun p hp h => ?_⟩⟩
    · have key (l : L) : (e l).hom.hom ≫ E.functor.map (E.mapMon.unitIso.hom.app (alg l) ≫
          E.inverse.mapMon.map (e l).inv).hom ≫ E.counitIso.hom.app (alg' l).X = 𝟙 _ := by
        refine Eq.trans ?_ (comp_unitIso_counitIso E (congrArg Mon.Hom.hom (e l).hom_inv_id))
        exact congrArg (fun u : (alg l).X ⟶ E.inverse.obj (E.functor.obj (alg l).X) =>
          (e l).hom.hom ≫ E.functor.map (u ≫ E.inverse.map (e l).inv.hom) ≫ _)
            ((Category.id_comp _).trans (Category.comp_id _))
      refine imageAct_imageAct_counit E _ ?_
      generalize list i = a
      obtain ⟨l, ε⟩ := a
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact key l
      · exact key l
    · exact E.counitIso.hom.naturality (N.rotation p hp h).hom⟩

end Equivalence

end FurtherTheory.RTDefect.CyclicMultimodule

end
