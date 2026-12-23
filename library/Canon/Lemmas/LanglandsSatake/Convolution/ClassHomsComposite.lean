import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesWindows

/-!
# Composites of graded classes through their families

In the category of graded classes following a map `h` sends the map of a family `x` to the map of
the family `x` pulled back along `h` and multiplied by the family of `h`. So where this operation
is a bijection between two sets of families, following `h` is one between their maps.

## Main results

* `LanglandsSatake.PullbackSystem.Classes.bijOn_comp_classHoms`
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w v v' u u'

namespace LanglandsSatake.PullbackSystem.Classes

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} {W Y P : V} (f : Y ⟶ W) {Z : M W} {A : M Y} {B : M P}

/-- The composite of the map of a family with a map is the map of the family pulled back and
multiplied by that of the map. -/
theorem classHom_comp (x : ∀ n, Ext ((Φ.pull f).obj Z) A n) (hx : IsEven x)
    (h : (⟨Y, A⟩ : Φ.Classes) ⟶ ⟨P, B⟩) :
    (classHom f x hx : (⟨W, Z⟩ : Φ.Classes) ⟶ ⟨Y, A⟩) ≫ h =
      classHom (Hom.base h ≫ f) (gradedPre ((Φ.compMap (Hom.base h) f _ rfl).app Z)
        (gradedComp (gradedMap (Φ.pull (Hom.base h)) x) (Hom.cls h)))
        (((hx.gradedMap _).gradedComp (Hom.even h)).gradedPre _) :=
  Hom.ext' rfl (by
    change gradedComp (gradedPre _ (gradedMap _ x)) (Hom.cls h) = gradedPre (eqToHom _) _
    erw [gradedPre_gradedComp]
    exact (gradedPre_id _).symm)

/-- **Following a map is a bijection of maps where it is one of families.** -/
theorem bijOn_comp_classHoms (h : (⟨Y, A⟩ : Φ.Classes) ⟶ ⟨P, B⟩)
    {s : Set (∀ n, Ext ((Φ.pull f).obj Z) A n)}
    {t : Set (∀ n, Ext ((Φ.pull (Hom.base h ≫ f)).obj Z) B n)} (hs : ∀ x ∈ s, IsEven x)
    (hb : Set.BijOn (fun x => gradedPre ((Φ.compMap (Hom.base h) f _ rfl).app Z)
      (gradedComp (gradedMap (Φ.pull (Hom.base h)) x) (Hom.cls h))) s t) :
    Set.BijOn (fun p : (⟨W, Z⟩ : Φ.Classes) ⟶ ⟨Y, A⟩ => p ≫ h)
      {p | ∃ x, ∃ hx : IsEven x, x ∈ s ∧ p = classHom f x hx}
      {p | ∃ x, ∃ hx : IsEven x, x ∈ t ∧ p = classHom (Hom.base h ≫ f) x hx} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨x, hx, hxs, rfl⟩
    exact ⟨_, _, hb.mapsTo hxs, classHom_comp f x hx h⟩
  · rintro p ⟨x, hx, hxs, rfl⟩ q ⟨y, hy, hys, rfl⟩ hpq
    simp only [classHom_comp] at hpq
    obtain rfl := hb.injOn hxs hys (eq_of_heq (Hom.mk.inj hpq).2)
    rfl
  · rintro p ⟨x, hx, hxt, rfl⟩
    obtain ⟨y, hys, hy⟩ := hb.surjOn hxt
    exact ⟨classHom f y (hs y hys), ⟨y, hs y hys, hys, rfl⟩,
      (classHom_comp f y (hs y hys) h).trans (by subst hy; rfl)⟩

end LanglandsSatake.PullbackSystem.Classes

end
