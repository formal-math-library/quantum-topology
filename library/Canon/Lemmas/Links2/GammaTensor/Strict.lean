import Canon.Published2.GammaTensor

/-!
# Choices in the tensor product of 1-morphisms

The tensor product of 1-morphisms in a symmetric monoidal Segal space `A` uses equivalences that
represent the isomorphisms with the images of an object of `A⟨2⟩`. Other equivalences give
isomorphic functors. An object of `A⟨2⟩` exhibits its image under the fold map as a tensor product
of its images under the two Segal morphisms, and then identities represent the isomorphisms.

## Main definitions and results

* `Published2.GammaTensor.nonempty_homFunctor_iso`: the equivalences may be chosen.
* `Published2.GammaTensor.TensorWitness.ofEq`: the tensor product given by an object of `A⟨2⟩`.
* `Published2.GammaTensor.nonempty_homFunctor_ofEq_iso`: composition with identities.
-/

universe u

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
open StatementNotions

namespace Published2.GammaTensor

section Bicategory

variable {B : Type*} [Bicategory B] {x y x' y' : B}

/-- Isomorphic equivalences have isomorphic quasi-inverses. -/
def invIso {e e' : Bicategory.Equivalence x y} (i : e.hom ≅ e'.hom) : e.inv ≅ e'.inv :=
  (ρ_ _).symm ≪≫ whiskerLeftIso e.inv e'.unit ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerLeftIso e.inv i.symm ≪≫ e.counit) e'.inv ≪≫ λ_ _

/-- Composition with isomorphic equivalences gives isomorphic functors. -/
theorem nonempty_precomp_comp_postcomp_iso {e₁ e₂ : Bicategory.Equivalence x y}
    {e₁' e₂' : Bicategory.Equivalence x' y'} (h : Nonempty (e₁.hom ≅ e₂.hom))
    (h' : Nonempty (e₁'.hom ≅ e₂'.hom)) : Nonempty (precomp x' e₁.inv ⋙ postcomp y e₁'.hom ≅
      precomp x' e₂.inv ⋙ postcomp y e₂'.hom) := by
  obtain ⟨i⟩ := h
  obtain ⟨i'⟩ := h'
  exact ⟨Functor.isoWhiskerRight ((precomposing y x x').mapIso (invIso i)) _ ≪≫
    Functor.isoWhiskerLeft _ ((postcomposing y x' y').mapIso i')⟩

end Bicategory

variable {n : ℕ}

section Objects

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} {hA : IsSymmetricMonoidal A}

/-- The identity as an isomorphism from an image to the object that it is. -/
noncomputable def ImageIso.ofEq {m : SegalGamma} {f : m ⟶ (1 : ℕ)} {p : (A.obj m).Obj}
    {x : (A.obj (1 : ℕ)).Obj} (h : objMap (A.map f) p = x) : ImageIso hA f p x :=
  eqToIso (congrArg FirstHoCat.mk h)

/-- The tensor product given by an object of `A⟨2⟩`, whose images are the objects. -/
noncomputable def TensorWitness.ofEq {a b c : (A.obj (1 : ℕ)).Obj} (p : (A.obj (2 : ℕ)).Obj)
    (h₁ : objMap (A.map (SegalGamma.segalMorphism 2 0)) p = a)
    (h₂ : objMap (A.map (SegalGamma.segalMorphism 2 1)) p = b)
    (h : objMap (A.map (SegalGamma.ofFun ![1, 1])) p = c) : TensorWitness hA a b c :=
  ⟨p, .ofEq h₁, .ofEq h₂, .ofEq h⟩

end Objects

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (hA : IsSymmetricMonoidal A)

/-- Any equivalences that represent the isomorphisms may be composed with the images of the
1-morphisms. -/
theorem nonempty_homFunctor_iso {m : SegalGamma} {f : m ⟶ (1 : ℕ)} {p p' : (A.obj m).Obj}
    {x x' : (A.obj (1 : ℕ)).Obj} (i : ImageIso hA f p x) (i' : ImageIso hA f p' x')
    (e : Bicategory.Equivalence
      (⟨objMap (A.map f) p⟩ : HomotopyBicategory (A.obj (1 : ℕ)) (hA.1 _)) ⟨x⟩)
    (e' : Bicategory.Equivalence
      (⟨objMap (A.map f) p'⟩ : HomotopyBicategory (A.obj (1 : ℕ)) (hA.1 _)) ⟨x'⟩)
    (h : SSet.π₀.mk (HomotopyBicategory.Hom.arrow e.hom) = i.hom)
    (h' : SSet.π₀.mk (HomotopyBicategory.Hom.arrow e'.hom) = i'.hom) :
    Nonempty (homFunctor hA i i' ≅ mapHom hA f p p' ⋙ precomp _ e.inv ⋙ postcomp _ e'.hom) := by
  have hi {p : (A.obj m).Obj} {x : (A.obj (1 : ℕ)).Obj} (i : ImageIso hA f p x)
      (e : Bicategory.Equivalence
        (⟨objMap (A.map f) p⟩ : HomotopyBicategory (A.obj (1 : ℕ)) (hA.1 _)) ⟨x⟩)
      (h : SSet.π₀.mk (HomotopyBicategory.Hom.arrow e.hom) = i.hom) :
      Nonempty ((i.equivalence hA).1.hom ≅ e.hom) :=
    FieldTheoryResults.nonempty_iso_of_component_arrow_eq (h := isSegalSpace_zeroSlice (hA.1 (1 : ℕ)))
      ((i.equivalence hA).2.trans h.symm)
  exact (nonempty_precomp_comp_postcomp_iso (hi i e h) (hi i' e' h')).map
    fun k => Functor.isoWhiskerLeft _ k

/-- In a bicategory, composition with identities does not change the 1-morphisms. -/
def precompPostcompIdIso {B : Type*} [Bicategory B] (x x' : B) :
    precomp x' (𝟙 x) ⋙ postcomp x (𝟙 x') ≅ 𝟭 _ :=
  Functor.isoWhiskerRight (leftUnitorNatIso x x') _ ≪≫ Functor.leftUnitor _ ≪≫
    rightUnitorNatIso x x'

/-- Between the images of two objects the functor on 1-morphisms is that of the morphism of `Γ`. -/
theorem nonempty_homFunctor_ofEq_iso {m : SegalGamma} (f : m ⟶ (1 : ℕ)) (p p' : (A.obj m).Obj) :
    Nonempty (homFunctor hA (.ofEq (rfl : objMap (A.map f) p = _)) (.ofEq rfl) ≅
      mapHom hA f p p') := by
  have h (x : HomotopyBicategory (A.obj (1 : ℕ)) (hA.1 _)) :
      SSet.π₀.mk (HomotopyBicategory.Hom.arrow (𝟙 x)) =
        (CategoryStruct.id (⟨x.obj⟩ : FirstHoCat _ (isSegalSpace_zeroSlice (hA.1 _))) :
          FirstHoCat.Hom ⟨x.obj⟩ ⟨x.obj⟩) :=
    FieldTheoryResults.component_arrow_id x
  obtain ⟨i⟩ := nonempty_homFunctor_iso hA (.ofEq (rfl : objMap (A.map f) p = _))
    (.ofEq (rfl : objMap (A.map f) p' = _)) (Bicategory.Equivalence.id _)
    (Bicategory.Equivalence.id _) (h _) (h _)
  exact ⟨i ≪≫ Functor.isoWhiskerLeft _ (precompPostcompIdIso _ _) ≪≫ Functor.rightUnitor _⟩

end Published2.GammaTensor
