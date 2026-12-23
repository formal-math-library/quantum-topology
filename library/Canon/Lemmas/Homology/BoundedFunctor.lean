import Canon.Algebra.Homology.BoundedHomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.Single

/-!
# Functors between homotopy categories of bounded complexes

An additive functor, applied term by term, takes bounded complexes to bounded complexes, and so
does the translation of complexes. This gives functors between the homotopy categories of bounded
complexes, which commute with each other.

## Main definitions

* `BoundedHomotopyCategory.mapFunctor`: the functor `K(S) ⥤ K(T)` induced by an additive functor
  `S ⥤ T`.
* `BoundedHomotopyCategory.translation`: the translation functors `[k]` on `K(S)`.
* `BoundedHomotopyCategory.mapFunctorCompIso`,
  `BoundedHomotopyCategory.translationCompMapFunctorIso`: the induced functors are compatible
  with composition and commute with the translations.
-/

universe v u v' u' v'' u''

open CategoryTheory Limits

namespace BoundedHomotopyCategory

variable {S : Type u} [Category.{v} S] [Preadditive S] {T : Type u'} [Category.{v'} T]
  [Preadditive T] {U : Type u''} [Category.{v''} U] [Preadditive U]

/-- An additive functor takes bounded complexes to bounded complexes. -/
theorem isBounded_mapHomotopyCategory (F : S ⥤ T) [F.Additive]
    (M : HomotopyCategory S (ComplexShape.up ℤ)) (hM : M.as.IsBounded) :
    ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj M).as.IsBounded := by
  refine Set.Finite.subset hM fun i hi h => hi ?_
  exact F.map_isZero h

/-- The functor that an additive functor `F` induces on the homotopy categories of bounded
complexes: it applies `F` to every term and to every differential of a complex, and to every
component of a chain map. -/
noncomputable def mapFunctor (F : S ⥤ T) [F.Additive] :
    BoundedHomotopyCategory S ⥤ BoundedHomotopyCategory T :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ))
    fun X => isBounded_mapHomotopyCategory F X.obj X.property

/-- The translation of a bounded complex is bounded. -/
theorem isBounded_shift (M : HomotopyCategory S (ComplexShape.up ℤ)) (hM : M.as.IsBounded)
    (k : ℤ) : ((shiftFunctor (HomotopyCategory S (ComplexShape.up ℤ)) k).obj M).as.IsBounded := by
  obtain ⟨M, rfl⟩ := M.quotient_obj_surjective
  have e : {i : ℤ | ¬ IsZero ((M⟦k⟧).X i)} = (fun i => i - k) '' {i : ℤ | ¬ IsZero (M.X i)} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro h
      exact ⟨i + k, h, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      have : j - k + k = j := by omega
      show ¬ IsZero (M.X (j - k + k))
      rwa [this]
  rw [HomotopyCategory.shift_quotient_obj]
  show {i : ℤ | ¬ IsZero ((M⟦k⟧).X i)}.Finite
  rw [e]
  exact Set.Finite.image _ hM

/-- The translation functor `[k]` on the homotopy category of bounded complexes, the restriction
of the shift by `k` of Mathlib's homotopy category of cochain complexes: the complex `K[k]` has
the term of `K` of degree `i + k` in degree `i`, and its differentials are those of `K`
multiplied by `(-1) ^ k`. -/
noncomputable def translation (S : Type u) [Category.{v} S] [Preadditive S] (k : ℤ) :
    BoundedHomotopyCategory S ⥤ BoundedHomotopyCategory S :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ shiftFunctor (HomotopyCategory S (ComplexShape.up ℤ)) k)
    fun X => isBounded_shift X.obj X.property k

theorem translation_obj_X (k : ℤ) (K : BoundedHomotopyCategory S) (i : ℤ) :
    ((translation S k).obj K).obj.as.X i = K.obj.as.X (i + k) := by
  obtain ⟨M, hM⟩ := K
  obtain ⟨M, rfl⟩ := M.quotient_obj_surjective
  show ((((HomotopyCategory.quotient S (ComplexShape.up ℤ)).obj M)⟦k⟧ :
    HomotopyCategory S (ComplexShape.up ℤ))).as.X i = M.X (i + k)
  rw [HomotopyCategory.shift_quotient_obj]
  rfl

/-- An isomorphism `F ⋙ G ≅ H` of additive functors gives an isomorphism of the functors induced
on the homotopy categories of bounded complexes. -/
noncomputable def mapFunctorCompIso {F : S ⥤ T} {G : T ⥤ U} {H : S ⥤ U} [F.Additive]
    [G.Additive] [H.Additive] (e : F ⋙ G ≅ H) : mapFunctor F ⋙ mapFunctor G ≅ mapFunctor H :=
  Functor.fullyFaithfulCancelRight (ObjectProperty.ι _)
    (Functor.isoWhiskerLeft (ObjectProperty.ι _)
      (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)))

/-- The functor induced by an additive functor commutes with the translations. -/
noncomputable def translationCompMapFunctorIso (F : S ⥤ T) [F.Additive] (k : ℤ) :
    translation S k ⋙ mapFunctor F ≅ mapFunctor F ⋙ translation T k :=
  Functor.fullyFaithfulCancelRight (ObjectProperty.ι _)
    (Functor.isoWhiskerLeft (ObjectProperty.ι _)
      ((F.mapHomotopyCategory (ComplexShape.up ℤ)).commShiftIso k))

end BoundedHomotopyCategory

/-- A complex with a single non-zero object is bounded. -/
theorem HomologicalComplex.isBounded_single_obj {S : Type u} [Category.{v} S] [Preadditive S]
    [HasZeroObject S] (A : S) (a : ℤ) :
    ((HomologicalComplex.single S (ComplexShape.up ℤ) a).obj A).IsBounded :=
  (Set.finite_singleton a).subset fun i hi => by
    by_contra h
    exact hi (HomologicalComplex.isZero_single_obj_X _ a A i h)
