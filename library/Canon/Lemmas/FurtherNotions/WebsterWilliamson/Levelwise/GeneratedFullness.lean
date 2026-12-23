import Canon.Lemmas.CategoryTheory.Triangulated.GeneratorEquivalence
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.TorsionFunctors
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.LocalisedMaps
import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# Full faithfulness on generators

A triangulated functor is fully faithful if it is bijective on the maps between generators and their
shifts. Here every object is a direct summand of one that is built from the generators. If the
functor is bijective on these maps only up to powers of a number, then it becomes fully faithful
after an extension of scalars in which the number becomes invertible.

## Main results

* `FurtherNotions.WebsterWilliamson.prop_of_le_triangEnvelope`: induction over objects that are built
  from generators.
* `FurtherNotions.WebsterWilliamson.full_and_faithful_of_generates`: full faithfulness.
* `FurtherNotions.WebsterWilliamson.full_and_faithful_mapKaroubi`: extensions of scalars.
-/

open CategoryTheory Limits Pretriangulated Idempotents WebsterWilliamson.ScalarExtension

namespace FurtherNotions.WebsterWilliamson

variable {C D : Type*} [Category* C] [Category* D]

/-- Bijectivity on maps passes to direct summands. -/
theorem map_bijective_of_retract (F : C ⥤ D) {X X' Y Y' : C} (r : Retract X X') (s : Retract Y Y')
    (h : Function.Bijective (F.map : (X' ⟶ Y') → _)) :
    Function.Bijective (F.map : (X ⟶ Y) → _) := by
  refine ⟨fun f g hfg ↦ ?_, fun φ ↦ ?_⟩
  · have := h.1 (a₁ := r.r ≫ f ≫ s.i) (a₂ := r.r ≫ g ≫ s.i) (by simp [hfg])
    simpa using congr(r.i ≫ $this ≫ s.r)
  · obtain ⟨f, hf⟩ := h.2 (F.map r.r ≫ φ ≫ F.map s.i)
    exact ⟨r.i ≫ f ≫ s.r, by simp [hf, ← F.map_comp, ← F.map_comp_assoc]⟩

instance (F : C ⥤ D) : F.homBijective.IsStableUnderRetracts where
  of_retract r h Y := map_bijective_of_retract F r (.refl Y) (h Y)

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- Let `G` generate the thick subcategory `P`. Then a thick subcategory of it that contains `G`
contains every object. -/
theorem prop_of_le_triangEnvelope {P G : ObjectProperty C} [P.IsTriangulated]
    [P.IsStableUnderRetracts] (hG : G ≤ P) (hP : P ≤ G.triangEnvelope)
    (Q : ObjectProperty P.FullSubcategory) [Q.IsTriangulated] [Q.IsStableUnderRetracts]
    (h : ∀ X (hX : G X), Q ⟨X, hG X hX⟩) (X : P.FullSubcategory) : Q X := by
  have : (Q.map P.ι).IsStableUnderRetracts := ⟨by
    rintro Y Y' r ⟨X, hX, ⟨e⟩⟩
    let r' : Retract Y X.obj := r.trans (.ofIso e.symm)
    let Z : P.FullSubcategory := ⟨Y, P.prop_of_retract r' X.property⟩
    let s : Retract Z X := ⟨P.homMk r'.i, P.homMk r'.r, ObjectProperty.hom_ext _ r'.retract⟩
    exact ⟨Z, Q.prop_of_retract s hX, ⟨Iso.refl _⟩⟩⟩
  have key : G ≤ Q.map P.ι := fun X hX ↦ ⟨_, h X hX, ⟨Iso.refl _⟩⟩
  obtain ⟨Y, hY, ⟨e⟩⟩ := (ObjectProperty.triangEnvelope_le_iff _).2 key X.obj (hP _ X.property)
  exact Q.prop_of_iso (P.fullyFaithfulι.preimageIso e) hY

variable [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

instance (F : C ⥤ D) (X : C) : (F.homBijectiveFrom X).IsStableUnderRetracts where
  of_retract r h n := map_bijective_of_retract F (.refl X) (r.map (shiftFunctor C n)) (h n)

/-- A triangulated functor that is bijective on the maps between generators and their shifts is
fully faithful. -/
theorem full_and_faithful_of_generates (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {P : ObjectProperty C}
    (hP : ∀ (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsStableUnderRetracts], P ≤ Q → ∀ X, Q X)
    (h : ∀ X Y, P X → P Y → ∀ n : ℤ, Function.Bijective (F.map : (X ⟶ Y⟦n⟧) → _)) :
    F.Full ∧ F.Faithful := by
  have hF (X : C) : F.homBijective X := hP F.homBijective (fun X hX Y ↦
    F.map_bijective_of_iso (.refl X) ((shiftFunctorZero C ℤ).app Y)
      (hP (F.homBijectiveFrom X) (fun Z hZ ↦ h X Z hX hZ) Y 0)) X
  exact ⟨⟨fun {X Y} ↦ (hF X Y).2⟩, ⟨fun {X Y} _ _ e ↦ (hF X Y).1 e⟩⟩

variable {R A : Type*} [CommRing R] [Field A] [CharZero A] [Algebra R A] [FaithfulSMul R A]
  [Algebra.IsAlgebraic R A] [Linear R C] [∀ n : ℤ, (shiftFunctor C n).Linear R] [Linear R D]
  [∀ n : ℤ, (shiftFunctor D n).Linear R] (T : C ⥤ D) [T.Linear R] [T.CommShift ℤ] [T.IsTriangulated]

/-- A triangulated functor that is bijective up to powers of `c` on the maps between generators and
their shifts becomes fully faithful after an extension of scalars. -/
theorem full_and_faithful_mapKaroubi {c : ℕ} (hc : c ≠ 0) {P : ObjectProperty C}
    (hP : ∀ (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsStableUnderRetracts], P ≤ Q → ∀ X, Q X)
    (h : ∀ {X Y}, P X → P Y → ∀ n : ℤ, IsTorsionBijective T c X (Y⟦n⟧)) :
    (mapKaroubi R A T).Full ∧ (mapKaroubi R A T).Faithful := by
  refine full_and_faithful_of_generates (mapKaroubi R A T) (P := P.map (of R A C ⋙ toKaroubi _))
    (fun Q _ _ hQ X ↦ ?_) ?_
  · have : (Q.inverseImage (of R A C ⋙ toKaroubi _)).IsStableUnderRetracts :=
      ⟨fun r h ↦ Q.prop_of_retract (r.map _) h⟩
    obtain ⟨Y, ⟨r⟩⟩ := exists_retract X
    exact Q.prop_of_retract r (hP (Q.inverseImage (of R A C ⋙ toKaroubi _))
      (fun Y hY ↦ hQ _ ⟨Y, hY, ⟨Iso.refl _⟩⟩) Y)
  · rintro _ _ ⟨X, hX, ⟨e⟩⟩ ⟨Y, hY, ⟨e'⟩⟩ n
    have := WebsterWilliamson.Module.Flat.of_faithfulSMul R A
    refine Functor.map_bijective_of_iso _ e (((of R A C ⋙ toKaroubi _).commShiftIso n).app Y ≪≫
      (shiftFunctor _ n).mapIso e') ?_
    have h : Function.Bijective
        ((map R A T).map : ((of R A C).obj X ⟶ (of R A C).obj (Y⟦n⟧)) → _) :=
      WebsterWilliamson.bijective_lTensor (Nat.cast_ne_zero.2 hc).isUnit (T.mapLinearMap R)
        (fun _ ↦ (h hX hY n).injective) (h hX hY n).surjective
    refine ⟨fun f g e ↦ Karoubi.hom_ext _ _ (h.1 congr(($e).f)), fun g ↦ ?_⟩
    obtain ⟨f, hf⟩ := h.2 g.f
    exact ⟨(toKaroubi _).map f, Karoubi.hom_ext _ _ hf⟩

end FurtherNotions.WebsterWilliamson
