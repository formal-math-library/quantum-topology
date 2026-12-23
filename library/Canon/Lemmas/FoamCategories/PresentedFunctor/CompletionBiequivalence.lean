/-
Biequivalences between the completions of graded bicategories.
-/
import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.Lemmas.FoamCategories.PresentedFunctor.Completion

/-!
# Biequivalences of completions

A pseudofunctor `F` of graded bicategories that is surjective on objects and bijective on the
2-morphisms of each degree need not be a biequivalence. On the formal direct sums of shifted
1-morphisms it is one, if every 1-morphism of the target is such a sum of values of `F`.

* `FoamCat.isEquivalence_mapMat_`: the same for additive functors.
* `FoamCat.isBiequivalence_formalSums_shifted`: **the biequivalence.**
-/

universe w v₁ v₂ u₁ u₂

noncomputable section

open CategoryTheory Bicategory Limits

namespace FoamCat

/-- A fully faithful additive functor is an equivalence on formal direct sums, if every object is
a formal direct sum of its values. -/
theorem isEquivalence_mapMat_ {C : Type u₁} [Category.{w} C] [Preadditive C] {D : Type u₂}
    [Category.{w} D] [Preadditive D] (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]
    (h : ∀ X : D, F.mapMat_.essImage ((Mat_.embedding D).obj X)) : F.mapMat_.IsEquivalence where
  faithful := ⟨fun h => Mat_.hom_ext _ _ fun i j => F.map_injective (congrFun (congrFun h i) j)⟩
  full := ⟨fun f => ⟨fun i j => F.preimage (f i j), Mat_.hom_ext _ _ fun i j =>
    F.map_preimage (f i j)⟩⟩
  essSurj := ⟨fun N => by
    have : F.mapMat_.Additive := ⟨Mat_.hom_ext _ _ fun i j => F.map_add⟩
    choose M e using fun i => h (N.X i)
    exact ⟨⨁ M, ⟨F.mapMat_.mapBiproduct M ≪≫ biproduct.mapIso (fun i => (e i).some) ≪≫
      N.isoBiproductEmbedding.symm⟩⟩⟩

variable {B : Type u₁} [Bicategory.{w, v₁} B] {C : Type u₂} [Bicategory.{w, v₂} C]
  [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] [∀ a b : C, Preadditive (a ⟶ b)] [Grading C]

open Grading

/-- **Biequivalences of completions.** A pseudofunctor that is surjective on objects and bijective
on the 2-morphisms of each degree is a biequivalence on the formal direct sums of shifted
1-morphisms, if every 1-morphism of the target is one of shifted values. -/
theorem isBiequivalence_formalSums_shifted (F : Pseudofunctor B C)
    (hadd : ∀ {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g), F.map₂ (η + θ) = F.map₂ η + F.map₂ θ)
    (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g},
      η ∈ deg f g n → F.map₂ η ∈ deg (F.map f) (F.map g) n)
    (hid : ∀ a : B, (F.mapId a).hom ∈ deg (F.map (𝟙 a)) (𝟙 (F.obj a)) 0)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      (F.mapComp f g).hom ∈ deg (F.map (f ≫ g)) (F.map f ≫ F.map g) 0)
    (hobj : Function.Surjective F.obj)
    (hbij : ∀ {a b : B} (f g : a ⟶ b) (n : ℤ),
      Set.BijOn (fun η : f ⟶ g => F.map₂ η) (deg f g n) (deg (F.map f) (F.map g) n))
    (hsum : ∀ {a b : B} (g : F.obj a ⟶ F.obj b), ∃ (n : ℕ) (f : Fin n → (a ⟶ b)) (t : Fin n → ℤ),
      Nonempty (Shifted.oneSum (a := FormalSums.of ⟨F.obj a⟩) (b := FormalSums.of ⟨F.obj b⟩)
        (Shifted.shift g 0) ≅ ⟨Fin n, fun i => Shifted.Hom.mk (F.map (f i)) (t i)⟩)) :
    (formalSumsPseudofunctor (shiftedPseudofunctor F hdeg hid hcomp)
      fun η θ => Subtype.ext (hadd η.1 θ.1)).IsBiequivalence := by
  refine ⟨fun c => ?_, fun a b => ?_⟩
  · obtain ⟨b, hb⟩ := hobj c.as.as
    refine ⟨FormalSums.of ⟨b⟩, ⟨?_⟩⟩
    rw [show c = FormalSums.of ⟨F.obj b⟩ by rw [hb]; rfl]
    exact Bicategory.Equivalence.id _
  · let G := (shiftedPseudofunctor F hdeg hid hcomp).mapFunctor a.as b.as
    have : G.Additive := ⟨Subtype.ext (hadd _ _)⟩
    have : G.Faithful := ⟨fun {f g η θ} h =>
      Subtype.ext ((hbij f.1 g.1 _).injOn η.2 θ.2 (congrArg Subtype.val h))⟩
    have : G.Full := ⟨fun {f g} η => by
      obtain ⟨θ, hθ, e⟩ := (hbij f.1 g.1 _).surjOn η.2
      exact ⟨⟨θ, hθ⟩, Subtype.ext e⟩⟩
    refine isEquivalence_mapMat_ G fun g => ?_
    obtain ⟨n, f, t, ⟨e⟩⟩ := hsum g.1
    have h : (Shifted.Hom.mk g.1 (0 + g.2) : Shifted.Hom _ _) = g :=
      Shifted.Hom.ext rfl (zero_add g.2)
    exact ⟨⟨Fin n, fun i => Shifted.Hom.mk (f i) (t i + g.2)⟩,
      ⟨((Shifted.translation _ _ g.2).mapMat_.mapIso e).symm ≪≫
        eqToIso (congrArg (Mat_.embedding _).obj h)⟩⟩

end FoamCat
