/-
Formal sums of 1-morphisms are direct sums.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Extended
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.FormalSum.Inclusion

/-!
# Formal sums are direct sums

* `FurtherProofs.GrayCategories.FormalSum.inclusion_bijective`: the inclusion of a linear Gray
  category in the one with formal sums of 1-morphisms is bijective on 2-morphisms.
* `FurtherProofs.GrayCategories.FormalSum.isAdditivelyDense_inclusion`: it is additively dense.
* `FurtherProofs.GrayCategories.FormalSum.hasFiniteBiproducts_hom`: there are finite direct sums
  of 1-morphisms.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory HigherFusion Limits

namespace FurtherProofs.GrayCategories

open MultifusionClassification (IsAdditivelyDense)

variable {k : Type w} [Field k] {ι : Type}

namespace FormalSum

section

variable {B : LinearTwoCat.{w, u} k} {x y : B}

/-- A formal sum of 1-morphisms is the direct sum of its summands. -/
theorem sum_proj_inj (F : FormalSum (x ⟶ y)) :
    ∑ t, (fun i _ => (𝟙 F : F ⟶ F) i t : F ⟶ single (F.term t)) ≫
      (fun _ j => (𝟙 F : F ⟶ F) t j : single (F.term t) ⟶ F) = 𝟙 F :=
  hom_ext fun i j => by
    change AddMonoidHom.mk' (fun θ : F ⟶ F => θ i j) (fun _ _ => rfl) (∑ t : Fin F.size, _) = _
    rw [map_sum]
    exact (Finset.sum_congr rfl fun t _ => Fin.sum_univ_one fun _ => (𝟙 F : F ⟶ F) i t ≫
      (𝟙 F : F ⟶ F) t j).trans (congrArg (fun θ : F ⟶ F => θ i j) (Category.comp_id (𝟙 F)))

/-- The 2-morphisms between 1-morphisms are the matrices with one entry. -/
theorem singleFunctor_bijective (x y : B) :
    (singleFunctor x y).Full ∧ (singleFunctor x y).Faithful :=
  ⟨⟨fun θ => ⟨θ (0 : Fin 1) (0 : Fin 1), hom_ext fun i j => by
    obtain rfl : (0 : Fin 1) = i := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : (0 : Fin 1) = j := Subsingleton.elim (α := Fin 1) _ _
    rfl⟩⟩, ⟨fun h => congrFun (congrFun h (0 : Fin 1)) (0 : Fin 1)⟩⟩

/-- There are finite direct sums of formal sums of 1-morphisms. -/
theorem hasFiniteBiproducts_core (x y : (core B).toTwoCat) : HasFiniteBiproducts (x ⟶ y) :=
  instHasFiniteBiproducts (C := (id x : B) ⟶ id y)

end

variable (D : LinearGrayCat.{w, u} k ι) {i j : ι}

/-- The inclusion of a linear Gray category in the one with formal sums of 1-morphisms is bijective
on 2-morphisms. -/
theorem inclusion_bijective (x y : D.hom i j) :
    (((inclusion.app D).fn i j).map x y).Full ∧ (((inclusion.app D).fn i j).map x y).Faithful :=
  singleFunctor_bijective x y

/-- The inclusion of a linear Gray category in the one with formal sums of 1-morphisms is additively
dense. -/
theorem isAdditivelyDense_inclusion : IsAdditivelyDense (inclusion.app D) where
  exists_sum F := ⟨F.size, F.term, _, _, sum_proj_inj F⟩
  generates _ _ := LinearTwoCat.generates_id _

/-- There are finite direct sums of formal sums of 1-morphisms. -/
theorem hasFiniteBiproducts_hom (x y : (functor.obj D).hom i j) : HasFiniteBiproducts (x ⟶ y) :=
  hasFiniteBiproducts_core x y

end FormalSum

end FurtherProofs.GrayCategories
