import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.PointedSkel

/-!
# The lines of a group over a commutative ring, graded along a homomorphism

* `FurtherTheory.lineGrading`: the grading, by a homomorphism `A → G`, of the skeletal category
  `TensorCat.PointedSkel R A` of the lines labelled by `A`.
* `FurtherTheory.bijective_algebraMap_line`: the endomorphisms of a line are the scalars.
-/

universe w w' u

namespace FurtherTheory

open CategoryTheory CategoryTheory.Limits TensorCat

variable (R : Type w) [CommRing R] {G : Type w'} [Group G] {A : Type u}

/-- The lines over a non-zero commutative ring labelled by the elements of a monoid `A`, graded
along a homomorphism. -/
def lineGrading [Monoid A] [Nontrivial R] (d : A →* G) : Grading G (PointedSkel R A) :=
  Grading.ofTensorAdditive (fun g X => d X.as = g)
    (fun {_ _ X Y} hX hY => (map_mul d X.as Y.as).trans (congrArg₂ _ hX hY))
    (fun hgh _ _ hX hY f => PointedSkel.hom_ext
      (PointedSkel.val_eq_zero f fun e => hgh (hX.symm.trans ((congrArg d e).trans hY))))
    (fun X => ⟨1, fun _ => d X.as, fun _ => X, (limitBiconeOfUnique _).bicone, fun _ => rfl,
      ⟨(limitBiconeOfUnique _).isBilimit⟩, ⟨Iso.refl _⟩⟩)
    fun _ _ _ b hb hY => by
      obtain ⟨i, hi⟩ := PointedSkel.exists_as_eq_of_isBilimit b hb
      exact (congrArg d hi).symm.trans (hY i)

/-- The endomorphisms of a line are the scalars. -/
theorem bijective_algebraMap_line (X : PointedSkel R A) :
    Function.Bijective (algebraMap R (End X)) := by
  have h : ∀ c : R, (algebraMap R (End X) c).1 = c := fun c => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact mul_one c
  exact ⟨fun c c' hc => by rw [← h c, hc, h], fun f => ⟨f.1, PointedSkel.hom_ext (h _)⟩⟩

end FurtherTheory
