import Canon.CategoryTheory.Monoidal.Center.InducedObject
import Canon.Lemmas.Dichromatic.RegularHom

/-!
# The regular object of the centre of `Vec_G` is induced

For a finite group `G` the proofs on the dichromatic invariant describe the morphisms from an object
of the centre of `Vec_G` with basis `G × G`. This object is induced from the sum of all simple
objects of `Vec_G`, in the official sense, and the description is that of an induced object.

## Main results

* `Published3.Links.RegularObject.exists_isInducedObject`
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG TensorCat.DrinfeldCenter
open groupCohomology Dichromatic

universe u

namespace Published3.Links.RegularObject

variable {K : Type u} [Field K] {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- A morphism from the sum of the simple objects is given by a scalar for each basis vector. -/
theorem bijective_coeff (U : VecG K (1 : mulCocycles₃ G Kˣ)) :
    Function.Bijective fun (g : adObj K G ⟶ U) (j : U.ι) => mat g (U.deg j) j := by
  constructor
  · intro g g' h
    refine VecG.hom_ext fun (y : G) j => ?_
    by_cases hy : y = U.deg j
    · exact hy ▸ congrFun h j
    · rw [mat_eq_zero g hy, mat_eq_zero g' hy]
  · intro v
    refine ⟨ofMat (Matrix.of fun (y : G) j => if y = U.deg j then v j else 0)
      fun y j h => if_neg h, funext fun j => if_pos rfl⟩

/-- **The regular object is induced.** There is a morphism `i` from the sum of all simple objects of
`Vec_G` through which the regular object of the centre is induced, and the isomorphism of the proofs
takes a morphism `f` from the regular object to the coefficients of `i ≫ f`. -/
theorem exists_isInducedObject :
    ∃ i : adObj K G ⟶ (forget (VecG K (1 : mulCocycles₃ G Kˣ))).obj (kirbyObj K G),
      Center.IsInducedObject (kirbyObj K G : Center (VecG K (1 : mulCocycles₃ G Kˣ))) i ∧
        ∀ (Y : DrinfeldCenter (VecG K (1 : mulCocycles₃ G Kˣ))) (f : kirbyObj K G ⟶ Y)
          (j : centerι Y), kirbyHomEquiv Y f j =
            mat (i ≫ (forget (VecG K (1 : mulCocycles₃ G Kˣ))).map f) (centerDeg Y j) j := by
  let i : adObj K G ⟶ (forget (VecG K (1 : mulCocycles₃ G Kˣ))).obj (kirbyObj K G) :=
    ofMat (Matrix.of fun (y : G) (p : G × G) => if ((1 : G), y) = p then 1 else 0)
      fun (y : G) (p : G × G) h => if_neg fun e => h (by
        change y = 1 * p.2
        rw [← e, one_mul])
  have hi (Y : DrinfeldCenter (VecG K (1 : mulCocycles₃ G Kˣ))) (f : kirbyObj K G ⟶ Y)
      (j : centerι Y) : kirbyHomEquiv Y f j =
        mat (i ≫ (forget (VecG K (1 : mulCocycles₃ G Kˣ))).map f) (centerDeg Y j) j := by
    refine Eq.trans ?_ (mat_comp_apply _ _ _ _).symm
    refine Eq.trans ?_ (Finset.sum_eq_single ((1 : G), centerDeg Y j) ?_ ?_).symm
    · exact ((congrArg (· * _) (if_pos rfl)).trans (one_mul _)).symm
    · exact fun p _ hp => (congrArg (· * _) (if_neg (Ne.symm hp))).trans (zero_mul _)
    · exact fun h => absurd (Finset.mem_univ _) h
  refine ⟨i, fun (Y : DrinfeldCenter (VecG K (1 : mulCocycles₃ G Kˣ))) =>
    ((bijective_coeff _).of_comp_iff' _).1 ?_, hi⟩
  exact (congrArg Function.Bijective (funext₂ (hi Y))).mp (kirbyHomEquiv Y).bijective

end Published3.Links.RegularObject
