import Canon.KacMoody.HalfDecategorification
import Canon.Lemmas.KacMoody.HalfKLRGraded
import Canon.Lemmas.KacMoody.Lauda.CanonicalShift

/-!
# The 2-category of `sl₂` and the degrees of Rouquier's category

The proof of Lauda's theorem names the weights and the grading shifts of the 2-category of
Khovanov and Lauda for `sl₂` over the integers; they are the official ones for the Cartan matrix
`(2)`, the simple root `2`, the matrix `Q = 0` and bubble parameters `1`.  The arrows of a given
degree of Rouquier's category `B`, for the degrees that a form gives to dots and crossings, are the
homogeneous parts of the official grading when the form is that of a Cartan datum.

## Main results

* `Published3.Links.SlTwoCategory.obj_eq`, `Published3.Links.SlTwoCategory.shiftFun_eq`: weights
  and shifts of the 2-category of `sl₂`.
* `Published3.Links.SlTwoCategory.mem_grading_iff`: the degrees of Rouquier's category.
-/

universe u w

open CategoryTheory CategoryTheory.Bicategory

noncomputable section

namespace Published3.Links.SlTwoCategory

open KacMoody

/-- The weight `n` is that of the official 2-category for the root datum of `sl₂`, without grading
shift. -/
theorem obj_eq (n : ℤ) :
    Sl2.obj n = Shifted.mk (U.obj ℤ (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (fun _ _ => 0) (fun _ _ => 1) n) :=
  rfl

/-- The shift by `s` is the official one for the root datum of `sl₂`. -/
theorem shiftFun_eq (n m s : ℤ) :
    Sl2.shiftFun n m s = U.completedShift ℤ (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
      (fun _ _ => 0) (fun _ _ => 1) Sl2.cartan Sl2.coroot_root Sl2.qmat_self Sl2.qmat_homogeneous
      n m s :=
  rfl

/-- The arrows of degree `n` between two words, for the form of a Cartan datum, are the homogeneous
ones of degree `n` in the official grading of Rouquier's category. -/
theorem mem_grading_iff {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
    (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (x y : List I) (n : ℤ) (η : HalfHom Q x y) :
    η ∈ (B.grading k Q C hQ).deg (⟨x, rfl⟩ : B.obj k Q ⟶ B.obj k Q) ⟨y, rfl⟩ n ↔
      η ∈ halfDegree Q C.pairing x y n :=
  Iff.rfl

end Published3.Links.SlTwoCategory
