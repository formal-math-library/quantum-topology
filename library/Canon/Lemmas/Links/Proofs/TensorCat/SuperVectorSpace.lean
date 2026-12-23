import Canon.Lemmas.ModularExtension.SVecSquare
import Canon.Lemmas.TensorCat.VecG.SVecBridge

/-!
# Super vector spaces as representations and as graded matrices

The library has two versions of the symmetric category of complex super vector spaces.

* An object of `TensorCat.SVec` is a finite-dimensional complex representation of the group `ℤ/2`,
  whose generator acts by the parity involution.
* An object of `TensorCat.VecG.SVecModel` is a finite set of basis vectors with degrees in `ℤ/2`,
  and a morphism is a matrix that preserves the degrees.

The functor `TensorCat.VecG.toSVec` takes such a set to the representation with this basis in which
the parity involution multiplies a basis vector of degree `a` by `(-1)^a`. It is an equivalence of
categories and respects the linear, the monoidal and the braided structures.

## Main results

* `Published.Links.SuperVectorSpace.isBraidedEquivalent`: the two categories are equivalent as
  linear braided monoidal categories.
* `Published.Links.SuperVectorSpace.toSVec_isBraidedEquivalence`: the functor
  `TensorCat.VecG.toSVec` is such an equivalence.
* `Published.Links.SuperVectorSpace.parity_toSVec_apply` and
  `Published.Links.SuperVectorSpace.nonempty_toSVec_single_iso`: the parity involution and the odd
  line correspond.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace Published.Links.SuperVectorSpace

/-- The functor `TensorCat.VecG.toSVec` from `TensorCat.VecG.SVecModel` to `TensorCat.SVec` is
linear and an equivalence of categories, and its comparison of tensor products takes the braiding of
the first category to the braiding of the second. -/
theorem toSVec_isBraidedEquivalence :
    let F : VecG.SVecModel ⥤ SVec.1 := VecG.toSVec _
    IsTensorFunctor ℂ F ∧ F.IsEquivalence ∧
      ∀ X Y : VecG.SVecModel, Functor.LaxMonoidal.μ F X Y ≫ F.map (β_ X Y).hom =
        (β_ (F.obj X) (F.obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y X :=
  ⟨IsTensorFunctor.of_isEquivalence _, inferInstance, Functor.LaxBraided.braided⟩

/-- **The two categories of super vector spaces.** The categories `TensorCat.VecG.SVecModel` and
`TensorCat.SVec` are equivalent as linear braided monoidal categories. -/
theorem isBraidedEquivalent : IsBraidedEquivalent ℂ VecG.SVecModel SVec.1 :=
  VecG.isBraidedEquivalent_sVec

/-- On the representation `TensorCat.VecG.toSVec` of an object of `TensorCat.VecG.SVecModel` the
parity involution multiplies the coordinate of a basis vector of degree `a` by `(-1)^a`. -/
theorem parity_toSVec_apply (X : VecG.SVecModel) (x : X.ι → ℂ) (i : X.ι) :
    (SVec.parity ((VecG.toSVec _).obj X)).hom.hom.hom x i = (-1) ^ (X.deg i).toAdd.val * x i := by
  refine (VecG.toLinearMapRight'_parityHom_apply (.ofAdd 1) X x i).trans ?_
  obtain h | h := SVec.eq_one_or_eq_ofAdd_one (X.deg i)
  · rw [h, VecG.koszulSign_one_right, toAdd_one, ZMod.val_zero, pow_zero, mul_comm]
  · rw [h, VecG.koszulSign_ofAdd_one_ofAdd_one, toAdd_ofAdd, ZMod.val_one, pow_one, mul_comm]

/-- The functor `TensorCat.VecG.toSVec` takes one basis vector of odd degree to the odd line
`TensorCat.SVec.fermion`. -/
theorem nonempty_toSVec_single_iso :
    Nonempty ((VecG.toSVec _).obj (VecG.single ℂ _ (.ofAdd 1) : VecG.SVecModel) ≅ SVec.fermion) :=
  VecG.nonempty_toSVec_single_iso_fermion

end Published.Links.SuperVectorSpace
