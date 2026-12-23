import Canon.Lemmas.ModularData.Genus
import Canon.Published.FusionRing.HandleElement
import Canon.Published3.TensorCat.SMatrixCharacter

/-!
# The handle element and the characters of the fusion ring, in multiplicities

The proof of the Verlinde formula in genus `g` writes an element `∑ m_Y [Y]` of the fusion ring as
the function `m` of its multiplicities. There `ModularData.handleClass` is the function of the
handle element of the ring, and `ModularData.charEval` gives the values of the characters that come
from the S-matrix.

## Main results

* `Published.Links.FusionCharacter.handleClass_eq`: the multiplicities of the handle element.
* `Published.Links.FusionCharacter.charEval_eq`: the values of the characters.
-/

universe w v u

namespace Published.Links.FusionCharacter

open CategoryTheory TensorCat

/-- Let `R` be a based ring of finite rank with the structure constants `N`. The multiplicities
`ModularData.handleClass` for `N` and the involution of `R` are the coordinates of the handle
element `Published.FusionRing.handleElement` of `R`. -/
theorem handleClass_eq {ι A : Type*} [Fintype ι] [Ring A] (R : BasedRing ι A) {N : ι → ι → ι → ℕ}
    (hN : ∀ i j l, R.basis.repr (R.basis i * R.basis j) l = N i j l) (l : ι) :
    ModularData.handleClass N R.dual l = R.basis.repr (FusionRing.handleElement R) l := by
  simp [ModularData.handleClass, FusionRing.handleElement, hN]

/-- Let `X` be a simple object of a pre-modular category. For the S-matrix and the dimensions of the
category, the value `ModularData.charEval` at the multiplicities `m` is the value of the character
`Published3.sMatrixCharacter` of `X` at the element `∑ m_Y [Y]` of the Grothendieck ring. -/
theorem charEval_eq {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Fintype (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ) (X : SimpleClass C)
    (m : SimpleClass C → ℕ) :
    ModularData.charEval (sMatrix k θ) (fun Y => ribbonScalarDim k θ Y.out) X m =
      Published3.sMatrixCharacter hθ X (∑ Y, m Y • GrothendieckRing.mk Y.out) := by
  have h : ∀ Y : SimpleClass C, Published3.sMatrixCharacter hθ X (GrothendieckRing.mk Y.out) =
      sMatrix k θ X Y / ribbonScalarDim k θ X.out :=
    (Published3.existsUnique_sMatrixCharacter hθ X).choose_spec.1
  simp [ModularData.charEval, h]

end Published.Links.FusionCharacter
