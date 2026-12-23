import Canon.Lemmas.Links3.Proofs.CraneYetter.Symbols
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.BlockEvaluation
import Canon.Published3.CraneYetter.SimplexNetwork

/-!
# The blocks of a 4-simplex

The proof that the Crane–Yetter state sum is a surgery invariant draws the network of a 4-simplex as
a tangle with a bundle of four ends for each of its tetrahedra. With maps of the tetrahedra put on
the bundles, the value of this tangle is that of the official network of the simplex, whose coupons
carry the maps composed with braidings of their legs.

## Main results

* `Published3.Links.SimplexNetwork.eval_positiveBlock`: the positive 4-simplex.
* `Published3.Links.SimplexNetwork.eval_negativeBlock`: the negative 4-simplex.
-/

universe v u w w' z

open CategoryTheory MonoidalCategory
open Canon Canon.CraneYetter Canon.SlicedTangle Canon.ChainMail

namespace Published3.Links.SimplexNetwork

variable (k : Type z) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : ∀ X : C, (RibbonCategory.twist X).hom = θ.hom.app X) {κ : Type w} (F : κ → C)
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))
  {a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : κ}

include k hθ

/-- **The block of a positive 4-simplex**, closed by maps of its tetrahedra, has the value of the
official network. -/
theorem eval_positiveBlock (g4 : F a023 ⊗ F a012 ⟶ F a123 ⊗ F a013)
    (g2 : F a034 ⊗ F a013 ⟶ F a134 ⊗ F a014) (g0 : F a134 ⊗ F a123 ⟶ F a234 ⊗ F a124)
    (f3 : F a124 ⊗ F a014 ⟶ F a024 ⊗ F a012) (f1 : F a234 ⊗ F a024 ⟶ F a034 ⊗ F a023) :
    (positiveBlock a012 a013 a014 a023 a024 a034 a123 a124 a134 a234).eval F G ≫
        closeEnds F (functional F g4) (closeEnds F (functional F f1) (closeEnds F (functional F f3)
          (closeEnds F (functional F g0) (functional F g2)))) =
      simplexNetwork θ ((β_ _ _).hom ≫ g4 ≫ (β_ _ _).inv) ((β_ _ _).hom ≫ g2 ≫ (β_ _ _).inv)
        ((β_ _ _).hom ≫ g0 ≫ (β_ _ _).inv) (((β_ _ _).hom ≫ f3 ≫ (β_ _ _).inv)ᘁ)
        (((β_ _ _).hom ≫ f1 ≫ (β_ _ _).inv)ᘁ) := by
  have h := (Canon.CraneYetter.eval_positiveBlock (k := k) F G g4 g2 g0 f3 f1).trans
    ((CraneYetterSymbols.fifteenJPos_eq_network hθ g4 g2 g0 f3 f1).trans
      (TensorCat.otherEndScalar_eq k _).symm)
  exact (endScalar_smul_id (k := k) (X := 𝟙_ C) _).symm.trans
    ((congrArg (· • 𝟙 (𝟙_ C)) h).trans (endScalar_smul_id _))

/-- **The block of a negative 4-simplex**, closed by maps of its tetrahedra, has the value of the
official network. -/
theorem eval_negativeBlock (hr : TensorCat.IsRibbon θ) (g1 : F a034 ⊗ F a023 ⟶ F a234 ⊗ F a024)
    (g3 : F a024 ⊗ F a012 ⟶ F a124 ⊗ F a014) (f0 : F a234 ⊗ F a124 ⟶ F a134 ⊗ F a123)
    (f2 : F a134 ⊗ F a014 ⟶ F a034 ⊗ F a013) (f4 : F a123 ⊗ F a013 ⟶ F a023 ⊗ F a012) :
    (negativeBlock a012 a013 a014 a023 a024 a034 a123 a124 a134 a234).eval F G ≫
        closeEnds F (functional F f2) (closeEnds F (functional F f0) (closeEnds F (functional F g3)
          (closeEnds F (functional F g1) (functional F f4)))) =
      simplexNetworkMirror θ ((β_ _ _).hom ≫ g1 ≫ (β_ _ _).inv)
        ((β_ _ _).hom ≫ g3 ≫ (β_ _ _).inv) (((β_ _ _).hom ≫ f0 ≫ (β_ _ _).inv)ᘁ)
        (((β_ _ _).hom ≫ f2 ≫ (β_ _ _).inv)ᘁ) (((β_ _ _).hom ≫ f4 ≫ (β_ _ _).inv)ᘁ) := by
  have h := (Canon.CraneYetter.eval_negativeBlock (k := k) F G g1 g3 f0 f2 f4).trans
    ((CraneYetterSymbols.fifteenJNeg_eq_networkMirror hθ hr g1 g3 f0 f2 f4).trans
      (TensorCat.otherEndScalar_eq k _).symm)
  exact (endScalar_smul_id (k := k) (X := 𝟙_ C) _).symm.trans
    ((congrArg (· • 𝟙 (𝟙_ C)) h).trans (endScalar_smul_id _))

end Published3.Links.SimplexNetwork
