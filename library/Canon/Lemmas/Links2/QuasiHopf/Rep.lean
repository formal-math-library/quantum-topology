/-
The finite-dimensional representations of a quasi-bialgebra, with their tensor product.
-/
import Canon.Published2.QuasiHopf.Monoidal
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The category of representations of a quasi-bialgebra

The finite-dimensional representations of an algebra `H` have one monoidal structure for each
quasi-bialgebra `Q` on `H`. `Published2.QuasiHopf.Rep Q` is the category of these representations
with the monoidal structure of `Q` as an instance. The tensor product is bilinear on morphisms.
-/

open CategoryTheory TensorProduct

universe u v

namespace Published2.QuasiHopf

variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]

/-- The category of representations `Rep(Q)` of a quasi-bialgebra `Q` on an algebra `H` over a field
`k`: the finite-dimensional representations of the algebra `H`, with the monoidal structure
`Published2.QuasiHopf.monoidalCategory Q`. -/
def Rep (_ : Hopf.QuasiBialgebra k H) : Type (max (u + 1) v) :=
  Hopf.FDRep k H

variable (Q : Hopf.QuasiBialgebra k H)

instance (M : Rep Q) : AddCommGroup (Hopf.FDRep.V M) :=
  Hopf.FDRep.instAddCommGroup M

instance (M : Rep Q) : Module k (Hopf.FDRep.V M) :=
  Hopf.FDRep.instModule M

instance (M : Rep Q) : Module.Finite k (Hopf.FDRep.V M) :=
  Hopf.FDRep.instFinite M

noncomputable instance : Category.{u} (Rep Q) :=
  inferInstanceAs (Category (Hopf.FDRep k H))

noncomputable instance : Preadditive (Rep Q) :=
  inferInstanceAs (Preadditive (Hopf.FDRep k H))

noncomputable instance : Linear k (Rep Q) :=
  inferInstanceAs (Linear k (Hopf.FDRep k H))

noncomputable instance : MonoidalCategory (Rep Q) :=
  monoidalCategory Q

instance : MonoidalPreadditive (Rep Q) where
  whiskerLeft_zero := Hopf.FDRep.hom_ext (TensorProduct.map_zero_right _)
  zero_whiskerRight := Hopf.FDRep.hom_ext (TensorProduct.map_zero_left _)
  whiskerLeft_add f g := Hopf.FDRep.hom_ext (TensorProduct.map_add_right _ f.1 g.1)
  add_whiskerRight f g := Hopf.FDRep.hom_ext (TensorProduct.map_add_left f.1 g.1 _)

instance : MonoidalLinear k (Rep Q) where
  whiskerLeft_smul _ _ _ c f := Hopf.FDRep.hom_ext (TensorProduct.map_smul_right c _ f.1)
  smul_whiskerRight c _ _ f _ := Hopf.FDRep.hom_ext (TensorProduct.map_smul_left c f.1 _)

end Published2.QuasiHopf
