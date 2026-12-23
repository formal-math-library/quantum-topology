/-
The presented 2-category of Khovanov and Lauda in the proofs and the official one.
-/
import Canon.Lemmas.KacMoody.Brundan.USide

/-!
# The presented 2-category of Khovanov and Lauda

`KacMoody.U.Pres k α h c Q` is the type of objects of a 2-category given by generators and
relations, for arbitrary bubble parameters `c`.  The official 2-category `KacMoody.U k α h Q c` asks
that the parameters be compatible with the matrix `Q`.  Whenever they are, the two 2-categories are
the same, with their structures.

## Main result

* `Published2.Links.KacMoody.u_eq_pres`
-/

universe u v w

namespace Published2.Links.KacMoody

open _root_.KacMoody PresentedBicategory

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (c : X → I → kˣ) (Q : I → I → MvPolynomial (Fin 2) k)

/-- For compatible bubble parameters the official 2-category of Khovanov and Lauda is the presented
2-category `KacMoody.U.Pres` of the proofs, with the same 2-category structure and the same linear
structure on the 2-morphisms. -/
theorem u_eq_pres [Fact (IsBubbleCompatible α h Q c)] :
    U k α h Q c = ⟨U.Pres k α h c Q, bicategory, strict, homPreadditive, homLinear,
      whiskerLeft_smul_add, smul_add_whiskerRight⟩ :=
  rfl

end Published2.Links.KacMoody
