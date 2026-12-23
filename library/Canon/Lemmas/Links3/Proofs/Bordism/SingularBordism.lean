import Canon.Lemmas.Bordism.SingularBordism
import Canon.Published3.Bordism.SingularBordismMap

/-!
# Homomorphisms of oriented bordism groups of spaces

The proofs on the oriented bordism group of a space use the homomorphism induced by a continuous
map, the homomorphism that forgets the maps, and the isomorphism for a space with a single point.
They are the official ones.

## Main results

* `map_eq`, `toBordismGroup_eq`, `equivBordismGroup_eq`: the three agree.
-/

open BordismB SingularBordismGroup

namespace Published3.Links.SingularBordism

universe u v

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- The homomorphism induced by a continuous map is the official one. -/
theorem map_eq (φ : C(X, Y)) (d : ℕ) : map (d := d) φ = singularBordismMap φ d :=
  AddMonoidHom.ext fun x => by
    obtain ⟨M, f, rfl⟩ := exists_eq_mk x
    rfl

variable (X)

/-- The forgetful homomorphism is the official one. -/
theorem toBordismGroup_eq (d : ℕ) : toBordismGroup X d = singularBordismForget X d :=
  AddMonoidHom.ext fun x => by
    obtain ⟨M, f, rfl⟩ := exists_eq_mk x
    rfl

/-- The isomorphism for a space with a single point is the official one. -/
theorem equivBordismGroup_eq [Unique X] (d : ℕ) :
    equivBordismGroup X d = singularBordismPoint X d :=
  AddEquiv.ext fun x => DFunLike.congr_fun (toBordismGroup_eq X d) x

end Published3.Links.SingularBordism
