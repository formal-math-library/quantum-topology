import Canon.Other.Proofs.Category.MuegerCentre
import Canon.TensorCat.Centralizer

/-!
# The Müger centre of a braided category

The proofs write the Müger centre of a braided category as `Canon.muegerCentre`; officially it is
`TensorCat.mugerCenter`.  Both are the class of the objects whose double braiding with every object
is the identity.
-/

open CategoryTheory

namespace Published3.Links

variable (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- **Müger centres.**  The two classes of transparent objects of a braided category are equal. -/
theorem muegerCentre_eq : Canon.muegerCentre C = TensorCat.mugerCenter C :=
  rfl

end Published3.Links
