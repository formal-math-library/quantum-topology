import Canon.Lemmas.HeegaardFloer.Winding
import Canon.Published3.Complex.BlaschkeFactor

/-!
# Blaschke factors in the model disc

The maps of the unit disc that the count of holomorphic discs uses are the official Blaschke
factors.

* `Published3.Links.BlaschkeFactor.blaschke_eq`: the two functions agree.
-/

namespace Published3.Links.BlaschkeFactor

/-- **Blaschke factors.**  The factor `(z - a) / (1 - ā z)` of the proofs is the official one, for
all complex numbers `a` and `z`. -/
theorem blaschke_eq : HeegaardFloer.ModelDisk.blaschke = blaschkeFactor :=
  rfl

end Published3.Links.BlaschkeFactor
