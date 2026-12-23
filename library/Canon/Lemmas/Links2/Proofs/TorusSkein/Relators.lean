import Canon.Lemmas.Links2.Proofs.TorusSkein.LongElement
import Canon.Other.Proofs.Lemmas.Skein.Torus.FreePresentation
import Canon.Published.Skein.TorusRelations

/-!
# The relators of the skein algebra of the torus

The proofs present the skein algebra of the torus by the official relators.
-/

namespace Published2.Links.TorusSkein

/-- **The relators of the skein algebra of the torus** are the same in the proofs, for every
parameter. -/
theorem torusRelators_eq {R : Type*} [CommRing R] (A : Rˣ) :
    Canon.Skein.Torus.torusRelators A = Published.Skein.torusRelators A (FreeAlgebra.ι R) := by
  simp only [Canon.Skein.Torus.torusRelators, longElement_eq, zpow_neg, Units.val_pow_eq_pow_val,
    zpow_ofNat, ← inv_pow]
  exact Set.union_comm _ _

end Published2.Links.TorusSkein
