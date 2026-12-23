import Canon.Lemmas.FloerLinks.Detection.Degeneration.Decalage
import Canon.Published2.FilteredComplex.Decalage

/-!
# The shifted filtration of a twisted cube

The proofs on detection by Khovanov homology shift the filtration `H` of a module with a
differential.  If the module is the part of degree `n` of a filtered complex, the step `p + n` of
the shifted filtration is the step `p` of Deligne's shifted filtration in that degree.
-/

namespace Published2.Links.SpectralSequence

/-- **The shifted filtration** of a module with a differential is Deligne's, the step `p + n` being
his step `p` in degree `n`. -/
theorem decStep_eq_decalage {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    (H : ℤ → Submodule R C) (d : C →ₗ[R] C) (n p : ℤ) :
    FloerLinks.Detection.decStep H d (p + n) =
      Published2.FilteredComplex.decalage d H H n p :=
  rfl

end Published2.Links.SpectralSequence
