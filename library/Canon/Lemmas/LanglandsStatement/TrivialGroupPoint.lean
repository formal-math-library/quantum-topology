import Canon.Lemmas.LanglandsStatement.TrivialGroup

/-!
# The ambient varieties of the empty realisation of the trivial group

They are points.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace LanglandsStatement.TrivialGroup

variable (k : Type u) [Field k]

/-- The ambient of the empty realisation is a point. -/
theorem subsingleton_emptyAmbient (N : ℕ) :
    Subsingleton ((emptyRealisation k).latticeAmbient N k).left := by
  have ht : IsTerminal ((emptyRealisation k).latticeAmbient N k) :=
    IsTerminal.ofUniqueHom (fun Y => Pi.lift fun j => j.elim0)
      fun Y m => Pi.hom_ext _ _ fun j => j.elim0
  let e := (Over.forget _).mapIso
    (ht.uniqueUpToIso (Over.mkIdTerminal (X := Spec (CommRingCat.of k))))
  have : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  exact (show Function.Injective (β := Spec (CommRingCat.of k)) _ from
    (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).injective).subsingleton

end LanglandsStatement.TrivialGroup

end
