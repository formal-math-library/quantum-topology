import Canon.Lemmas.Links2.Proofs.TemperleyLieb.JonesWenzl
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.StandardModule
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StandardModule
import Canon.Published2.TemperleyLieb.StandardModuleIso

/-!
# Standard modules as morphisms fixed by a Jones–Wenzl idempotent

Both versions identify a standard module of the Temperley–Lieb algebra with the morphisms that a
Jones–Wenzl idempotent fixes. The two identifications agree.

## Main results

* `standardModuleIso_standardEquiv`: the two isomorphisms agree.
-/

noncomputable section

namespace Published2.Links.TemperleyLieb

open CategoryTheory Canon

universe u

variable {R : Type u} [CommRing R] {δ : R} {n p : ℕ}

/-- **The two descriptions of a standard module by fixed morphisms agree**, for every Jones–Wenzl
idempotent `f` on `n - 2 p` strands: the official isomorphism sends the official copy of an element
of the standard module of the proofs to the official copy of the morphism that the proofs attach to
this element. -/
theorem standardModuleIso_standardEquiv {f : TemperleyLieb δ (n - 2 * p)} (hf : TL.IsJonesWenzl f)
    (v : TL.StandardModule δ n (n - 2 * p)) :
    ((TemperleyLieb.standardModuleIso ((isJonesWenzl_iff _).1 hf)).hom (standardEquiv δ n p v)).1 =
      homEquiv δ (n - 2 * p) n (TL.standardModuleEquiv δ n hf v).1 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact (homEquiv_comp f.asHom x).symm

end Published2.Links.TemperleyLieb
