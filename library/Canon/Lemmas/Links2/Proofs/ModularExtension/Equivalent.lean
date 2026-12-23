import Canon.Lemmas.Links3.Proofs.TensorCat.ModularExtension

/-!
# Equivalent unitary modular extensions

`Canon.MinimalModularExtension.IsEquivalent` relates the minimal modular extensions of a braided
category `B`, with or without a unitary structure, by linear braided equivalences under `B`.  The
official `TensorCat.ModularExtension.Equivalent` relates unitary modular extensions and asks that
the equivalence be unitary.  On these the two relations have the same classes, and when the daggers
are positive they are the same relation.

## Main results

* `Published2.Links.ModularExtension.isEquivalent_iff_equivalent`: the unitary relation, for
  positive daggers, and `Published2.Links.ModularExtension.isEquivalent_iff_mk_eq`, its classes, for
  all.
* `Published2.Links.ModularExtension.existsUnique_mextEquiv`: only one bijection of the two sets of
  classes matches extensions with equivalent embeddings.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat
open Published3.Links.ModularExtension

namespace Published2.Links.ModularExtension

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

variable {M N : Canon.MinimalModularExtension B} {E E' : ModularExtension B}

/-- Two minimal modular extensions are equivalent exactly when official unitary modular extensions
with the same embeddings of `B` have the same class in `Mext B`. -/
theorem isEquivalent_iff_mk_eq (hE : IsEquivalentExtension E.ι M.incl)
    (hE' : IsEquivalentExtension E'.ι N.incl) : M.IsEquivalent N ↔ Mext.mk E = Mext.mk E' := by
  rw [isEquivalent_iff]
  exact ⟨fun h => E.mk_eq_mk_of_isEquivalentExtension E' ((hE.trans h).trans hE'.symm),
    fun h => (hE.symm.trans (ModularExtension.isEquivalentExtension_of_mk_eq h)).trans hE'⟩

/-- Two minimal modular extensions are equivalent exactly when official unitary modular extensions
with the same embeddings of `B` and positive daggers are equivalent by a unitary functor. -/
theorem isEquivalent_iff_equivalent (hE : IsEquivalentExtension E.ι M.incl)
    (hE' : IsEquivalentExtension E'.ι N.incl) (hpos : IsPositiveDagger E.carrier)
    (hpos' : IsPositiveDagger E'.carrier) : M.IsEquivalent N ↔ E.Equivalent E' := by
  rw [isEquivalent_iff]
  exact ⟨fun h => E.equivalent_of_isEquivalentExtension E' ((hE.trans h).trans hE'.symm),
    fun h => (hE.symm.trans h.isEquivalentExtension).trans hE'⟩

variable (B) in
/-- The official set `Mext B` of classes of unitary modular extensions and the set
`Canon.UnitaryMext B` are in bijection, and only one bijection matches the classes of extensions
with equivalent embeddings of `B`. -/
theorem existsUnique_mextEquiv : ∃! e : Mext B ≃ Canon.UnitaryMext B,
    ∀ (E : ModularExtension B) (M : {M : Canon.MinimalModularExtension B // M.IsUnitaryExtension}),
      IsEquivalentExtension E.ι M.1.incl → e (Mext.mk E) = Quotient.mk _ M := by
  obtain ⟨e, he⟩ := exists_mext_equiv B
  refine ⟨e, fun E M h => (he E M).2 h, fun e' he' => Equiv.ext ?_⟩
  rintro ⟨E⟩
  obtain ⟨M, hM, h⟩ := E.exists_otherExtension
  exact (he' E ⟨M, hM⟩ h).trans ((he E ⟨M, hM⟩).2 h).symm

end Published2.Links.ModularExtension
