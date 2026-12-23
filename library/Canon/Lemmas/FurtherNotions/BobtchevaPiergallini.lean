/-
Braided functors from the free category on a BP Hopf algebra to 2-handlebodies, by evaluation.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.Universal
import Canon.Lemmas.HandleCalculus.FreeBPHopf.HandleFunctor

/-!
# Braided functors to 2-handlebodies are evaluation functors

A braided functor from the free category on a BP Hopf algebra to 4-dimensional 2-handlebodies is
determined up to monoidal isomorphism by the BP Hopf algebra to which it carries the generating one:
it evaluates each word at the structure morphisms of that algebra.
-/

open CategoryTheory PROB FreeBPHopfCat Kirby HandleCalculus.FreeBP

namespace FurtherNotions.BobtchevaPiergallini

/-- A braided functor that carries the generating BP Hopf algebra to `H` is monoidally isomorphic to
the evaluation of words at the values `J` of the operations, if these are the structure morphisms of
`H`. -/
theorem exists_iso_evalFunctor {H : BPHopfObj HandlebodyCat.one}
    {J : {a b : ℕ} → Op a b → (HandlebodyCat.mk a ⟶ HandlebodyCat.mk b)} (hJ : @J = @opValue H)
    (hR : ∀ {a b : ℕ} {f g : Word Op a b}, Relation a b f g → evalWord J f = evalWord J g)
    {Φ : FreeBPHopfCat ⥤ HandlebodyCat} [Φ.Braided] (h : bpHopfObj.IsMappedTo Φ H) :
    ∃ e : Φ ≅ evalFunctor J hR, NatTrans.IsMonoidal e.hom := by
  subst hJ
  exact exists_iso_of_isMappedTo H Φ (handleFunctor H) h (handleFunctor_isMappedTo H)

end FurtherNotions.BobtchevaPiergallini
