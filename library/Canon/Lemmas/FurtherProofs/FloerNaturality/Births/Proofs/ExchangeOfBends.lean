/-
Disjoint bends commute up to a natural automorphism.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CommutesUpTo
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ExchangeBraid
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TranspositionSequence

/-!
# Disjoint bends commute up to a natural automorphism

The exchange automorphism and those that more and more bends carry back satisfy the relations of the
transpositions of neighbours. When the groups of automorphisms are residually finite, they are all
equal. So the exchange automorphism is natural for bends.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.exists_commutesUpTo`.
-/

noncomputable section

open CategoryTheory Set Canon

universe u v

namespace FurtherProofs.FloerNaturality.BendTheory

open BasedSurface

variable {C : Type u} [Category.{v} C] {T : BendTheory C}

/-- The exchange automorphism and those that bends carry back satisfy the relations of the
transpositions of neighbours. -/
theorem isTranspositionSequence_shift {ε : T.naturalAut} (hε : ∀ (S : HandleSquare)
    {F₀ : BasedSurface} {P : T.Pair F₀} (x : T.Arrow P S.L'.base),
      x.first S = (x.act ε).second S) : IsTranspositionSequence fun n => shift^[n] ε where
  mul_self n := by rw [← iterate_map_mul, exchange_mul_self hε, iterate_map_one]
  braid n := by
    simp only [Function.iterate_succ_apply, ← iterate_map_mul, exchange_braid hε]
  commute i j hij := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    have h1 := (exchange_commute hε (shift^[m] ε)).eq
    rw [← Function.iterate_succ_apply' shift, ← Function.iterate_succ_apply' shift] at h1
    rw [commute_iff_eq, add_assoc, Function.iterate_add_apply, ← iterate_map_mul, add_comm 2 m, h1,
      iterate_map_mul]

/-- **Disjoint bends commute up to a natural automorphism** when the groups of automorphisms are
residually finite. -/
theorem exists_commutesUpTo
    (hT : ∀ {F : BasedSurface} (P : T.Pair F), Group.ResiduallyFinite (Aut (T.obj P))) :
    ∃ ε : ∀ {F : BasedSurface} (P : T.Pair F), T.obj P ≅ T.obj P, T.CommutesUpTo ε := by
  obtain ⟨ε, hε⟩ := T.exists_exchange
  have h1 : shift ε = ε := Subtype.ext (funext₂ fun F P => by
    have := hT P
    exact (((isTranspositionSequence_shift hε).map ((Pi.evalMonoidHom _ P).comp
      ((Pi.evalMonoidHom _ F).comp T.naturalAut.subtype))).eq_succ 0).symm)
  refine ⟨fun {F} P => ε.1 F P, fun {F F'} g {P P'} h => ?_, fun {F} K e P => ?_,
    fun {F K K' L' L h} hK {e e' d d'} he he' hd P => Iso.ext ?_⟩
  · subst h
    have h2 := ε.2 g (Arrow.refl P)
    simp only [Arrow.move, Arrow.act, Arrow.refl, Category.id_comp] at h2
    injection h2 with _ h3
    exact Iso.ext h3
  · have h2 := act_shift_bend ε K e (Arrow.refl P)
    rw [h1] at h2
    simp only [Arrow.bend, Arrow.act, Arrow.refl, Category.id_comp] at h2
    injection h2 with _ h3
    exact Iso.ext h3
  · obtain ⟨h2, h3⟩ := Arrow.exists_comp_eqToHom (hε ⟨hK, he, he', hd⟩ (Arrow.refl P))
    simp only [Arrow.first, Arrow.second, Arrow.move, Arrow.bend, Arrow.act, Arrow.refl,
      Category.id_comp, Category.assoc] at h3
    exact h3

end FurtherProofs.FloerNaturality.BendTheory

end
