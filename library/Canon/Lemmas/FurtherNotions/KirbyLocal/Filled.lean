/-
Bundles which fill a dotted unknot, up to local moves.
-/
import Canon.Lemmas.FurtherNotions.KirbyLocal.Elimination
import Canon.Lemmas.FurtherNotions.KirbyLocal.FreeFamily
import Canon.Lemmas.FurtherNotions.KirbyLocal.Twists

/-!
# Bundles which fill a dotted unknot

The local moves for a bundle that fills a dotted unknot, read in the braided category that they
present: strands come free from it, its twists disappear, and other dotted unknots slide off.

## Main results

* `FurtherNotions.KirbyLocal.Local.ringAt_comp_monodromy`: strands come free.
* `FurtherNotions.KirbyLocal.Local.ringAt_comp_bundleTwist_tensor`: twists disappear.
* `FurtherNotions.KirbyLocal.Local.ringAt_comp_ringAt`: dotted unknots slide off.
* `FurtherNotions.KirbyLocal.Local.cupOne_comp_act`: a small circle is erased.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyLocal.Local

open AdjoinedStates renaming exchange → exit

open Kirby PROB PROB.Presented

/-- A strand which winds once around a bundle filling a dotted unknot comes free. -/
theorem ringAt_comp_monodromy_strand (A : Local) :
    strand ◁ ringAt A ≫ (β_ strand A).hom ≫ (β_ A strand).hom = strand ◁ ringAt A := by
  have h : strand ◁ ringAt A ≫ (β_ strand A).hom = strand ◁ ringAt A ≫ (β_ A strand).inv :=
    classOf_sound (.pass A.rank)
  rw [reassoc_of% h, Iso.inv_hom_id, Category.comp_id]

/-- Strands which wind once around a bundle filling a dotted unknot come free. -/
theorem ringAt_comp_monodromy (P A : Local) :
    P ◁ ringAt A ≫ (β_ P A).hom ≫ (β_ A P).hom = P ◁ ringAt A := by
  obtain ⟨n⟩ := P
  induction n with
  | zero =>
    change 𝟙_ Local ◁ ringAt A ≫ (β_ (𝟙_ Local) A).hom ≫ (β_ A (𝟙_ Local)).hom =
      𝟙_ Local ◁ ringAt A
    simp
  | succ n ih => exact whiskerLeft_comp_monodromy _ ih (ringAt_comp_monodromy_strand A)

/-- A dotted unknot slides off a bundle which fills its own. -/
theorem ringAt_comp_ringAt (P A : Local) :
    P ◁ ringAt A ≫ ringAt (P ⊗ A) = ringAt P ▷ A ≫ P ◁ ringAt A := by
  rw [← tensorHom_def]
  exact classOf_sound (.slideOff P.rank A.rank)

/-- A full twist of a bundle which fills a dotted unknot disappears. -/
theorem ringAt_comp_bundleTwist (b : Bool) (A : Local) : ringAt A ≫ bundleTwist b A = ringAt A :=
  classOf_sound (.turn b A.rank)

/-- The twist of a bundle beside one which fills a dotted unknot. -/
theorem ringAt_comp_bundleTwist_tensor (b : Bool) (P A : Local) :
    P ◁ ringAt A ≫ bundleTwist b (P ⊗ A) = bundleTwist b P ▷ A ≫ P ◁ ringAt A := by
  have h : P ◁ ringAt A ≫ @ActionAlgebra.omega _ _ _ (signedBraiding (!b)) P A = P ◁ ringAt A := by
    have h' := ringAt_comp_monodromy P A
    cases b
    · change P ◁ ringAt A ≫ (β_ A P).inv ≫ (β_ P A).inv = P ◁ ringAt A
      rw [← cancel_mono ((β_ P A).hom ≫ (β_ A P).hom), h']
      simp
    · exact h'
  rw [bundleTwist_tensor, tensorHom_def, Category.assoc, whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ringAt_comp_bundleTwist, h]

/-- A small circle through a dotted unknot together with a bundle is erased. -/
theorem cupOne_comp_act (A : Local) :
    letI := strandPairing
    η_ strand strand ▷ A ≫ LoopTurn.act (ringAt (strand ⊗ A)) = (λ_ A).hom := by
  have h := classOf_sound (.erase A.rank)
  simp only [smallCircle, classOf_comp, classOf_strands] at h
  let := strandPairing
  simp only [LoopTurn.act, associator_eq, leftUnitor_eq, eqToIso.hom, eqToIso.inv]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    comp_eqToHom_iff, eqToHom_trans, eqToHom_refl]
  simp only [Category.assoc]
  exact h

/-- A maximum beside a bundle passes through dotted unknots. -/
theorem isRingNatural_capBeside (A : Local) : IsRingNatural (capBeside A) :=
  (isRingNatural_capOne.whiskerRight A).comp (isRingNatural_leftUnitor A)

/-- The crossings by which a bundle leaves to the right pass through dotted unknots. -/
theorem isRingNatural_exit (L A R : Local) : IsRingNatural (exit L A R).hom :=
  (isRingNatural_associator _ _ _).comp (((isRingNatural_braiding A R).whiskerLeft L).comp
    (isRingNatural_associator_inv _ _ _))

/-- A morphism that passes through dotted unknots around it and further strands also passes through
the one around it alone. -/
theorem IsRingNatural.ringAt_comp {A B : Local} {f : A ⟶ B} (hf : IsRingNatural f) :
    ringAt A ≫ f = f ≫ ringAt B := by
  have h := hf (𝟙_ Local) (𝟙_ Local)
  have e : ∀ D : Local, ringAt ((𝟙_ Local ⊗ D) ⊗ 𝟙_ Local) =
      ((ρ_ _).hom ≫ (λ_ D).hom) ≫ ringAt D ≫ (λ_ D).inv ≫ (ρ_ _).inv := fun D =>
    ringAt_conj (ρ_ _ ≪≫ λ_ D) (congrArg mk (Nat.zero_add _)) (by
      rw [rightUnitor_eq, leftUnitor_eq, eqToIso_trans])
  rw [e, e] at h
  rw [← cancel_mono ((λ_ B).inv ≫ (ρ_ _).inv)]
  simpa using h

end FurtherNotions.KirbyLocal.Local
