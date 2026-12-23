/-
The cells of nets with signs on the vertical associator.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.SignedTopIdentity

/-!
# The cells of nets with signs on the vertical associator

Multiplying the associator of vertical fusion with the signs of sectors keeps it natural and
monoidal, so the result is again the data of a dicategory object in symmetric monoidal categories.
At nonzero sectors over a net with two summands the associator has changed.

## Main definitions

* `FurtherNotions.ConformalNets.signedAssociator`: the cells.

## Main results

* `FurtherNotions.ConformalNets.comp_signHom_ne`: the signs change isomorphisms.
-/

open CategoryTheory ConformalNet FieldTheoryResults FieldTheoryResults.ConformalNets
open FieldTheoryResults.ConcreteTwoCategory (smc Hom IsTwoIso)
open FieldTheoryResults.ConformalNets.SectorObj (upperFunctor lowerFunctor)

noncomputable section

namespace FurtherNotions.ConformalNets

/-- **The cells of nets with signs on the vertical associator.** -/
abbrev signedAssociator (C : LawfulChoices) : Dicategory.Transformations smc.{1, 0} :=
  let T := C.transformations
  { T with
    vassoc := fun h k l e e' => T.vassoc h k l e e' ≪≫ signIso.app _
    vassoc_source := fun h k l e e' => isEqToHom_upper _ (T.vassoc_source h k l e e')
    vassoc_target := fun h k l e e' => isEqToHom_lower _ (T.vassoc_target h k l e e')
    vassoc_isTwoIso := T.vassoc_isTwoIso.trans_app signIso isMonoidal_signIso }

/-- **Over a net with an odd exponent signs change the isomorphisms to a nonzero sector.** -/
theorem comp_signHom_ne {X Y : SectorObj} (e : X ≅ Y) [Nontrivial Y.sector.sector.space]
    (hY : ¬Even (exponent Y.src.net)) : e.hom ≫ signHom Y ≠ e.hom := fun h => by
  have h1 : signHom Y = 𝟙 Y := (cancel_epi e.hom).1 (h.trans (Category.comp_id _).symm)
  rw [signHom, if_neg hY] at h1
  obtain ⟨v, hv⟩ := exists_ne (0 : Y.sector.sector.space)
  have h2 : -v = v := DFunLike.congr_fun (congrArg SectorHom.toCLM h1) v
  have h3 : (2 : ℂ) • v = 0 := by rw [two_smul]; nth_rw 1 [← h2]; exact neg_add_cancel v
  exact hv ((smul_eq_zero.1 h3).resolve_left two_ne_zero)

end FurtherNotions.ConformalNets
