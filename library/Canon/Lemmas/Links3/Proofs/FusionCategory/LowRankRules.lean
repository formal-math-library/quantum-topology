import Canon.CategoryTheory.Monoidal.Fusion.RankFive
import Canon.Lemmas.LowRank.Data
import Canon.Published3.FusionRules.Families
import Canon.Published3.FusionRules.Isomorphism

/-!
# The fusion rules in the classification of modular categories of low rank

The classification of the modular categories of low rank writes down the fusion rules that occur,
and compares them up to a bijection of the labels.  These rules and the comparison are the official
ones.

## Main results

* `Published3.Links.LowRankRules.fusionRuleEquiv_iff`: the comparison.
* `Published3.Links.LowRankRules.groupRule_eq_groupFusionRule`: the fusion rules of a group.
* `Published3.Links.LowRankRules.psu2Rule_eq_integerSpinFusionRule`: the integer spins of `SU(2)`.
* `Published3.Links.LowRankRules.nonempty_psu3FourRule_iso_su3FourAdjoint`: the objects of `SU(3)`
  at level four with weights in the root lattice.
-/

namespace Published3.Links.LowRankRules

/-- Two fusion rules are equivalent exactly when there is an isomorphism between them. -/
theorem fusionRuleEquiv_iff {I J : Type*} {N : I → I → I → ℕ} {M : J → J → J → ℕ} :
    ModularData.FusionRuleEquiv N M ↔ Nonempty (FusionRuleIso N M) :=
  ⟨fun ⟨e, he⟩ => ⟨⟨e, fun x y z => (he x y z).symm⟩⟩,
    fun ⟨e⟩ => ⟨e.toEquiv, fun x y z => (e.map_coeff x y z).symm⟩⟩

/-- The fusion rules of a group agree. -/
theorem groupRule_eq_groupFusionRule (G : Type*) [AddGroup G] [DecidableEq G] :
    ModularData.groupRule G = groupFusionRule G :=
  rfl

/-- The fusion rules of the integer spins of `SU(2)` at an odd level agree. -/
theorem psu2Rule_eq_integerSpinFusionRule (m : ℕ) :
    ModularData.psu2Rule m = integerSpinFusionRule m := by
  funext a b c
  refine if_congr ?_ rfl rfl
  push_cast
  omega

/-- The fusion rules of the five objects of `SU(3)` at level four with weights in the root lattice
are isomorphic: the labels `2`, `3`, `4` are the official `3`, `4`, `2`. -/
theorem nonempty_psu3FourRule_iso_su3FourAdjoint :
    Nonempty (FusionRuleIso ModularData.psu3FourRule
      fun i j l => FusionTable.su3FourAdjoint i l j) :=
  ⟨⟨(Equiv.swap 2 3 * Equiv.swap 3 4 : Equiv.Perm (Fin 5)), by decide⟩⟩

end Published3.Links.LowRankRules
