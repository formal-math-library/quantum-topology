/-
The infinite cyclic covering and the commutator subgroup.
-/
import Canon.Lemmas.Covering.CircleFibreProduct
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.Solvable.DerivedCovering
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Topology.InfiniteCyclicCovering

/-!
# The infinite cyclic covering of a space with infinite cyclic first homology

For a space with infinite cyclic first homology the covering of the commutator subgroup is the
infinite cyclic covering.

## Main results

* `IsInfiniteCyclicCovering.range_eq_derivedSeries`: the infinite cyclic covering is that of the
  commutator subgroup.
* `FurtherNotions.Wall.exists_isInfiniteCyclicCovering`: the covering of the commutator subgroup is
  infinite cyclic.
-/

open SingularHomology Topology

variable {E W : Type} [TopologicalSpace E] [TopologicalSpace W]

namespace IsInfiniteCyclicCovering

variable {p : C(E, W)} {t : E ≃ₜ E}

/-- An infinite cyclic covering is regular. -/
theorem isNormalCovering (hp : IsInfiniteCyclicCovering p t) : IsNormalCovering p :=
  ⟨hp.1, fun e e' h => have ⟨n, hn⟩ := (hp.2.2.2.1 e e').1 h
    ⟨t ^ n, funext fun x => t.apply_zpow_eq_of_apply_eq_iff hp.2.2.2.1 n x, hn⟩⟩

/-- The infinite cyclic covering of a space with infinite cyclic first homology is that of the
commutator subgroup. -/
theorem range_eq_derivedSeries (hp : IsInfiniteCyclicCovering p t) (a : integralH1 W ≃+ ℤ) (e : E) :
    (FundamentalGroup.Concat.map p (rfl : p e = p e)).range = derivedSeries _ 1 := by
  have := hp.2.2.1
  have := hp.2.1.pathConnectedSpace p.continuous
  obtain ⟨ψ, hψ, hker, -⟩ := hp.1.exists_monodromy_eq_zpow hp.2.1 hp.2.2.2.1
    (fun n hn => hp.2.2.2.2 n e (by rw [hn, Homeomorph.one_apply])) e
  have : IsCyclic (Abelianization (FundamentalGroup W (p e))) :=
    ((Hurewicz.hurewiczAddEquiv ULift.moduleEquiv (p e)).trans a).toMultiplicative.isCyclic.2
      inferInstance
  have hr : (FundamentalGroup.map p e).range = derivedSeries (FundamentalGroup W (p e)) 1 := by
    rw [derivedSeries_one]
    exact hker.symm.trans (MonoidHom.ker_eq_commutator_of_isCyclic_abelianization ψ hψ)
  ext g
  rw [← MulOpposite.op_unop g, FurtherNotions.Wall.op_mem_derivedSeries_iff, ← hr]
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨γ.unop, (Hurewicz.mapOfEq_rfl p e ▸ MulOpposite.op_injective hγ :)⟩
  · rintro ⟨γ, hγ⟩
    exact ⟨.op γ, congrArg MulOpposite.op (by rw [← hγ, ← Hurewicz.mapOfEq_rfl]; rfl)⟩

end IsInfiniteCyclicCovering

/-- A regular covering of a space with infinite cyclic first homology that belongs to the
commutator subgroup is infinite cyclic. -/
theorem FurtherNotions.Wall.exists_isInfiniteCyclicCovering [PathConnectedSpace E] {p : C(E, W)}
    (hp : IsNormalCovering p) (hs : Function.Surjective p) (a : integralH1 W ≃+ ℤ) {e : E}
    (hr : (FundamentalGroup.Concat.map p (rfl : p e = p e)).range = derivedSeries _ 1) :
    ∃ t : E ≃ₜ E, IsInfiniteCyclicCovering p t := by
  have := hs.pathConnectedSpace p.continuous
  let _ : MulAction (deckTransformations p) E :=
    { smul := fun τ x => τ.1 x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hq : IsQuotientCoveringMap p (deckTransformations p) :=
    { toIsQuotientMap := hp.isCoveringMap.isQuotientMap hs
      continuous_const_smul := fun τ => τ.1.continuous
      apply_eq_iff_mem_orbit := fun {x y} => by
        constructor
        · intro h
          obtain ⟨τ, hτ, h⟩ := hp.exists_deck y x h.symm
          exact ⟨⟨τ, hτ⟩, h⟩
        · rintro ⟨τ, rfl⟩
          exact congrFun τ.2 y
      disjoint := fun x => by
        obtain ⟨U, hU, hx, hinj⟩ := hp.isCoveringMap.isLocalHomeomorph.isLocallyInjective x
        refine ⟨U, hU.mem_nhds hx, fun τ => ?_⟩
        rintro ⟨_, ⟨y, hy, rfl⟩, hτy⟩
        exact Subtype.ext (hp.isCoveringMap.eq_one_of_apply_eq (congrFun τ.2)
          (hinj hτy hy (congrFun τ.2 y))) }
  let b : Abelianization (FundamentalGroup W (p e)) ≃* Multiplicative ℤ :=
    ((Hurewicz.hurewiczAddEquiv ULift.moduleEquiv (p e)).trans a).toMultiplicative
  let ψ : FundamentalGroup W (p e) →* Multiplicative ℤ := b.toMonoidHom.comp Abelianization.of
  have hψ : Function.Surjective ψ := b.surjective.comp QuotientGroup.mk_surjective
  let x : p ⁻¹' {p e} := ⟨e, rfl⟩
  have hker : (hq.fundamentalGroupToMulOpposite x).ker = ψ.ker := by
    rw [hq.ker_fundamentalGroupToMulOpposite, hq.ker_monodromyPerm x]
    ext g
    trans g ∈ derivedSeries (FundamentalGroup W (p e)) 1
    · rw [← op_mem_derivedSeries_iff, ← hr]
      exact ⟨fun ⟨γ, h⟩ => ⟨.op γ, congrArg MulOpposite.op h⟩,
        fun ⟨γ, h⟩ => ⟨γ.unop, MulOpposite.op_injective h⟩⟩
    · rw [derivedSeries_one]
      exact (QuotientGroup.eq_one_iff g).symm.trans (map_eq_one_iff b b.injective).symm
  let θ : (deckTransformations p)ᵐᵒᵖ ≃* Multiplicative ℤ :=
    (QuotientGroup.quotientKerEquivOfSurjective _
      (hq.fundamentalGroupToMulOpposite_surjective (e := x))).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hker).trans
        (QuotientGroup.quotientKerEquivOfSurjective ψ hψ))
  let t := (θ.symm (.ofAdd 1)).unop
  have ht : ∀ n : ℤ, t.1 ^ n = (θ.symm (.ofAdd n)).unop.1 := fun n => by
    rw [← Subgroup.coe_zpow, ← MulOpposite.unop_zpow, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul,
      mul_one]
  refine ⟨t.1, hp.isCoveringMap, hs, inferInstance, fun x y => ⟨fun h => ?_, ?_⟩, fun n x hn => ?_⟩
  · obtain ⟨τ, hτ, h⟩ := hp.exists_deck x y h
    exact ⟨(θ (.op ⟨τ, hτ⟩)).toAdd, by rw [ht, ofAdd_toAdd, θ.symm_apply_apply]; exact h⟩
  · rintro ⟨n, rfl⟩
    rw [ht]
    exact (congrFun (θ.symm (.ofAdd n)).unop.2 x).symm
  · rw [ht] at hn
    have h := hp.isCoveringMap.eq_one_of_apply_eq (congrFun (θ.symm (.ofAdd n)).unop.2) hn
    exact ofAdd_eq_one.1 (θ.symm.map_eq_one_iff.1 (MulOpposite.unop_injective (Subtype.ext h)))
