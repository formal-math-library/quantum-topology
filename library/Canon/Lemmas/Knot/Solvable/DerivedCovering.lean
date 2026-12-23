/-
The regular coverings that belong to the derived series of the fundamental group.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Lemmas.Covering.KernelCovering
import Canon.Topology.Covering.Deck
import Mathlib.GroupTheory.Solvable

/-!
# The coverings of the derived series

A connected space `X` with good local properties has for every `n` a regular covering whose
fundamental group is the `n`-th derived subgroup of `π₁(X)`.  The maps to `X` whose loops lie in
this subgroup lift to the covering.

## Main results

* `FurtherNotions.Wall.exists_derivedCovering`: the covering and the lifts.
-/

open Topology

namespace FurtherNotions.Wall

/-- The derived series does not see the order of the factors. -/
theorem op_mem_derivedSeries_iff {G : Type*} [Group G] {n : ℕ} {g : G} :
    MulOpposite.op g ∈ derivedSeries Gᵐᵒᵖ n ↔ g ∈ derivedSeries G n := by
  rw [← map_derivedSeries_eq (f := (MulEquiv.inv' G).toMonoidHom) (MulEquiv.inv' G).surjective]
  constructor
  · rintro ⟨a, ha, hag⟩
    have h : a⁻¹ = g := MulOpposite.op_injective hag
    exact h ▸ inv_mem ha
  · exact fun h => ⟨g⁻¹, inv_mem h, by simp⟩

/-- A covering whose group has trivial `n`-th derived subgroup has the loops of the `n`-th derived
subgroup of the base. -/
theorem derivedSeries_le_range {E X Q : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group Q]
    [MulAction Q E] {p : C(E, X)} (hp : IsQuotientCoveringMap p Q) {n : ℕ}
    (hQ : derivedSeries Q n = ⊥) (e : E) :
    derivedSeries (FundamentalGroup X (p e)) n ≤
      (FundamentalGroup.mapOfEq p (rfl : p e = p e)).range := by
  refine le_trans (fun g hg => ?_) ((hp.ker_fundamentalGroupToMulOpposite ⟨e, rfl⟩).trans
    (hp.ker_monodromyPerm ⟨e, rfl⟩)).le
  have h := map_derivedSeries_le_derivedSeries (hp.fundamentalGroupToMulOpposite ⟨e, rfl⟩) n
    ⟨g, hg, rfl⟩
  rw [← MulOpposite.op_unop (hp.fundamentalGroupToMulOpposite ⟨e, rfl⟩ g),
    op_mem_derivedSeries_iff, hQ, Subgroup.mem_bot] at h
  exact MulOpposite.unop_injective h

/-- **The covering of the `n`-th derived subgroup**, with the lifts of the maps whose loops lie in
this subgroup. -/
theorem exists_derivedCovering {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X) (n : ℕ) (x : X) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : C(E, X)) (e : E), p e = x ∧ IsNormalCovering p ∧
      Function.Surjective p ∧ PathConnectedSpace E ∧
      (FundamentalGroup.Concat.map p (rfl : p e = p e)).range = derivedSeries _ n ∧
      ∀ (T : Type) [TopologicalSpace T] [PathConnectedSpace T] [LocallyPathConnectedSpace T]
        (f : C(T, X)) (s : T) (a : E), p a = f s →
          (FundamentalGroup.map f s).range ≤ derivedSeries (FundamentalGroup X (f s)) n →
            ∃ F : C(T, E), F s = a ∧ p.comp F = f := by
  let D := derivedSeries (FundamentalGroup X x) n
  obtain ⟨E, _, _, p, hp, ⟨e, rfl⟩, hx, φ, hE, hφ⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroup_mulEquiv_ker hX x (QuotientGroup.mk' D)
      (QuotientGroup.mk'_surjective D)
  have hQ : derivedSeries (FundamentalGroup X (p e) ⧸ D) n = ⊥ := by
    rw [← map_derivedSeries_eq (f := QuotientGroup.mk' D) (QuotientGroup.mk'_surjective D),
      eq_bot_iff]
    rintro _ ⟨g, hg, rfl⟩
    exact (QuotientGroup.eq_one_iff g).2 hg
  let P : C(E, X) := ⟨p, hp.continuous⟩
  refine ⟨E, inferInstance, P, e, rfl, ⟨hp.isCoveringMap, fun a b hab => ?_⟩, hp.surjective, hE, ?_,
    fun T _ _ _ f s a ha hf => ?_⟩
  · obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 hab.symm
    have := hp.toContinuousConstSMul
    exact ⟨Homeomorph.smul g, funext fun c => hp.map_smul g, hg⟩
  · ext g
    rw [← MulOpposite.op_unop g, op_mem_derivedSeries_iff]
    constructor
    · rintro ⟨γ, hγ⟩
      have h := (φ γ.unop).2
      rw [hφ, QuotientGroup.ker_mk'] at h
      exact MulOpposite.op_injective hγ ▸ h
    · intro hg
      obtain ⟨γ, hγ⟩ := φ.surjective ⟨g.unop, by rw [QuotientGroup.ker_mk']; exact hg⟩
      refine ⟨MulOpposite.op γ, congrArg MulOpposite.op ((hφ γ).symm.trans ?_)⟩
      rw [hγ]
  · obtain ⟨F, ⟨hF, hpF⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts_of_range_le
      (f := f) (a₀ := s) (e₀ := a) ha (le_trans hf (by
        revert ha
        generalize f s = y
        rintro rfl
        exact derivedSeries_le_range (p := P) hp hQ a))
    exact ⟨F, hF, ContinuousMap.ext (congrFun hpF)⟩

end FurtherNotions.Wall
