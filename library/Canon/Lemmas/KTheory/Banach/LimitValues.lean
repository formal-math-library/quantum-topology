/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Continuity
import Canon.Lemmas.KTheory.Banach.ZeroAtInftyMaps

/-!
# Functions with values in a directed system with surjections to its limit

When the maps to the limit are surjective, the functions vanishing at infinity with values in a
limit cone form a limit cone again, so that the continuity of equivariant `K_0` holds for the
suspensions.

## Main results

* `KTheory.AlgAction.IsLimitCone.mapValues`: the limit cone of functions.
-/

open scoped ZeroAtInfty Topology
open ZeroAtInftyContinuousMap

namespace KTheory.AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A]
  {ι : Type*} [Preorder ι] {Bs : ι → Type*} [∀ i, NonUnitalNormedRing (Bs i)]
  [∀ i, NormedSpace ℂ (Bs i)] {α : AlgAction G A} {βs : ∀ i, AlgAction G (Bs i)}
  {t : ∀ {i j}, i ≤ j → Bs i →ₙₐ[ℂ] Bs j} {s : ∀ i, Bs i →ₙₐ[ℂ] A}
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [∀ i, IsScalarTower ℂ (Bs i) (Bs i)]
  [∀ i, SMulCommClass ℂ (Bs i) (Bs i)] [CompleteSpace A] [∀ i, CompleteSpace (Bs i)]
  (X : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [ParacompactSpace X]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [∀ i, IsScalarTower ℂ (Bs i) (Bs i)]
  [∀ i, SMulCommClass ℂ (Bs i) (Bs i)] in
/-- **Functions vanishing at infinity with values in a limit cone with surjections to the limit
form a limit cone.** -/
theorem IsLimitCone.mapValues [Nonempty ι] (hL : IsLimitCone Bs α βs t s)
    (hsurj : ∀ i, Function.Surjective (s i))
    (hc : ∀ {i j} (h : i ≤ j), Continuous (t h)) :
    IsLimitCone (fun i => C₀(X, Bs i)) (α.zeroAtInfty X) (fun i => (βs i).zeroAtInfty X)
      (fun h => ZeroAtInftyContinuousMap.mapValues X (t h) (hc h))
      (fun i => ZeroAtInftyContinuousMap.mapValues X (s i) (hL.continuous_cone i)) where
  directed := hL.directed
  equivariant_map h := (hL.equivariant_map h).mapValues _
  equivariant_cone i := (hL.equivariant_cone i).mapValues _
  continuous_cone i := continuous_mapValues X (s i) _
  map_map h h' f := ZeroAtInftyContinuousMap.ext fun x => hL.map_map h h' (f x)
  cone_map h f := ZeroAtInftyContinuousMap.ext fun x => hL.cone_map h (f x)
  norm_map_le h f := norm_le_of_forall (norm_nonneg f) fun x =>
    (hL.norm_map_le h (f x)).trans (f.norm_apply_le_norm x)
  dense a ε hε := by
    let i : ι := Classical.arbitrary ι
    obtain ⟨f, hf⟩ := exists_forall_apply_eq_of_surjective
      ({ toFun := s i, map_add' := map_add (s i), map_smul' := map_smul (s i),
         cont := hL.continuous_cone i } : Bs i →L[ℂ] A) (hsurj i) a
    refine ⟨i, f, ?_⟩
    rw [show ZeroAtInftyContinuousMap.mapValues X (s i) _ f - a = 0 from
      sub_eq_zero.2 (ZeroAtInftyContinuousMap.ext hf), norm_zero]
    exact hε
  exists_norm_map_lt i f ε hε := by
    obtain ⟨r, hr, hrε⟩ := exists_between hε
    have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr
    obtain ⟨K, hK, hout⟩ := exists_isCompact_forall_norm_lt f hr0
    have hloc : ∀ x : X, ∃ k, ∃ h : i ≤ k, ‖t h (f x)‖ < r := fun x =>
      hL.exists_norm_map_lt i (f x) r
        ((norm_apply_le_norm (ZeroAtInftyContinuousMap.mapValues X (s i) _ f) x).trans_lt hr)
    choose k hk hkr using hloc
    obtain ⟨u, hu⟩ := hK.elim_finite_subcover (fun x => {y | ‖t (hk x) (f y)‖ < r})
      (fun x => isOpen_lt ((hc (hk x)).comp (map_continuous f)).norm continuous_const)
      (fun x _ => Set.mem_iUnion.2 ⟨x, hkr x⟩)
    obtain ⟨j, hij, hj⟩ : ∃ j, i ≤ j ∧ ∀ x ∈ u, k x ≤ j := by
      classical
      clear hu
      induction u using Finset.induction_on with
      | empty => exact ⟨i, le_rfl, by simp⟩
      | insert x u _ ih =>
        obtain ⟨j, hij, hj⟩ := ih
        obtain ⟨m, h₁, h₂⟩ := hL.directed j (k x)
        refine ⟨m, hij.trans h₁, fun z hz => ?_⟩
        rcases Finset.mem_insert.1 hz with rfl | hz
        exacts [h₂, (hj z hz).trans h₁]
    refine ⟨j, hij, lt_of_le_of_lt (norm_le_of_forall hr0.le fun y => ?_) hrε⟩
    rw [ZeroAtInftyContinuousMap.mapValues_apply]
    by_cases hy : y ∈ K
    · obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.1 (hu hy)
      rw [← hL.map_map (hk x) (hj x hx)]
      exact (hL.norm_map_le _ _).trans (le_of_lt hxy)
    · exact (hL.norm_map_le hij _).trans (hout y hy).le

end KTheory.AlgAction
