/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Covering.TransportConj
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.Covering.TransportOfLoops
import Canon.Lemmas.Gauge.FlatBundle.OfTransport
import Mathlib.Topology.ShrinkingLemma

/-!
# Potentials with finitely many quotients

On a space that is locally path-connected and semilocally simply connected a path transport has
potentials over the members of a finite open cover of a compact set whose quotients take finitely
many values.  If a map `r` to the compact set is homotopic to the identity, then the potentials can
be moved by `r` to a finite cover of the whole space.

## Main results

* `PathTransport.exists_loopHom_eq_id`: a transport with values in the fundamental group.
* `PathTransport.exists_finite_potentials`: the potentials over a finite cover.
* `PathTransport.exists_isPotentialOn_preimage`: the potentials over the preimages.
-/

open MulOpposite Set Topology

universe u v w

namespace PathTransport

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- On a path-connected space a path transport with values in the fundamental group takes every
loop at `x` to its class. -/
theorem exists_loopHom_eq_id [PathConnectedSpace X] (x : X) :
    ∃ τ : PathTransport X (FundamentalGroup X x)ᵐᵒᵖ, τ.loopHom x = MonoidHom.id _ := by
  obtain ⟨τ, -, hτ, -⟩ := (trivial X (FundamentalGroup X x)ᵐᵒᵖ).exists_family_of_loops
    (C := Unit) (x := fun _ => x) (fun y => ⟨(), PathConnectedSpace.joined x y, fun _ _ => rfl⟩)
    (V := Bool) (fun b _ => if b then MonoidHom.id _ else 1) false fun _ _ => rfl
  refine ⟨τ true, MonoidHom.ext fun g => ?_⟩
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.unop
  obtain rfl : op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = g :=
    congrArg op hp
  exact (loopHom_apply _ p).trans (hτ true () p)

/-- A path transport has potentials on the members of a finite open cover of a compact set whose
quotients are locally constant with finitely many values. -/
theorem exists_finite_potentials [LocallyCompactSpace X] [T4Space X] [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) (τ : PathTransport X G) {K : Set X} (hK : IsCompact K) :
    ∃ (F : Finset X) (U : F → Set X) (u : F → X → G) (Γ : Finset G), (∀ i, IsOpen (U i)) ∧
      (∀ x ∈ K, ∃ i, x ∈ U i) ∧ (∀ i, τ.IsPotentialOn (U i) (u i)) ∧ ∀ i j, ∀ x ∈ U i ∩ U j,
        u i x * (u j x)⁻¹ ∈ Γ ∧ ∀ᶠ y in 𝓝 x, u i y * (u j y)⁻¹ = u i x * (u j x)⁻¹ := by
  classical
  choose B u hBo hmem hu using τ.exists_isPotentialOn_nhds hX
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover B hBo fun x _ => mem_iUnion.2 ⟨x, hmem x⟩
  obtain ⟨U, hUcov, hUo, hUcl⟩ := exists_subset_iUnion_closure_subset hK.isClosed
    (u := fun i : F => B i) (fun i => hBo i) (fun x _ => toFinite _) (fun x hx => by
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hF hx)
      exact mem_iUnion.2 ⟨⟨b, hb⟩, hxb⟩)
  obtain ⟨N, hN, hKN⟩ := exists_compact_superset hK
  have hc : ∀ i j : F, ∀ x ∈ B i ∩ B j,
      ∀ᶠ y in 𝓝 x, u i y * (u j y)⁻¹ = u i x * (u j x)⁻¹ := fun i j x hx => by
    have hxN := mem_pathComponentIn_self hx
    obtain ⟨c, hc⟩ := ((hu j).mono (pathComponentIn_subset.trans
      inter_subset_right)).exists_const_mul ((hu i).mono (pathComponentIn_subset.trans
        inter_subset_left)) (isPathConnected_pathComponentIn hx)
    filter_upwards [(((hBo i).inter (hBo j)).pathComponentIn x).mem_nhds hxN] with y hy
    rw [hc y hy, hc x hxN, mul_inv_cancel_right, mul_inv_cancel_right]
  have hfin : ∀ i j : F,
      ((fun x => u i x * (u j x)⁻¹) '' (N ∩ (closure (U i) ∩ closure (U j)))).Finite :=
    fun i j => by
      obtain ⟨t, -, ht⟩ := (hN.inter_right
        (isClosed_closure.inter isClosed_closure)).elim_nhds_subcover
          (s := N ∩ (closure (U i) ∩ closure (U j))) _ fun x hx =>
            hc i j x ⟨hUcl i hx.2.1, hUcl j hx.2.2⟩
      refine (t.finite_toSet.image fun x => u i x * (u j x)⁻¹).subset ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht hy)
      exact ⟨x, hx, Eq.symm hxy⟩
  refine ⟨F, fun i => interior N ∩ U i, fun i => u i,
    Finset.univ.biUnion fun p : F × F => (hfin p.1 p.2).toFinset,
    fun i => isOpen_interior.inter (hUo i), fun x hx => ?_,
    fun i => (hu i).mono (inter_subset_right.trans (subset_closure.trans (hUcl i))),
    fun i j x hx => ⟨?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hUcov hx)
    exact ⟨i, hKN hx, hi⟩
  · exact Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, (hfin i j).mem_toFinset.2
      ⟨x, ⟨interior_subset hx.1.1, subset_closure hx.1.2, subset_closure hx.2.2⟩, rfl⟩⟩
  · exact hc i j x ⟨hUcl i (subset_closure hx.1.2), hUcl j (subset_closure hx.2.2)⟩

/-- Along a map `r` homotopic to the identity potentials pull back to potentials, all changed by
one function. -/
theorem exists_isPotentialOn_preimage (τ : PathTransport X G) {r : C(X, X)}
    (hr : (ContinuousMap.id X).Homotopic r) :
    ∃ k : X → G, ∀ {U : Set X} {u : X → G}, τ.IsPotentialOn U u →
      τ.IsPotentialOn (r ⁻¹' U) fun x => u (r x) * k x := by
  obtain ⟨H⟩ := hr
  refine ⟨fun x => (τ.toFun (H.evalAt x))⁻¹, fun {U u} hu a b γ hγ => ?_⟩
  have h := τ.map_homotopic (Path.Homotopic.map_trans_evalAt H γ)
  rw [τ.map_trans, τ.map_trans, hu (γ.map r.continuous) hγ] at h
  have e : τ.toFun (γ.map (ContinuousMap.id X).continuous) = τ.toFun γ :=
    τ.toFun_congr _ _ fun _ => rfl
  rw [e] at h
  rw [eq_mul_inv_of_mul_eq h]
  group

/-- A homomorphism carries potentials to potentials. -/
theorem IsPotentialOn.map {τ : PathTransport X G} {B : Set X} {u : X → G}
    (h : τ.IsPotentialOn B u) {G' : Type w} [Group G'] (φ : G →* G') :
    (τ.map φ).IsPotentialOn B fun x => φ (u x) := fun a b γ hγ => by
  show φ (τ.toFun γ) = _
  rw [h γ hγ, map_mul, map_inv]

end PathTransport
