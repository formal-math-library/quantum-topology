/-
Two components of a link are joined through one neck.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.Framed
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.OneHandle
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.Oriented

/-!
# One handle

Two components of a link are joined through a one-handle if and only if they are continued through
one neck.

## Main results

* `FurtherNotions.KnotFloer.joinsComponents_iff_exists_isOrientedNecks`.
* `FurtherNotions.KnotFloer.exists_isOrientedNecks`: two components of a link can be joined, along given
  balls.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

universe u

section Joins

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace V3 N] [IsManifold (𝓡 3) ∞ N] {l : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M (l + 1)}
  {o' : Manifold.Orientation (𝓡 3) N} {L' : Knot.Link (𝓡 3) N l}

/-- Two components that are joined through a one-handle are continued through one neck. -/
theorem JoinsComponents.Through.exists_isOrientedNecks {S : Manifold.FramedSphere.Embedding o 0 3}
    {i : N → M} {B : Set N} (h : JoinsComponents.Through S i B L o' L') :
    ∃ (G : Unit → ℝ × S2 → N) (b : Unit → Bool → V3 → M), IsOrientedNecks o L o' L' i G b ∧
      (∀ a, b () true 0 ∈ range (L a) → b () false 0 ∉ range (L a)) ∧
        S.core = range fun k => b () k 0 := by
  obtain ⟨hS, hB, hil, hii, hio, him, hcar, hdir⟩ := h
  have hU : ⋃ _ : Unit, B = B := iUnion_const B
  obtain ⟨G, b, h, hm, hb⟩ := exists_isLinkNecks_of_isBeltSphere (ι := Unit)
    (S := fun _ => S) (B := fun _ => B) (fun _ => ⟨hS, hB⟩)
    (fun j j' h => (h (Subsingleton.elim j j')).elim) (fun x hx => hil ⟨x, hU ▸ hx⟩)
    (by rwa [hU]) (by rw [hU, him, iUnion_const]) (by rwa [hU]) (by rwa [hU])
  have hcore : S.core = range fun k => b () k 0 := by
    rw [← centres_unit, ← compl_inj_iff, ← h.image, hm, hU, him]
  refine ⟨G, b, ⟨h, hm.trans hU ▸ hio, hb⟩, fun c hc hc' => ?_, hcore⟩
  obtain ⟨a, ha, haS⟩ := hS
  have key : ∀ k, b () k 0 ∈ range (L c) →
      ∃ u, S.toFun (u, ⟨0, mem_closedBall_self zero_le_one⟩) = b () k 0 ∧ a u = c := fun k hk => by
    obtain ⟨u, hu⟩ : b () k 0 ∈ S.core := hcore ▸ mem_range_self k
    obtain ⟨-, s, hs, -⟩ := haS u
    obtain ⟨t, ht⟩ := hk
    exact ⟨u, hu, (L.injective (hs.symm.trans (hu.trans ht.symm))).1⟩
  obtain ⟨u, hu, rfl⟩ := key _ hc
  obtain ⟨v, hv, e⟩ := key _ hc'
  obtain rfl := ha e
  exact Bool.false_ne_true (h.eq_of_ball_eq () () _ _ 0 (mem_ball_self one_pos) 0
    (mem_ball_self one_pos) (hv.symm.trans hu)).2.1

/-- **Two components are joined** if and only if they are continued through one neck. -/
theorem joinsComponents_iff_exists_isOrientedNecks : JoinsComponents o L o' L' ↔
    ∃ (i : N → M) (G : Unit → ℝ × S2 → N) (b : Unit → Bool → V3 → M),
      IsOrientedNecks o L o' L' i G b ∧
        ∀ a, b () true 0 ∈ range (L a) → b () false 0 ∉ range (L a) := by
  constructor
  · rintro ⟨S, i, B, h⟩
    obtain ⟨G, b, h, hne, -⟩ := h.exists_isOrientedNecks
    exact ⟨i, G, b, h, hne⟩
  · rintro ⟨i, G, b, h, hne⟩
    obtain ⟨S, hS, -⟩ := h.exists_framedSphere h.preservesAt_ball fun _ => hne
    obtain ⟨hB, hL, hC⟩ := hS ()
    exact ⟨S (), i, middles G, hL, middles_unit G ▸ hB, fun x => h.isLocalDiffeomorphAt x x.2,
      h.injOn, h.preservesAt, by rw [h.image, centres_unit, hC], h.carrier_eq, h.runsAlong⟩

end Joins

/-- **Two components of a link can be joined**, along given balls. -/
theorem exists_isOrientedNecks {M : Type u} [TopologicalSpace M] [ChartedSpace V3 M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) {l : ℕ}
    {L : Knot.Link (𝓡 3) M (l + 2)} {b : Bool → V3 → M}
    (hb : ∀ k, ∀ y ∈ ball (0 : V3) 1, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b k) y)
    (hbe : ∀ k k', ∀ y ∈ ball (0 : V3) 1, ∀ y' ∈ ball (0 : V3) 1, b k y = b k' y' → k = k' ∧ y = y')
    (hbo : ∀ k, ∀ y ∈ ball (0 : V3) 1,
      (Manifold.Orientation.euclidean 3).PreservesAt (bif k then -o else o) (b k) y)
    (hbL : ∀ k, ∀ y ∈ ball (0 : V3) 1, b k y ∈ L.carrier ↔ y 1 = 0 ∧ y 2 = 0)
    (hrun : ∀ k, L.RunsAlong (fun s => b k (axis k s)) 0)
    (hne : ∀ a, b true 0 ∈ range (L a) → b false 0 ∉ range (L a)) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T2Space N) (_ : ChartedSpace V3 N)
      (_ : IsManifold (𝓡 3) ∞ N) (o₁ : Manifold.Orientation (𝓡 3) N)
      (L₁ : Knot.Link (𝓡 3) N (l + 1)) (i : N → M) (G : Unit → ℝ × S2 → N),
      IsOrientedNecks o L o₁ L₁ i G fun _ => b := by
  have := L.t2Space
  obtain ⟨N, _, _, _, _, o₁, i, G, hG, hi⟩ := exists_isNeck o
    (fun k y hy => (hb k y hy).contMDiffAt.contMDiffWithinAt)
    (fun k y hy y' hy' e => (hbe k k y hy y' hy' e).2)
    (disjoint_left.2 fun x ⟨y, hy, hyx⟩ ⟨y', hy', hyx'⟩ => Bool.false_ne_true
      (hbe _ _ y' hy' y hy (hyx'.trans hyx.symm)).1) hbo
  have hn := isNecks_of_isNeck hG
  obtain ⟨L₁, hL₁, hL₁'⟩ := hn.exists_joined hrun hne
  exact ⟨N, _, inferInstance, _, inferInstance, o₁, L₁, i, fun _ => G,
    ⟨hn, fun _ => hbL, fun _ => hrun, hL₁, hL₁'⟩, fun x hx => hi x (middles_unit (fun _ => G) ▸ hx),
    fun _ => hbo⟩

end FurtherNotions.KnotFloer
