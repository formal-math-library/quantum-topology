/-
One-handles between different pairs of components.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.Connected
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Uniqueness.Attach

/-!
# One-handles between different pairs of components

One-handles between different pairs of components of a link can be attached in either order.

## Main results

* `FurtherNotions.KnotFloer.IsOrientedNecks.exists_joinsComponents`.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

universe u

/-- Two components that a handle does not join remain different. -/
private theorem notMem_range_of_notMem {M N : Type*} [TopologicalSpace M] [ChartedSpace V3 M]
    [TopologicalSpace N] [ChartedSpace V3 N] {i : N → M} {G : Unit → ℝ × S2 → N}
    {b : Unit → Bool → V3 → M} {l l' : ℕ} {L : Knot.Link (𝓡 3) M l} {L' : Knot.Link (𝓡 3) N l'}
    (h : IsLinkNecks i G b L L') {c c' : Bool → Fin l} (hc : ∀ k, b () k 0 ∈ range (L (c k)))
    (hc' : Injective c') {k₀ : Bool} (hk : c' k₀ ∉ range c) {x : Bool → N}
    (hx : ∀ k, x k ∉ middles G ∧ i (x k) ∈ range (L (c' k))) (a : Fin l')
    (ha : x true ∈ range (L' a)) : x false ∉ range (L' a) := fun ha' => by
  have key := h.eq_of_mem_range (f := fun a => a = c' k₀) (fun _ a a' h₁ h₂ => by
    rw [L.eq_of_mem_range h₁ (hc _), L.eq_of_mem_range h₂ (hc _)]
    exact propext (iff_of_false (fun h => hk ⟨_, h⟩) fun h => hk ⟨_, h⟩)) ha ha' (hx _).1 (hx _).1
    (hx _).2 (hx _).2
  cases k₀
  · exact Bool.false_ne_true (hc' (key.mpr rfl)).symm
  · exact Bool.false_ne_true (hc' (key.mp rfl))

/-- **Handles between different pairs of components** can be attached in either order. -/
theorem IsOrientedNecks.exists_joinsComponents {M N₁ : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace V3 M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N₁] [T2Space N₁]
    [ChartedSpace V3 N₁] [IsManifold (𝓡 3) ∞ N₁] {l : ℕ} {o : Manifold.Orientation (𝓡 3) M}
    {L : Knot.Link (𝓡 3) M (l + 3)} {o₁ : Manifold.Orientation (𝓡 3) N₁}
    {L₁ : Knot.Link (𝓡 3) N₁ (l + 2)} {i₁ : N₁ → M} {G₁ : Unit → ℝ × S2 → N₁}
    {b₁ : Unit → Bool → V3 → M} (h₁ : IsOrientedNecks o L o₁ L₁ i₁ G₁ b₁)
    {c₁ c₂ : Bool → Fin (l + 3)} (hc₁ : ∀ k, b₁ () k 0 ∈ range (L (c₁ k))) (hi₁ : Injective c₁)
    (hi₂ : Injective c₂) {k₁ k₂ : Bool} (hk₁ : c₁ k₁ ∉ range c₂) (hk₂ : c₂ k₂ ∉ range c₁) :
    ∃ (N₂ : Type u) (_ : TopologicalSpace N₂) (_ : T2Space N₂) (_ : ChartedSpace V3 N₂)
      (_ : IsManifold (𝓡 3) ∞ N₂) (o₂ : Manifold.Orientation (𝓡 3) N₂)
      (L₂ : Knot.Link (𝓡 3) N₂ (l + 2)) (i₂ : N₂ → M) (G₂ : Unit → ℝ × S2 → N₂)
      (b₂ : Unit → Bool → V3 → M) (N : Type u) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : ChartedSpace V3 N) (_ : IsManifold (𝓡 3) ∞ N) (o' : Manifold.Orientation (𝓡 3) N)
      (L' : Knot.Link (𝓡 3) N (l + 1)), IsOrientedNecks o L o₂ L₂ i₂ G₂ b₂ ∧
        (∀ k, b₂ () k 0 ∈ range (L (c₂ k))) ∧ JoinsComponents o₁ L₁ o' L' ∧
          JoinsComponents o₂ L₂ o' L' := by
  -- the second handle, on the manifold with the first one
  choose a s hm hs using fun k => h₁.exists_mem_range_notMem (c₂ k) finite_empty
  choose f hf hf0 using fun k => exists_isFoot (-o₁) L₁ (a k) (s k)
  have hx : ∀ k, f k 0 ∉ middles G₁ ∧ i₁ (f k 0) ∈ range (L (c₂ k)) := fun k =>
    hf0 k ▸ ⟨hm k, (hs k).1⟩
  obtain ⟨N, _, _, _, _, o', L', i, G, b, hL', h, hb⟩ := exists_isOrientedNecks_of_isFoot hf
    (notMem_range_of_notMem h₁.toIsLinkNecks hc₁ hi₂ hk₂ hx)
  have : Nonempty N := ⟨L' 0 0⟩
  -- both handles, in the other order
  obtain ⟨r, -, G', h'⟩ := h₁.exists_comp h fun _ k => hb k ▸ (hx k).1
  replace h' := h'.reindex (Equiv.sumComm Unit Unit)
  have hb₂ : ∀ k, i₁ (b () k (r • 0)) ∈ range (L (c₂ k)) := fun k => by
    rw [smul_zero, hb]
    exact (hx k).2
  obtain ⟨N₂, _, _, _, _, o₂, L₂, i₂, G₂, h₂⟩ := exists_isOrientedNecks o (L := L)
    (b := fun k y => i₁ (b () k (r • y))) (h'.isLocalDiffeomorphAt_ball (.inl ()))
    (fun k k' y hy y' hy' e => (h'.eq_of_ball_eq (.inl ()) (.inl ()) k k' y hy y' hy' e).2)
    (h'.preservesAt_ball (.inl ())) (h'.ball_mem_link (.inl ())) (h'.runsAlong_ball (.inl ()))
    fun a ha ha' => Bool.false_ne_true (hi₂ ((L.eq_of_mem_range (hb₂ _) ha').trans
      (L.eq_of_mem_range ha (hb₂ _))))
  have : Nonempty N₂ := ⟨L₂ 0 0⟩
  obtain ⟨i₃, b₃, h₃, -, hb₃⟩ := h'.exists_split h₂
  have hx' : ∀ k, b₃ () k 0 ∉ middles G₂ ∧ i₂ (b₃ () k 0) ∈ range (L (c₁ k)) := fun k => by
    obtain ⟨h₄, h₅⟩ := hb₃ () k 0 (mem_ball_self one_pos)
    refine ⟨h₄, h₅ ▸ ?_⟩
    show b₁ () k (r • 0) ∈ _
    rw [smul_zero]
    exact hc₁ k
  exact ⟨N₂, _, inferInstance, _, inferInstance, o₂, L₂, i₂, G₂, _, N, _, inferInstance, _,
    inferInstance, o', L', h₂, hb₂, hL', joinsComponents_iff_exists_isOrientedNecks.2
      ⟨i₃, _, b₃, h₃, notMem_range_of_notMem h₂.toIsLinkNecks hb₂ hi₁ hk₁ hx'⟩⟩

end FurtherNotions.KnotFloer
