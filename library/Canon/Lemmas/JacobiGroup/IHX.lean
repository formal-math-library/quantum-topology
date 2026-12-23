/-
The IHX relation for Jacobi diagrams, from the STU relation.
-/
import Canon.Lemmas.JacobiGroup.InnerLeg

/-!
# The IHX relation

The group `A_k` of strict uni-trivalent graphs on a 1-manifold is defined by the STU relation and
framing independence. The IHX relation follows: the three graphs obtained from one another by
moving three of the edges next to an inner edge cyclically have the sum zero.

The proof is by induction on the number of half-edges, as for antisymmetry. If a leg is not next to
the inner edge, then the STU relation at this leg reduces the claim to smaller graphs. Otherwise the
symmetries of the four edges next to the inner edge move the leg to the one that stays fixed.

## Main results

* `UniTrivalentGraph.jacobiClass_ihxMove`: the IHX relation.
-/

open Set

namespace UniTrivalentGraph

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P : LinkPattern 𝓜 M} {k : ℕ} {D : UniTrivalentGraph P.Source} {u : D.HalfEdge}

/-- The permutations of four edges next to an inner edge that keep the pairs of edges at its ends or
exchange them, and do not change the class. -/
def kleinPerms : Finset (Equiv.Perm (Fin 4)) :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 1 * Equiv.swap 2 3 * (Equiv.swap 0 2 * Equiv.swap 1 3)}

namespace IsInner

variable (hu : D.IsInner u)

include hu

theorem jacobiClass_glue_mul {g : Equiv.Perm (Fin 4)} (hg : g ∈ kleinPerms)
    (σ : Equiv.Perm (Fin 4)) : jacobiClass k (hu.glue (g * σ)) = jacobiClass k (hu.glue σ) := by
  have h1 (ρ : Equiv.Perm (Fin 4)) : jacobiClass k (hu.glue (Equiv.swap 0 2 * Equiv.swap 1 3 * ρ)) =
      jacobiClass k (hu.glue ρ) :=
    (congrArg _ (hu.glue_glue ρ _).symm).trans (hu.isInner_glue ρ).jacobiClass_glue_exchange
  simp only [kleinPerms, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · rw [one_mul]
  · rw [mul_assoc, hu.jacobiClass_glue_swap_swap]
  · exact h1 σ
  · rw [mul_assoc, mul_assoc, hu.jacobiClass_glue_swap_swap, h1]

/-- The IHX relation, if a leg is next to the inner edge. -/
theorem jacobiClass_glue_add_add_of_leg (hD : IsGenerator P k D) {h₀ : D.HalfEdge} (h : D.IsLeg h₀)
    {i : Fin 4} (hi : D.pair h₀ = hu.slots i) :
    jacobiClass k D + jacobiClass k (hu.glue (Equiv.swap 0 1 * Equiv.swap 1 2)) +
      jacobiClass k (hu.glue (Equiv.swap 0 1 * Equiv.swap 1 2 *
        (Equiv.swap 0 1 * Equiv.swap 1 2))) = 0 := by
  set τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hi3 : ∀ i : Fin 4, ∃ g ∈ kleinPerms, g i = 3 := by decide
  obtain ⟨g, hg, hgi⟩ := hi3 i
  have hK : ∀ g ∈ kleinPerms, ∃ g' ∈ kleinPerms, τ * g = g' * τ := by decide
  obtain ⟨g', hg', h1⟩ := hK g hg
  obtain ⟨g'', hg'', h2⟩ := hK g' hg'
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hD.1.1 h₀ h.rot_self)
  obtain ⟨f, hf⟩ := hD.exists_isFreeArc ha
  have hg0 := hu.slotPerm_of_notMem g (hu.notMem_range_slots_of_rot_eq h.rot_self)
  have H : IsInnerLeg k (hu.glue g) u h₀ f :=
    { toIsFreeArc := hf
      isGenerator := hu.isGenerator_glue hD g
      isInner := hu.isInner_glue g
      rot_self := h.rot_self
      pair_eq := by
        rw [hu.glue_pair_self]
        have h3 := hu.glue_pair g h₀
        rw [hg0, hi, hu.slotPerm_slots, hgi] at h3
        exact h3 }
  have h4 := H.jacobiClass_add_add
  have h5 : jacobiClass k (hu.glue g) = jacobiClass k D := by
    have h5 := hu.jacobiClass_glue_mul (k := k) hg 1
    rwa [mul_one, hu.glue_one] at h5
  have h6 : τ * τ * g = g'' * (τ * τ) := by rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]
  rwa [hu.glue_glue, hu.glue_glue, h5, h1, h6, hu.jacobiClass_glue_mul hg',
    hu.jacobiClass_glue_mul hg''] at h4

/-- The IHX relation for the permutations of the edges next to an inner edge. -/
theorem jacobiClass_glue_add_add (hD : IsGenerator P k D) :
    jacobiClass k D + jacobiClass k (hu.glue (Equiv.swap 0 1 * Equiv.swap 1 2)) +
      jacobiClass k (hu.glue (Equiv.swap 0 1 * Equiv.swap 1 2 *
        (Equiv.swap 0 1 * Equiv.swap 1 2))) = 0 := by
  induction hn : Fintype.card D.HalfEdge using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    obtain ⟨h₀, f, T, U, h, hf, hT, hU, hT', hU', hTn, hUn⟩ := hD.exists_isSTUResolution hu.rot_ne
    by_cases h1 : D.pair h₀ ∈ range hu.slots
    · obtain ⟨i, hi⟩ := h1
      exact hu.jacobiClass_glue_add_add_of_leg hD h hi.symm
    · have h2 : ¬ D.IsAt u (D.pair h₀) := by
        rintro (e | e)
        · refine hu.rot_pair_ne ?_
          rw [← e, D.pair_pair, h.rot_self]
        · exact h1 (hu.mem_range_slots.2 (e.imp_right .inl))
      have h3 : ¬ D.IsAt (D.pair u) (D.pair h₀) := by
        rintro (e | e)
        · exact hu.rot_ne (D.pair_injective e ▸ h.rot_self)
        · exact h1 (hu.mem_range_slots.2 (.inr (.inr e)))
      obtain ⟨t, ht, hTt⟩ := hu.exists_isSTUResolution_glue hT h h2 h3
      obtain ⟨s, hs, hUs⟩ := hu.exists_isSTUResolution_glue hU h h2 h3
      have key (ρ : Equiv.Perm (Fin 4)) : jacobiClass k (hu.glue ρ) =
          jacobiClass k (ht.glue ρ) - jacobiClass k (hs.glue ρ) := by
        have h4 := hu.glue_pair_of_notMem ρ (hu.notMem_range_slots_of_rot_eq h.rot_self) h1
        refine jacobiClass_eq_sub (hu.isGenerator_glue hD ρ) ⟨h.rot_self, ?_⟩ hf rfl rfl (hTt ρ)
          (hUs ρ)
        rw [h4]
        exact h.rot_pair_ne
      rw [jacobiClass_eq_sub hD h hf rfl rfl hT hU, key, key,
        ← sub_eq_zero.2 ((ih _ (hn ▸ hTn) ht hT' rfl).trans (ih _ (hn ▸ hUn) hs hU' rfl).symm)]
      abel

end IsInner

/-- **IHX.** The three graphs that differ by a cyclic permutation of three edges next to an inner
edge have the sum zero. -/
theorem jacobiClass_ihxMove (hu : D.IsInner u) : jacobiClass k D + jacobiClass k (D.ihxMove u) +
    jacobiClass k ((D.ihxMove u).ihxMove u) = 0 := by
  rw [hu.ihxMove_ihxMove_eq_glue, hu.ihxMove_eq_glue]
  by_cases hD : IsGenerator P k D
  · exact hu.jacobiClass_glue_add_add hD
  · have h1 (σ : Equiv.Perm (Fin 4)) : jacobiClass k (hu.glue σ) = 0 := by
      refine jacobiClass_of_not_isGenerator fun h => hD ?_
      have h2 := (hu.isInner_glue σ).isGenerator_glue h σ⁻¹
      rwa [hu.glue_glue, inv_mul_cancel, hu.glue_one] at h2
    rw [jacobiClass_of_not_isGenerator hD, h1, h1, add_zero, add_zero]

end UniTrivalentGraph
