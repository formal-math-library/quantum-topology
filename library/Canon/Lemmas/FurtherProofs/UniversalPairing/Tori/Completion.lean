/-
Edges of a tree that are conjugate in the profinite completion.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.Completion
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.Separation

/-!
# Edges that are conjugate in the completion

Let a group `G` act on a tree as in `UniversalPairing.exists_normal_forall_exists_smul_eq`.  If an
element `p` of the closure of the stabiliser of a node conjugates an element of one edge at the node
into the closure of the group of another, then an element `u` of the stabiliser carries the first
edge to the second, and `p` is the product of an element of this closure with `u`.

## Main definitions

* `UniversalPairing.HasSeparatedEdges`: this property of a node.

## Main results

* `UniversalPairing.exists_smul_eq_of_conj`
-/

open MulAction

namespace UniversalPairing

/-- The edges at the node `a` are separated in the profinite completion of `G`.  If an element `p`
of the closure of the stabiliser of `a` conjugates a non-trivial element of the edge to `b'` into
the closure of the group of the edge to `b`, then an element of the stabiliser carries the first
edge to the second, and `p` is the product of an element of this closure with it. -/
def HasSeparatedEdges (G : Type*) {α : Type*} [Group G] [MulAction G α] (T : SimpleGraph α)
    (a : α) : Prop :=
  ∀ ⦃b b' : α⦄, T.Adj a b → T.Adj a b' → ∀ x ∈ stabilizer G a ⊓ stabilizer G b', x ≠ 1 →
    ∀ p : permLimit G, (∀ k, ∃ u ∈ stabilizer G a, permProj G k p = u) →
      (∀ k, ∃ y ∈ stabilizer G a ⊓ stabilizer G b,
        permProj G k (p * toPermLimit G x * p⁻¹) = y) →
      ∃ u ∈ stabilizer G a, u • b' = b ∧
        ∀ k, ∃ y ∈ stabilizer G a ⊓ stabilizer G b, permProj G k p = (y * u : G)

variable {G α : Type*} [Group G] [MulAction G α]

/-- **Edges that are conjugate in the completion are equivalent.** -/
theorem exists_smul_eq_of_conj [Group.FG G] {a b b' : α} {x : G}
    (h : ∀ (N : Subgroup G) [N.Normal] [N.FiniteIndex], ∃ M : Subgroup G, M.Normal ∧ M.FiniteIndex ∧
      M ≤ N ∧ ∀ g ∈ stabilizer G a, ∀ y ∈ stabilizer G a ⊓ stabilizer G b,
        g * x * g⁻¹ * y⁻¹ ∈ M → ∃ h ∈ stabilizer G a, h ∈ N ∧ (h * g) • b' = b) {p : permLimit G}
    (hp : ∀ k, ∃ u ∈ stabilizer G a, permProj G k p = u)
    (hpx : ∀ k, ∃ y ∈ stabilizer G a ⊓ stabilizer G b,
      permProj G k (p * toPermLimit G x * p⁻¹) = y) :
    ∃ u ∈ stabilizer G a, u • b' = b ∧ ∀ k, ∃ y ∈ stabilizer G a ⊓ stabilizer G b,
      permProj G k p = (y * u : G) := by
  have key : ∀ k, ∃ u ∈ stabilizer G a, u • b' = b ∧ permProj G k p = u := fun k => by
    obtain ⟨M, hM, hM', hMN, hMx⟩ := h (permKernel G k)
    set l := max k (Nat.card (G ⧸ M))
    obtain ⟨g, hg, hpg⟩ := hp l
    obtain ⟨y, hy, hpy⟩ := hpx l
    have hlM : permKernel G l ≤ M := by
      have h := permKernel_le_ker (k := l) (le_max_right _ _) (QuotientGroup.mk' M)
      rwa [QuotientGroup.ker_mk'] at h
    obtain ⟨w, hw, hwN, hwb⟩ := hMx g hg y hy (hlM ((QuotientGroup.eq_one_iff _).1 (by
      rw [map_mul, map_mul, map_inv, hpg, permProj_toPermLimit] at hpy
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
      exact hpy)))
    have hpk : permProj G k p = g := by
      have h := ker_permProj_antitone (le_max_left k _) (x := p * (toPermLimit G g)⁻¹)
        (by rw [MonoidHom.mem_ker, map_mul, map_inv, hpg]; exact mul_inv_cancel _)
      rwa [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at h
    exact ⟨w * g, mul_mem hw hg, hwb, by
      rw [hpk, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff w).2 hwN, one_mul]⟩
  obtain ⟨u, hu, hub, -⟩ := key 0
  refine ⟨u, hu, hub, fun k => ?_⟩
  obtain ⟨v, hv, hvb, hpv⟩ := key k
  refine ⟨v * u⁻¹, Subgroup.mem_inf.2 ⟨mul_mem hv (inv_mem hu), ?_⟩, by
    rw [inv_mul_cancel_right]; exact hpv⟩
  rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff.2 hub.symm, hvb]

end UniversalPairing
