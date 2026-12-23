/-
Horizontal classes of a group that acts on a tree, and hyperbolic automorphisms.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.Horizontal
import Canon.Published3.BassSerre.HyperbolicAutomorphism

/-!
# Horizontal classes and hyperbolic automorphisms

A group acts on a tree.  The proofs call a class of elements with common powers horizontal when no
member fixes a vertex.  This means that the members are hyperbolic automorphisms of the tree: they
fix no vertex and exchange the ends of no edge.

## Main results

* `Published3.Links.HorizontalClass.isHorizontal_iff`
-/

open SimpleGraph MulAction Canon.TreeSplitting LowDimensionalTopology.Splitting UniversalPairing
open Published3.BassSerre (IsHyperbolic)

namespace Published3.Links.HorizontalClass

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}

/-- The automorphism of a graph by which a group element acts. -/
def actionIso (hadj : PreservesAdj G T) (h : G) : T ≃g T where
  toEquiv := toPerm h
  map_rel_iff' := fun {v w} => ⟨fun e => by simpa using hadj h⁻¹ e, fun e => hadj h e⟩

variable (hT : T.IsTree) (hadj : PreservesAdj G T) {h : G}
include hT

/-- A hyperbolic automorphism moves some vertex along a line. -/
theorem exists_between (hh : IsHyperbolic (actionIso hadj h)) :
    ∃ v, Between T (h⁻¹ • v) (h • v) v := by
  have hdist : ∀ (g : G) x y, T.dist (g • x) (g • y) = T.dist x y := fun g x y =>
    Canon.TreePotential.dist_smul hT hadj g x y
  -- a vertex that is moved least
  obtain ⟨v₀⟩ := hT.connected.nonempty
  have hex : ∃ l, ∃ x : V, T.dist x (h • x) = l := ⟨_, v₀, rfl⟩
  classical
  obtain ⟨u, hu⟩ := Nat.find_spec hex
  have hmin : ∀ x, T.dist u (h • u) ≤ T.dist x (h • x) := fun x =>
    hu.trans_le (Nat.find_min' hex ⟨x, rfl⟩)
  refine ⟨u, by_contra fun hne => ?_⟩
  -- otherwise the first steps towards both translates are the same
  obtain ⟨a, ha, h1, h2⟩ := exists_adj_of_dist_ne hT (r := u) (s := h⁻¹ • u) (t := h • u)
    fun e => hne ((congrArg (· + T.dist u (h • u)) dist_comm).trans e.symm)
  have h3 : T.dist u (h⁻¹ • u) = T.dist u (h • u) := by
    rw [← hdist h, smul_inv_smul, dist_comm]
  have h4 : T.dist u (h • a) + 1 = T.dist u (h • u) := by
    rw [← h3, ← h1, ← hdist h a, smul_inv_smul, dist_comm]
  have ha' := dist_eq_one_iff_adj.2 ha
  have h5 : T.dist (h • a) (h • u) = 1 := by rw [hdist, dist_comm, ha']
  obtain hl | hl := Nat.lt_or_ge (T.dist u (h • u)) 2
  · -- an edge with its ends exchanged
    obtain rfl : a = h • u := hT.connected.dist_eq_zero_iff.1 (by omega)
    have e : T.dist u (h • h • u) = 0 := by omega
    exact hh.2 u ha (hT.connected.dist_eq_zero_iff.1 e).symm
  · -- a vertex that is moved less
    have h6 : Between T u (h • u) a := by
      unfold Between
      omega
    have h7 : Between T u (h • u) (h • a) := by
      unfold Between
      omega
    have h8 := h6.dist_eq hT h7 (by omega)
    have h9 := hmin a
    omega

/-- The class of a group element is horizontal when the element acts as a hyperbolic
automorphism. -/
theorem isHorizontal_mk_iff :
    (PowerClass.mk h).IsHorizontal V ↔ IsHyperbolic (actionIso hadj h) := by
  refine ⟨fun hc => ⟨fun v hv => hc v (PowerClass.meets_mk.2 ⟨1, one_ne_zero, ?_⟩),
    fun v _ hv => hc v (PowerClass.meets_mk.2 ⟨2, two_ne_zero, ?_⟩)⟩, fun hh v hv => ?_⟩
  · rw [zpow_one]
    exact hv
  · rw [zpow_two, mem_stabilizer_iff, mul_smul]
    exact hv
  · obtain ⟨m, hm, hw⟩ := PowerClass.meets_mk.1 hv
    obtain ⟨u, hu⟩ := exists_between hT hadj hh
    exact hh.1 u (smul_eq_of_zpow_smul_eq hT hadj hu hm hw)

/-- **Horizontal classes and hyperbolic automorphisms.** A class of elements with common powers is
horizontal if and only if its members act on the tree as hyperbolic automorphisms. -/
theorem isHorizontal_iff {c : PowerClass G} :
    c.IsHorizontal V ↔ ∀ h, PowerClass.mk h = c → IsHyperbolic (actionIso hadj h) := by
  refine ⟨fun hc h e => (isHorizontal_mk_iff hT hadj).1 (e ▸ hc), fun hc => ?_⟩
  obtain ⟨h, rfl⟩ := PowerClass.mk_surjective c
  exact (isHorizontal_mk_iff hT hadj).2 (hc h rfl)

end Published3.Links.HorizontalClass
