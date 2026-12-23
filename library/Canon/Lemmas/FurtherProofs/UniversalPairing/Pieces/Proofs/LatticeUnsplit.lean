/-
Lattices of hyperbolic space are unsplit.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Unsplit
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.ModelLatticeRigid

/-!
# Lattices do not act on trees with commutative stabilisers of edges

A torsion-free lattice of hyperbolic space acts on a tree so that elements fixing one edge commute.
The elements that carry a vertex to one side of an edge have limits in the boundary.  Only countably
many points are limits of both sides, as the stabiliser of the edge has finitely many limits and
there are countably many cusps.  So one of the two sides has countably many limits, and the edges
lead from these sides to a fixed vertex.

In contrast to `LowDimensionalTopology.Splitting.isRigid_of_lattice`, elements may fix vertices that are far
from each other.

## Main results

* `UniversalPairing.isUnsplit_of_lattice`: lattices are unsplit.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel Canon.TreeSplitting Function LowDimensionalTopology
open LowDimensionalTopology.Splitting Manifold3.JSJBridge

namespace UniversalPairing

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V} {n : ℕ}
  {ρ : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} {p : HalfSpaceModel n} {u a b : V}

variable (ρ p T) in
/-- The limits of the elements that carry a vertex to one side of an edge. -/
def sideLimits (u a b : V) : Set (EuclideanSpace ℝ (Fin n)) :=
  orbitLimits p (ρ '' {g | g • u ∈ half T a b})

/-- Two sides that cover the tree have all limits. -/
theorem sideLimits_union_eq_univ (hn : n ≠ 0) (hΓ : IsTorsionFreeLattice ρ.range) {a' b' : V}
    (h : ∀ v, v ∈ half T a b ∨ v ∈ half T a' b') :
    sideLimits T ρ p u a b ∪ sideLimits T ρ p u a' b' = Set.univ := by
  obtain ⟨k, c, R, hc⟩ := hΓ.exists_cuspSystem hn p
  rw [sideLimits, sideLimits, ← orbitLimits_union, ← Set.image_union,
    ← orbitLimits_eq_univ hn hΓ hc]
  congr 1
  rw [MonoidHom.coe_range, ← Set.image_univ]
  exact congrArg _ (Set.eq_univ_of_forall fun g => h (g • u))

/-- One side of an edge has countably many limits. -/
theorem countable_sideLimits_or (hT : IsCommutativeTree G T) (hn : 2 ≤ n) (hρ : Injective ρ)
    (hΓ : IsTorsionFreeLattice ρ.range) (hab : T.Adj a b) :
    (sideLimits T ρ p u a b).Countable ∨ (sideLimits T ρ p u b a).Countable := by
  classical
  have hsub : ∀ s : Set G, ρ '' s ⊆ (ρ.range : Set _) := fun s _ ⟨g, _, hg⟩ => ⟨g, hg⟩
  have hor : ∀ v, v ∈ half T a b ∨ v ∈ half T b a := mem_half_or hT.isTree
  refine countable_or_countable hn (sideLimits_union_eq_univ (by omega) hΓ hor) ?_
  obtain ⟨k, c, R, hc⟩ := hΓ.exists_cuspSystem (by omega) p
  have hE : (orbitLimits p (ρ '' {g | g • a = a ∧ g • b = b})).Finite :=
    finite_orbitLimits_of_commute hΓ (hsub _) <| by
      rintro _ ⟨g, hg, rfl⟩ _ ⟨l, hl, rfl⟩
      exact (hT.commute hab g l hg.1 hg.2 hl.1 hl.2).map ρ
  refine ((countable_cuspFeet hΓ.finite_le c).union hE.countable).mono fun z hz => ?_
  refine or_iff_not_imp_left.2 fun hzc => mem_orbitLimits_of_crossing hΓ hc (hsub _) (hsub _) ?_ hzc
    hz.1 hz.2 ?_
  · rintro _ ⟨g, rfl⟩
    exact (hor (g • u)).imp (fun h => ⟨g, h, rfl⟩) fun h => ⟨g, h, rfl⟩
  rintro _ ⟨f, rfl⟩
  -- the edges of one path that are translates of the edge `a b`
  obtain ⟨q⟩ := hT.isTree.connected.preconnected u (f • u)
  let κ : T.Dart → G := fun d =>
    if he : ∃ t : G, t • d.fst = a ∧ t • d.snd = b then he.choose else 1
  refine ⟨ρ '' (κ '' {d | d ∈ q.darts}), ((List.finite_toSet _).image κ).image ρ, ?_⟩
  rintro _ ⟨g, hg, rfl⟩ ⟨g', hg', e⟩
  rw [← map_mul] at e
  rw [hρ e, Set.mem_ofPred_eq, mul_smul] at hg'
  obtain ⟨d, hd, h1, h2⟩ := exists_dart hT.isTree hT.adj_smul hab g q hg hg'
  have hex : ∃ t : G, t • d.fst = a ∧ t • d.snd = b := ⟨g, h1, h2⟩
  refine ⟨_, ⟨κ d, ⟨d, hd, rfl⟩, rfl⟩, g * (κ d)⁻¹, ?_, by rw [map_mul, map_inv]⟩
  simp only [κ, dif_pos hex]
  obtain ⟨h3, h4⟩ := hex.choose_spec
  exact ⟨by rw [mul_smul, inv_smul_eq_iff.2 h3.symm, h1],
    by rw [mul_smul, inv_smul_eq_iff.2 h4.symm, h2]⟩

/-- **Lattices are unsplit.** -/
theorem isUnsplit_of_lattice (hn : 2 ≤ n) (hρ : Injective ρ) (hΓ : IsTorsionFreeLattice ρ.range) :
    IsUnsplit G := fun V _ T hT => by
  obtain ⟨x, y, hxy⟩ := exists_squares_not_commute hn hρ hΓ
  obtain ⟨u⟩ := hT.isTree.connected.nonempty
  let p : HalfSpaceModel n := mk' 0 1 one_pos
  refine existsUnique_of_exists_of_unique ?_ fun v w hv hw => by_contra fun hvw =>
    hxy (commute_of_fix_two hT.isTree hT.adj_smul hT.commute hvw (hv _) (hw _) (hv _) (hw _))
  refine (exists_fixed_or_subgroup hT.isTree hT.adj_smul
    (fun a b => (sideLimits T ρ p u a b).Countable)
    (fun a b hab => countable_sideLimits_or hT hn hρ hΓ hab) (fun w a b ha hb h1 h2 => ?_)
    fun g a b _ h => ?_).resolve_right ?_
  · by_contra hab
    have h3 := h1.union h2
    rw [sideLimits_union_eq_univ (by omega) hΓ fun v => (mem_half_or hT.isTree v).imp_right
      fun h => half_subset hT.isTree ha.symm hb hab h] at h3
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    simpa using (h3.dense_compl ℝ).nonempty
  · refine (countable_orbitLimits_mul_left (ρ g) h).mono (orbitLimits_mono ?_)
    rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨ρ (g⁻¹ * γ), ⟨g⁻¹ * γ, ?_, rfl⟩, by simp⟩
    rw [Set.mem_ofPred_eq, mul_smul]
    simpa using smul_mem_half hT.adj_smul g⁻¹ hγ
  · -- a commutative subgroup with all commutators is trivial
    rintro ⟨K, hK, hKe⟩
    have hbot : K = ⊥ := eq_bot_of_lattice hn hρ hΓ K
      (fun k hk g => by simpa [mul_assoc] using K.mul_mem (hK g⁻¹ k⁻¹) hk)
      fun k hk l hl => by
        obtain ⟨a, b, hab, ⟨h1, h2⟩, h3, h4⟩ := hKe k hk l hl
        exact hT.commute hab k l h1 h2 h3 h4
    have h := (Subgroup.eq_bot_iff_forall K).1 hbot _ (hK (x * x)⁻¹ (y * y)⁻¹)
    rw [inv_inv, inv_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
    exact hxy h

end UniversalPairing
