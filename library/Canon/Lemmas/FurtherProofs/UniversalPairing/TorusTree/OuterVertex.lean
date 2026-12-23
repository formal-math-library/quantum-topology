/-
Isomorphisms of the groups of outer vertices that respect a matching of the edges.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.EdgeSeparation
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Kinds

/-!
# Matchings at outer vertices

If the groups of vertices with arcs between them are conjugate in the common completion of two
groups, and isomorphisms of these groups carry edges to edges, then conjugation gives isomorphisms
which respect the matching of the edges, and also the subgroups that are conjugate by the same
elements.

## Main results

* `UniversalPairing.IsVertexMatching.exists_respectsMatching_of_arcs`: the isomorphisms.
-/

open Function MulAction

namespace UniversalPairing

/-- The group of an edge, inside the group of its first end. -/
theorem IsTorusTree.nonempty_subgroupOf {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V}
    (hT : IsTorusTree X T) {v a : V} (ha : T.Adj v a) :
    Nonempty ((stabilizer X a).subgroupOf (stabilizer X v) ≃* Multiplicative (ℤ × ℤ)) := by
  obtain ⟨e⟩ := hT.edge ha
  exact ⟨(((stabilizer X a).subgroupOf (stabilizer X v)).equivMapOfInjective _
    Subtype.val_injective).trans ((MulEquiv.subgroupCongr
      ((Subgroup.subgroupOf_map_subtype _ _).trans (inf_comm _ _))).trans e)⟩

variable {X Y : Type} {V V' : Type*} [Group X] [Group Y] [MulAction X V] [MulAction Y V']
  {T : SimpleGraph V} {T' : SimpleGraph V'}

/-- **Vertices with arcs in the completion.**  Let elements `q k` of the completion carry subgroups
of `X` to subgroups of `Y`, let `q i` carry the group of the vertex `v i` onto that of `v' i`, and
let the elements of `X` that carry `v k` to `v i` correspond to elements of `Y` that carry `v' k` to
`v' i`.  Then the group of each vertex equivalent to `v i` has an isomorphism that respects the
matching of the edges, and also the subgroups up to conjugation. -/
theorem IsVertexMatching.exists_respectsMatching_of_arcs {j : Y →* permLimit X} {S : Set V}
    {S' : Set V'} {N : V → V' → permLimit X → Prop} (h : IsVertexMatching j T T' S S' N)
    (hadj : ∀ (x : X) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b))
    (hadj' : ∀ (y : Y) {a b : V'}, T'.Adj a b → T'.Adj (y • a) (y • b))
    (hex : ∀ d : V × V, T.Adj d.1 d.2 → ∃ d' p, MatchesDarts j T T' N d d' p)
    (hi : Injective (toPermLimit X)) (hj : Injective j) {ι : Type*} {L : ι → Type*}
    [∀ k, Group (L k)] {a : ∀ k, L k →* X} {b : ∀ k, L k →* Y} {q : ι → permLimit X}
    (hq : ∀ k c, j (b k c) = q k * toPermLimit X (a k c) * (q k)⁻¹) {v : ι → V} {v' : ι → V'}
    {i : ι} (hv : CarriesStabilizer (toPermLimit X) j (v i) (v' i) (q i))
    (hN : N (v i) (v' i) (q i))
    (harc : ∀ k (x : X), x • v k = v i →
      ∃ y : Y, y • v' k = v' i ∧ j y = q i * toPermLimit X x * (q k)⁻¹)
    {w : V} (hw : w ∈ S) {x₀ : X} (hx₀ : x₀ • v i = w)
    (hedge : ∀ (φ : stabilizer X w ≃* stabilizer Y (v' i)) (u : V), T.Adj w u →
      ∃ u', T'.Adj (v' i) u' ∧ ∀ x : stabilizer X w, (x : X) • u = u ↔ (φ x : Y) • u' = u') :
    ∃ φ : stabilizer X w ≃* stabilizer Y (v' i),
      RespectsMatching (toPermLimit X) j T (MatchesDarts j T T' N) φ ∧
      ∀ k (x : X), x • v k = w → ∃ y : Y, y • v' k = v' i ∧
        ∀ c (g : stabilizer X w), (g : X) = x * a k c * x⁻¹ → (φ g : Y) = y * b k c * y⁻¹ := by
  have hN' := h.smul x₀ 1 hN
  rw [hx₀, one_smul, map_one, one_mul] at hN'
  have hw' := (CarriesStabilizer.of_smul (toPermLimit X) x₀ (v i)).symm.trans hv
  rw [hx₀] at hw'
  obtain ⟨φ, hφ⟩ := hw'.exists_mulEquiv hi hj
  refine ⟨φ, h.respectsMatching_of_carries hadj hadj' hex hw hN' hφ (hedge φ), fun k x hx => ?_⟩
  obtain ⟨y, hyv, hy⟩ := harc k (x₀⁻¹ * x) (by rw [mul_smul, hx, ← hx₀, inv_smul_smul])
  refine ⟨y, hyv, fun c g hg => hj ?_⟩
  rw [hφ, hg]
  simp only [map_mul, map_inv, hy, hq]
  group

end UniversalPairing
