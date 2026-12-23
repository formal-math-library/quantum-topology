/-
Isomorphisms of matched Seifert vertices with a visible torus.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.Roots
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.VertexGraph

/-!
# Matched Seifert vertices with a visible torus

Let two Seifert vertices be matched in a common completion, let their exceptional fibres correspond,
and let one boundary torus be visible: the homomorphisms to dihedral groups that are trivial on the
fibre and on all other tori are trivial on a subgroup of finite index of the whole group.  Then the
groups of the two vertices have an isomorphism that respects the matching.

## Main definitions

* `UniversalPairing.SeesTorus`: vertices with a visible torus.

## Main results

* `UniversalPairing.IsVertexMatching.exists_respectsMatching_of_seesTorus`
-/

open Function MulAction LowDimensionalTopology.SeifertBordered

namespace UniversalPairing

/-- The edge from `v` to `b` is visible: the homomorphisms from the group of `v` to dihedral groups
that are trivial on the fibre `t` and on the groups of all edges at `v` outside the orbit of this
edge are trivial on a normal subgroup of finite index of `G`. -/
def SeesTorus (G : Type*) {α : Type*} [Group G] [MulAction G α] (T : SimpleGraph α) (v b : α)
    (t : G) : Prop :=
  ∀ m ≠ 0, ∀ f : stabilizer G v →* DihedralGroup m, (∀ x : stabilizer G v, (x : G) = t → f x = 1) →
    (∀ c, T.Adj v c → (∀ x : stabilizer G v, (x : G) • b ≠ c) →
      ∀ x : stabilizer G v, (x : G) • c = c → f x = 1) →
    ∃ M : Subgroup G, M.Normal ∧ M.FiniteIndex ∧ ∀ x : stabilizer G v, (x : G) ∈ M → f x = 1

variable {X Y : Type} {V V' : Type*} [Group X] [Group Y] [MulAction X V] [MulAction Y V']
  {j : Y →* permLimit X} {T : SimpleGraph V} {T' : SimpleGraph V'} {S : Set V} {S' : Set V'}
  {N : V → V' → permLimit X → Prop} {ε ε' : Bool} {g g' r r' n n' : ℕ} {α : Fin r → ℕ}
  {α' : Fin r' → ℕ} {β : Fin r → ℤ} {β' : Fin r' → ℤ} {v : V} {v' : V'} {a : Fin n → V}
  {a' : Fin n' → V'} {q : permLimit X}

variable (h : IsVertexMatching j T T' S S' N)
  (hd : IsDartMatching (toPermLimit X) j T T' (MatchesDarts j T T' N))
  (hadj : ∀ (x : X) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b))
  (hadj' : ∀ (y : Y) {a b : V'}, T'.Adj a b → T'.Adj (y • a) (y • b))
include h hd hadj hadj'

/-- **Matched Seifert vertices with a visible torus** whose exceptional fibres correspond: the
groups have an isomorphism that respects the matching. -/
theorem IsVertexMatching.exists_respectsMatching_of_seesTorus (hj : IsCompletionMap j)
    (hj' : Injective j)
    (hex : ∀ d : V × V, T.Adj d.1 d.2 → ∃ d' p, MatchesDarts j T T' N d d' p)
    (hex' : ∀ d' : V' × V', T'.Adj d'.1 d'.2 → ∃ d p, MatchesDarts j T T' N d d' p)
    {e : stabilizer X v ≃* BorderedGroup ε g n α β}
    {e' : stabilizer Y v' ≃* BorderedGroup ε' g' n' α' β'} (hL : IsLarge ε g n α)
    (hL' : IsLarge ε' g' n' α') (hco' : ∀ i, IsCoprime (α' i : ℤ) (β' i)) (hv : v ∈ S)
    (hq : N v v' q) (ha : IsSeifertChart T v e a) (ha' : IsSeifertChart T' v' e' a')
    (hp : SeesLargePrimes X T v) (hp' : SeesLargePrimes Y T' v')
    {x : Fin r → BorderedGroup ε g n α β} {x' : Fin r' → BorderedGroup ε' g' n' α' β'}
    (hx : ∀ i, IsConeRoot i (x i))
    (hx' : ∀ i, IsConeRoot i (x' i)) {τ : Fin r ≃ Fin r'} (hτ : ∀ i, α' (τ i) = α i)
    {s₁ : Fin r → ℤˣ}
    (hs₁ : ∀ k i, ∃ y, (x i, y * x' (τ i) ^ (s₁ i : ℤ) * y⁻¹) ∈ vertexPartners j e e' q k) {b : V'}
    (hb : T'.Adj v' b) (hvis : SeesTorus Y T' v' b (e'.symm fibre : Y)) :
    ∃ φ : stabilizer X v ≃* stabilizer Y v',
      RespectsMatching (toPermLimit X) j T (MatchesDarts j T T' N) φ := by
  obtain ⟨σ, p, hσ⟩ := h.exists_equiv_tori hadj hadj' hex hex' hv hq ha ha'
  obtain ⟨s, u, c, hR, hs⟩ := h.exists_isHonestGraph hj hj' hL' hv hq ha ha' hp hp' hσ
  -- the visible torus
  obtain ⟨l, z, hz⟩ := ha'.exists_smul_eq b hb
  obtain ⟨φ, hφ⟩ := hR.exists_respectsTori_of_isSeen hL.crosscap hL'.crosscap
    (fun i => (zero_lt_two.trans_le (hL'.two_le i)).ne') hco' hτ (fun i => (hx i).pow_eq)
    (fun i => (hx i).zpow_eq) (fun i => (hx' i).pow_eq) (fun i => (hx' i).zpow_eq) hs₁
    (σ.symm l) fun m hm f hf hfl => by
    rw [σ.apply_symm_apply] at hfl
    obtain ⟨K, hK, hK', h2⟩ := hvis m hm (f.comp e'.toMonoidHom) (fun y hy => by
      rw [Subtype.ext hy]
      simpa using hf) fun c hc hbc y hy => by
        obtain ⟨l', k, rfl⟩ := ha'.exists_smul_eq c hc
        have hl : l' ≠ l := fun hl => hbc (k * z⁻¹) (by
          rw [← hz, hl, Subgroup.coe_mul, mul_smul, Subgroup.coe_inv, inv_smul_smul])
        obtain ⟨i, i', hi⟩ := mem_peripheralSubgroup.1 ((ha'.smul_eq_iff l' (k⁻¹ * y * k)).1 (by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]
          rw [hy, inv_smul_smul]))
        have h3 : f (e' (k⁻¹ * y * k)) = 1 := by
          rw [← hi, map_mul, map_zpow, map_zpow, hfl l' hl, hf, one_zpow, one_zpow, one_mul]
        rw [show y = k * (k⁻¹ * y * k) * k⁻¹ by group, map_mul, map_mul, map_inv]
        change f (e' k) * f (e' (k⁻¹ * y * k)) * (f (e' k))⁻¹ = 1
        rw [h3, mul_one, mul_inv_cancel]
    exact isSeen_vertexPartners hj h2
  exact ⟨_, h.respectsMatching_of_respectsTori hd hadj hadj' hj' ha hσ hs hφ⟩

end UniversalPairing
