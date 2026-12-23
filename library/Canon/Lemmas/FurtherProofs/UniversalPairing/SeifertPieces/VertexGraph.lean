/-
Matched Seifert vertices as bordered Seifert groups with matched boundary tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.Isomorphisms
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.LargePrimes
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.Vertex

/-!
# Matched Seifert vertices and their levels

Two Seifert vertices that are matched in a common completion have the same closure there, up to
conjugation.  So the pairs of elements with the same images in the finite quotients make up two
bordered Seifert groups with matched boundary tori.

## Main definitions

* `UniversalPairing.partners`: the pairs of elements with the same image in a finite quotient.

## Main results

* `UniversalPairing.IsVertexMatching.exists_isHonestGraph`: the two groups.
* `UniversalPairing.IsVertexMatching.respectsMatching_of_respectsTori`: isomorphisms with the given
  values on the boundary tori respect the matching.
-/

open Function MulAction LowDimensionalTopology.SeifertBordered

namespace UniversalPairing

section Partners

variable {X : Type} {G H : Type*} [Group X] [Group G] [Group H]

/-- The pairs of elements of two groups over the completion that have the same image in the `k`-th
quotient. -/
def partners (i : G →* permLimit X) (j : H →* permLimit X) (k : ℕ) : Subgroup (G × H) :=
  (((permProj X k).comp i).comp (.fst G H)).eqLocus (((permProj X k).comp j).comp (.snd G H))

variable {i : G →* permLimit X} {j : H →* permLimit X}

theorem mem_partners {k : ℕ} {x : G} {y : H} :
    (x, y) ∈ partners i j k ↔ permProj X k (i x) = permProj X k (j y) :=
  Iff.rfl

/-- Groups with the same closure have partners. -/
theorem isLevelGraph_partners (hi : ∀ x, i x ∈ limitClosure j ⊤)
    (hj : ∀ y, j y ∈ limitClosure i ⊤) : IsLevelGraph (partners i j) where
  antitone := antitone_nat_of_succ_le fun k p hp => by
    rw [mem_partners] at hp ⊢
    rw [← permStep_permProj, hp, permStep_permProj]
  exists_right k x := by
    obtain ⟨y, -, hy⟩ := hi x k
    exact ⟨y, hy.symm⟩
  exists_left k y := by
    obtain ⟨x, -, hx⟩ := hj y k
    exact ⟨x, hx⟩

/-- Homomorphisms that are trivial on a normal subgroup of finite index are seen at some level. -/
theorem exists_forall_permProj {Y F : Type*} [Group Y] [Group F] {e : Y →* permLimit X}
    (he : IsCompletionMap e) {θ : H →* Y} {f : H →* F} {M : Subgroup Y} [M.Normal] [M.FiniteIndex]
    (hM : ∀ y, θ y ∈ M → f y = 1) : ∃ k, ∀ y, permProj X k (e (θ y)) = 1 → f y = 1 := by
  refine ⟨Nat.card (Y ⧸ M), fun y hy => hM y ?_⟩
  have h1 : θ y ∈ permKernel Y (Nat.card (Y ⧸ M)) := he.ker_eq _ ▸ hy
  have h2 := permKernel_le_ker le_rfl (QuotientGroup.mk' M) h1
  rwa [QuotientGroup.ker_mk'] at h2

end Partners

section Vertex

variable {X Y : Type} {V V' : Type*} [Group X] [Group Y] [MulAction X V] [MulAction Y V']
  {j : Y →* permLimit X} {T : SimpleGraph V} {T' : SimpleGraph V'} {S : Set V} {S' : Set V'}
  {N : V → V' → permLimit X → Prop} {ε ε' : Bool} {g g' r r' n n' : ℕ} {α : Fin r → ℕ}
  {α' : Fin r' → ℕ} {β : Fin r → ℤ} {β' : Fin r' → ℤ} {v : V} {v' : V'}

/-- The group of a vertex over the completion, in a chart. -/
def chartHom {P G : Type*} [Group P] [Group G] (i : X →* P) (e : stabilizer X v ≃* G) : G →* P :=
  i.comp ((stabilizer X v).subtype.comp e.symm.toMonoidHom)

/-- The elements of the boundary tori go to rotations of bounded order. -/
theorem IsSeifertChart.pow_eq_one {e : stabilizer X v ≃* BorderedGroup ε g n α β} {a : Fin n → V}
    (ha : IsSeifertChart T v e a) {m : ℕ} {f : BorderedGroup ε g n α β →* DihedralGroup m}
    (hf : IsOriented f) {b : V} (hb : T.Adj v b) {x : stabilizer X v} (hx : (x : X) • b = b) :
    f (e x) ^ m = 1 := by
  obtain ⟨l, k, rfl⟩ := ha.exists_smul_eq b hb
  obtain ⟨p, q, hpq⟩ := mem_peripheralSubgroup.1 ((ha.smul_eq_iff l (k⁻¹ * x * k)).1 (by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, hx, inv_smul_smul]))
  obtain ⟨t, ht⟩ := hf.exists_eq_r (y := e (k⁻¹ * x * k)) (by
    rw [← hpq, map_mul, map_zpow, map_zpow, sign_periph, sign_fibre, one_zpow, one_zpow, one_mul])
  have h1 : f (e (k⁻¹ * x * k)) ^ m = 1 := by
    rw [ht, DihedralGroup.r_pow, CharP.cast_eq_zero, mul_zero, DihedralGroup.one_def]
  have h2 : x = k * (k⁻¹ * x * k) * k⁻¹ := by group
  rw [h2, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, conj_pow, h1]
  group

/-- The partners in the groups of two vertices, which are given by charts, after conjugation by an
element of the completion. -/
abbrev vertexPartners {G G' : Type*} [Group G] [Group G'] (j : Y →* permLimit X)
    (e : stabilizer X v ≃* G) (e' : stabilizer Y v' ≃* G') (q : permLimit X) (k : ℕ) :
    Subgroup (G × G') :=
  partners ((MulAut.conj q).toMonoidHom.comp (chartHom (toPermLimit X) e)) (chartHom j e') k

section Partners

variable {G G' F : Type*} [Group G] [Group G'] [Group F] {e : stabilizer X v ≃* G}
  {e' : stabilizer Y v' ≃* G'} {p q : permLimit X}

/-- Homomorphisms that are trivial on a normal subgroup of finite index are seen. -/
theorem isSeen_vertexPartners (hj : IsCompletionMap j) {f : G' →* F} {M : Subgroup Y} [M.Normal]
    [M.FiniteIndex] (hM : ∀ y : stabilizer Y v', (y : Y) ∈ M → f (e' y) = 1) :
    IsSeen (vertexPartners j e e' q) f := by
  obtain ⟨k, hk⟩ := exists_forall_permProj hj
    (θ := (stabilizer Y v').subtype.comp e'.symm.toMonoidHom) (f := f) (M := M)
    fun y hy => by simpa using hM (e'.symm y) hy
  refine ⟨k, fun y hy => hk y ?_⟩
  rw [mem_partners, map_one, map_one] at hy
  exact hy.symm

/-- Elements that one matching element carries to each other have partners that are conjugate to
them by one element. -/
theorem IsVertexMatching.exists_partner (h : IsVertexMatching j T T' S S' N) (hv : v ∈ S)
    (hp : N v v' p) (hq : N v v' q) (k : ℕ) :
    ∃ y : G', ∀ x z, chartHom j e' z = p * chartHom (toPermLimit X) e x * p⁻¹ →
      (x, y * z * y⁻¹) ∈ vertexPartners j e e' q k := by
  obtain ⟨y, hy, h2⟩ := h.mem_right ((h.mem_iff hq).1 hv) hp hq k
  refine ⟨e' ⟨y, hy⟩, fun x z hz => ?_⟩
  have h3 : chartHom j e' (e' ⟨y, hy⟩) = j y := by
    change j (e'.symm (e' ⟨y, hy⟩)) = j y
    rw [e'.symm_apply_apply]
  have h4 : chartHom j e' (e' ⟨y, hy⟩ * z * (e' ⟨y, hy⟩)⁻¹) =
      j y * (p * chartHom (toPermLimit X) e x * p⁻¹) * (j y)⁻¹ := by
    rw [map_mul, map_mul, map_inv, h3, hz]
  rw [mem_partners, h4, map_mul, map_mul, map_inv, h2, ← map_inv, ← map_mul, ← map_mul]
  refine congrArg (permProj X k) ?_
  change q * _ * q⁻¹ = _
  group

end Partners

variable {e : stabilizer X v ≃* BorderedGroup ε g n α β}
  {e' : stabilizer Y v' ≃* BorderedGroup ε' g' n' α' β'} {a : Fin n → V} {a' : Fin n' → V'}
  {p : Fin n → permLimit X} {q : permLimit X} {σ : Fin n ≃ Fin n'}

/-- **Matched Seifert vertices are bordered Seifert groups with matched boundary tori.** -/
theorem IsVertexMatching.exists_isHonestGraph (h : IsVertexMatching j T T' S S' N)
    (hj : IsCompletionMap j) (hj' : Injective j) (hL' : IsLarge ε' g' n' α') (hv : v ∈ S)
    (hq : N v v' q) (ha : IsSeifertChart T v e a) (ha' : IsSeifertChart T' v' e' a')
    (hp : SeesLargePrimes X T v) (hp' : SeesLargePrimes Y T' v')
    (hσ : ∀ l, MatchesDarts j T T' N (v, a l) (v', a' (σ l)) (p l)) :
    ∃ (s u : Fin n → ℤˣ) (c : Fin n → ℤ), IsHonestGraph (vertexPartners j e e' q) σ u s c ∧
      ∀ l, chartHom j e' (fibre ^ (s l : ℤ)) = p l * chartHom (toPermLimit X) e fibre * (p l)⁻¹ ∧
        chartHom j e' (periph (σ l) ^ (u l : ℤ) * fibre ^ c l) =
          p l * chartHom (toPermLimit X) e (periph l) * (p l)⁻¹ := by
  choose s u c hs using fun l => h.exists_signs hj' hL' hv ha ha' (hσ l)
  have hv' := (h.mem_iff hq).1 hv
  refine ⟨s, u, c, { isLevelGraph_partners ?_ ?_ with exists_conj := ?_, exists_prime := ?_ }, hs⟩
  · intro x k
    have h1 := h.smul (e.symm x : X) 1 hq
    rw [(e.symm x).2, one_smul, map_one, one_mul] at h1
    obtain ⟨y, hy, h2⟩ := h.mem_right hv' h1 hq k
    refine ⟨e' ⟨y, hy⟩, trivial, ?_⟩
    change permProj X k (j (e'.symm (e' ⟨y, hy⟩))) =
      permProj X k (q * toPermLimit X (e.symm x) * q⁻¹)
    rw [e'.symm_apply_apply, h2]
    congr 1
    group
  · intro y k
    have h1 := h.smul 1 (e'.symm y : Y) hq
    rw [(e'.symm y).2, one_smul, map_one, inv_one, mul_one] at h1
    obtain ⟨x, hx, h2⟩ := h.mem_left hv h1 hq k
    refine ⟨e ⟨x, hx⟩, trivial, ?_⟩
    change permProj X k (q * toPermLimit X (e.symm (e ⟨x, hx⟩)) * q⁻¹) =
      permProj X k (j (e'.symm y))
    rw [e.symm_apply_apply, map_mul, map_mul, h2, ← map_mul, ← map_mul]
    congr 1
    group
  · intro k l
    obtain ⟨y, hy⟩ := h.exists_partner (e := e) (e' := e') hv (hσ l).2.2.1 hq k
    exact ⟨y, hy _ _ (hs l).1, hy _ _ (hs l).2⟩
  · intro M
    obtain ⟨m, hm⟩ := hp
    obtain ⟨m', hm'⟩ := hp'
    obtain ⟨N, hN, hN'⟩ := Nat.exists_infinite_primes (max M (max m m'))
    have : NeZero N := ⟨hN'.ne_zero⟩
    refine ⟨N, by omega, hN', fun f hf => ?_, fun f hf => ?_⟩
    · obtain ⟨K, hK, hK', h1⟩ := hm' N hN' (by omega) _ (f.comp e'.toMonoidHom)
        fun b hb y hy => ha'.pow_eq_one hf hb hy
      exact isSeen_vertexPartners hj h1
    · obtain ⟨K, hK, hK', h1⟩ := hm N hN' (by omega) _ (f.comp e.toMonoidHom)
        fun b hb y hy => ha.pow_eq_one hf hb hy
      obtain ⟨k, hk⟩ := exists_forall_permProj isCompletionMap_toPermLimit
        (θ := (stabilizer X v).subtype.comp e.symm.toMonoidHom) (f := f) (M := K)
        fun x hx => by simpa using h1 (e.symm x) hx
      refine ⟨k, fun x hx => hk x ?_⟩
      rw [mem_partners, map_one, map_one] at hx
      have h2 : permProj X k (q * toPermLimit X (e.symm x) * q⁻¹) = 1 := hx
      rwa [map_mul, map_mul, map_inv, conj_eq_one_iff] at h2

/-- **Isomorphisms with the given values on the boundary tori respect the matching.** -/
theorem IsVertexMatching.respectsMatching_of_respectsTori (h : IsVertexMatching j T T' S S' N)
    (hd : IsDartMatching (toPermLimit X) j T T' (MatchesDarts j T T' N))
    (hadj : ∀ (x : X) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b))
    (hadj' : ∀ (y : Y) {a b : V'}, T'.Adj a b → T'.Adj (y • a) (y • b)) (hj' : Injective j)
    (ha : IsSeifertChart T v e a)
    (hσ : ∀ l, MatchesDarts j T T' N (v, a l) (v', a' (σ l)) (p l)) {s u : Fin n → ℤˣ}
    {c : Fin n → ℤ}
    (hs : ∀ l, chartHom j e' (fibre ^ (s l : ℤ)) =
        p l * chartHom (toPermLimit X) e fibre * (p l)⁻¹ ∧
      chartHom j e' (periph (σ l) ^ (u l : ℤ) * fibre ^ c l) =
        p l * chartHom (toPermLimit X) e (periph l) * (p l)⁻¹)
    {φ : BorderedGroup ε g n α β ≃* BorderedGroup ε' g' n' α' β'} (hφ : RespectsTori φ σ u s c) :
    RespectsMatching (toPermLimit X) j T (MatchesDarts j T T' N) ((e.trans φ).trans e'.symm) := by
  refine hd.respectsMatching_of_tori hj' ha φ fun l => ?_
  obtain ⟨y, hy, hy'⟩ := hφ l
  have h1 := h.matchesDarts_smul hadj hadj' 1 (e'.symm y : Y) (hσ l)
  rw [map_one, inv_one, mul_one, one_smul, Prod.smul_mk, (e'.symm y).2] at h1
  have key : ∀ {x z w}, w = y * z * y⁻¹ →
      chartHom j e' z = p l * chartHom (toPermLimit X) e x * (p l)⁻¹ →
      chartHom j e' w = j (e'.symm y) * p l * chartHom (toPermLimit X) e x *
        (j (e'.symm y) * p l)⁻¹ := fun {x z w} hw hz => by
    have h2 : chartHom j e' y = j (e'.symm y) := rfl
    rw [hw, map_mul, map_mul, map_inv, hz, h2]
    group
  exact ⟨_, _, h1, key hy (hs l).1, key hy' (hs l).2⟩

end Vertex

end UniversalPairing
