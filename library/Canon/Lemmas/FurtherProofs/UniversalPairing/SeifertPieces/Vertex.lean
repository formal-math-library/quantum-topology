/-
The tori of matched Seifert vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.TorusBasis
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Translations
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Kinds
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.KleinVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Matching

/-!
# Matched Seifert vertices

Let the trees of tori of two groups have a matching of their vertices in a common completion, as in
`UniversalPairing.IsVertexMatching`, and let two Seifert vertices be matched.  Then their boundary
tori correspond.  On each torus the matching takes the fibre to the fibre and the boundary circle to
the boundary circle, up to signs and a power of the fibre.  An isomorphism of the groups of the
vertices which induces these maps on all tori, up to conjugation, respects the matching.

## Main definitions

* `UniversalPairing.IsSeifertChart`: the group of a vertex as a bordered Seifert group.

## Main results

* `UniversalPairing.IsVertexMatching.exists_equiv_tori`: the tori correspond.
* `UniversalPairing.IsVertexMatching.exists_signs`: the maps on the tori.
* `UniversalPairing.IsDartMatching.respectsMatching_of_tori`: the isomorphisms.
-/

open Function MulAction LowDimensionalTopology.SeifertBordered

namespace UniversalPairing

/-- An element of the closure of a subgroup that keeps an element up to its inverse does so too. -/
theorem conj_eq_or_of_mem_limitClosure {X : Type} {Z : Type*} [Group X] [Group Z]
    {e : Z →* permLimit X} {K : Subgroup Z} {p t : permLimit X} (hp : p ∈ limitClosure e K)
    (ht : ∀ z ∈ K, e z * t * (e z)⁻¹ = t ∨ e z * t * (e z)⁻¹ = t⁻¹) :
    p * t * p⁻¹ = t ∨ p * t * p⁻¹ = t⁻¹ := by
  by_contra! h
  obtain ⟨k, hk⟩ := exists_forall_permProj_ne_one (mul_inv_eq_one.not.2 h.1)
  obtain ⟨l, hl⟩ := exists_forall_permProj_ne_one (mul_inv_eq_one.not.2 h.2)
  obtain ⟨z, hz, hzp⟩ := hp (max k l)
  have h1 : permProj X (max k l) (e z * t * (e z)⁻¹) = permProj X (max k l) (p * t * p⁻¹) := by
    simp only [map_mul, map_inv, hzp]
  rcases ht z hz with h2 | h2
  · exact hk _ (le_max_left _ _) (by rw [map_mul, ← h1, h2, ← map_mul, mul_inv_cancel, map_one])
  · exact hl _ (le_max_right _ _) (by rw [map_mul, ← h1, h2, ← map_mul, mul_inv_cancel, map_one])

section Chart

variable {X V : Type*} [Group X] [MulAction X V] {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ}
  {β : Fin r → ℤ}

/-- The group of the vertex `v` is a bordered Seifert group, and its boundary tori are the edges
from `v` to the vertices `a l`, one for each orbit. -/
structure IsSeifertChart (T : SimpleGraph V) (v : V)
    (e : stabilizer X v ≃* BorderedGroup ε g n α β) (a : Fin n → V) : Prop where
  adj l : T.Adj v (a l)
  smul_eq_iff l (k : stabilizer X v) : (k : X) • a l = a l ↔ e k ∈ peripheralSubgroup l
  eq_of_smul_eq l m (k : stabilizer X v) : (k : X) • a l = a m → l = m
  exists_smul_eq w : T.Adj v w → ∃ l, ∃ k : stabilizer X v, (k : X) • a l = w

/-- The charts of a Seifert vertex. -/
theorem IsSeifertVertex.exists_chart {T : SimpleGraph V} {v : V} {t : X}
    (h : IsSeifertVertex T v t) :
    ∃ (ε : Bool) (g r n : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ)
      (e : stabilizer X v ≃* BorderedGroup ε g n α β) (a : Fin n → V),
      IsLarge ε g n α ∧ (∀ i, IsCoprime (α i : ℤ) (β i)) ∧ (e.symm fibre : X) = t ∧
        IsSeifertChart T v e a := by
  obtain ⟨ε, g, r, n, α, β, e, a, hL, hco, ht, h1, h2, h3, h4⟩ := h
  exact ⟨ε, g, r, n, α, β, e, a, hL, hco, ht, h1, h2, h3, h4⟩

end Chart

section Tori

variable {X Y : Type} {V V' : Type*} [Group X] [Group Y] [MulAction X V] [MulAction Y V']
  {j : Y →* permLimit X} {T : SimpleGraph V} {T' : SimpleGraph V'} {S : Set V} {S' : Set V'}
  {N : V → V' → permLimit X → Prop} {ε ε' : Bool} {g g' r r' n n' : ℕ} {α : Fin r → ℕ}
  {α' : Fin r' → ℕ} {β : Fin r → ℤ} {β' : Fin r' → ℤ} {v : V} {v' : V'}
  {e : stabilizer X v ≃* BorderedGroup ε g n α β}
  {e' : stabilizer Y v' ≃* BorderedGroup ε' g' n' α' β'} {a : Fin n → V} {a' : Fin n' → V'}
  {p q : permLimit X}

section Equiv

variable (h : IsVertexMatching j T T' S S' N)
  (hadj : ∀ (x : X) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b))
  (hadj' : ∀ (y : Y) {a b : V'}, T'.Adj a b → T'.Adj (y • a) (y • b))
include h hadj hadj'

/-- **The boundary tori of matched Seifert vertices correspond.** -/
theorem IsVertexMatching.exists_equiv_tori
    (hex : ∀ d : V × V, T.Adj d.1 d.2 → ∃ d' p, MatchesDarts j T T' N d d' p)
    (hex' : ∀ d' : V' × V', T'.Adj d'.1 d'.2 → ∃ d p, MatchesDarts j T T' N d d' p)
    (hv : v ∈ S) (hq : N v v' q) (ha : IsSeifertChart T v e a) (ha' : IsSeifertChart T' v' e' a') :
    ∃ (σ : Fin n ≃ Fin n') (p : Fin n → permLimit X),
      ∀ l, MatchesDarts j T T' N (v, a l) (v', a' (σ l)) (p l) := by
  have hright : ∀ l, ∃ m p, MatchesDarts j T T' N (v, a l) (v', a' m) p := fun l => by
    obtain ⟨⟨w, b⟩, p, hp⟩ := hex (v, a l) (ha.adj l)
    obtain ⟨y, rfl⟩ := h.orbit_right hv hq hp.2.2.1
    have h1 := h.matchesDarts_smul hadj hadj' 1 y⁻¹ hp
    rw [one_smul, Prod.smul_mk, inv_smul_smul] at h1
    obtain ⟨m, k, hk⟩ := ha'.exists_smul_eq (y⁻¹ • b) h1.2.1
    have h2 := h.matchesDarts_smul hadj hadj' 1 (k : Y)⁻¹ h1
    rw [one_smul, Prod.smul_mk, ← hk, inv_smul_smul, inv_smul_eq_iff.2 k.2.symm] at h2
    exact ⟨m, _, h2⟩
  have hleft : ∀ m, ∃ l p, MatchesDarts j T T' N (v, a l) (v', a' m) p := fun m => by
    obtain ⟨⟨w, b⟩, p, hp⟩ := hex' (v', a' m) (ha'.adj m)
    obtain ⟨x, rfl⟩ := h.orbit_left ((h.mem_iff hq).1 hv) hq hp.2.2.1
    have h1 := h.matchesDarts_smul hadj hadj' x⁻¹ 1 hp
    rw [one_smul, Prod.smul_mk, inv_smul_smul] at h1
    obtain ⟨l, k, hk⟩ := ha.exists_smul_eq (x⁻¹ • b) h1.1
    have h2 := h.matchesDarts_smul hadj hadj' (k : X)⁻¹ 1 h1
    rw [one_smul, Prod.smul_mk, ← hk, inv_smul_smul, inv_smul_eq_iff.2 k.2.symm] at h2
    exact ⟨l, _, h2⟩
  choose σ p hp using hright
  refine ⟨.ofBijective σ ⟨fun l m hlm => ?_, fun m => ?_⟩, p, hp⟩
  · obtain ⟨x, hx, -⟩ := h.exists_smul_eq hadj hadj' (hp l) (hlm ▸ hp m)
    exact ha.eq_of_smul_eq l m ⟨x, congrArg Prod.fst hx⟩ (congrArg Prod.snd hx)
  · obtain ⟨l, p', hl⟩ := hleft m
    obtain ⟨y, hy, -⟩ := h.exists_smul_eq_right hadj hadj' (hp l) hl
    exact ⟨l, ha'.eq_of_smul_eq _ _ ⟨y, congrArg Prod.fst hy⟩ (congrArg Prod.snd hy)⟩

end Equiv

/-- **The maps on the boundary tori.**  The matching element takes the fibre to the fibre, up to its
sign, and the boundary circle to the boundary circle, up to its sign and a power of the fibre. -/
theorem IsVertexMatching.exists_signs (h : IsVertexMatching j T T' S S' N) (hj : Injective j)
    (hL' : IsLarge ε' g' n' α') (hv : v ∈ S) (ha : IsSeifertChart T v e a)
    (ha' : IsSeifertChart T' v' e' a') {l : Fin n} {m : Fin n'}
    (hp : MatchesDarts j T T' N (v, a l) (v', a' m) p) :
    ∃ (s u : ℤˣ) (c : ℤ),
      j (e'.symm (fibre ^ (s : ℤ))) = p * toPermLimit X (e.symm fibre) * p⁻¹ ∧
      j (e'.symm (periph m ^ (u : ℤ) * fibre ^ c)) =
        p * toPermLimit X (e.symm (periph l)) * p⁻¹ := by
  obtain ⟨-, -, hN, -, hc⟩ := hp
  -- the map from torus to torus
  have hright : ∀ x ∈ peripheralSubgroup l, ∃ y ∈ peripheralSubgroup m,
      j (e'.symm y) = p * toPermLimit X (e.symm x) * p⁻¹ := fun x hx => by
    obtain ⟨y, hy, h1⟩ := hc.exists_right (x := (e.symm x : X)) (Prod.ext (e.symm x).2
      ((ha.smul_eq_iff l (e.symm x)).2 (by rwa [e.apply_symm_apply])))
    refine ⟨e' ⟨y, congrArg Prod.fst hy⟩, (ha'.smul_eq_iff m _).1 (congrArg Prod.snd hy), ?_⟩
    rw [e'.symm_apply_apply, ← h1]
  have hleft : ∀ y ∈ peripheralSubgroup m, ∃ x ∈ peripheralSubgroup l,
      j (e'.symm y) = p * toPermLimit X (e.symm x) * p⁻¹ := fun y hy => by
    obtain ⟨x, hx, h1⟩ := hc.exists_left (y := (e'.symm y : Y)) (Prod.ext (e'.symm y).2
      ((ha'.smul_eq_iff m (e'.symm y)).2 (by rwa [e'.apply_symm_apply])))
    refine ⟨e ⟨x, congrArg Prod.fst hx⟩, (ha.smul_eq_iff l _).1 (congrArg Prod.snd hx), ?_⟩
    rw [e.symm_apply_apply, ← h1]
  have hinj : Injective fun y => j (e'.symm y : Y) :=
    hj.comp (Subtype.val_injective.comp e'.symm.injective)
  obtain ⟨t, ht, htp⟩ := hright fibre (Subgroup.subset_closure (Or.inr rfl))
  obtain ⟨c, hc', hcp⟩ := hright (periph l) (Subgroup.subset_closure (Or.inl rfl))
  -- the images of the fibre and of the circle generate the torus
  have hgen : Subgroup.closure {t, c} =
      (peripheralSubgroup m).map (MulAut.conj (1 : BorderedGroup ε' g' n' α' β')).toMonoidHom := by
    rw [map_one]
    refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
    · rintro _ (rfl | rfl)
      exacts [⟨_, ht, rfl⟩, ⟨_, hc', rfl⟩]
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxy⟩ := hleft y hy
      obtain ⟨k, k', rfl⟩ := mem_peripheralSubgroup.1 hx
      have h1 : c ^ k * t ^ k' = y := hinj (by
        simp only [map_mul, map_zpow, Subgroup.coe_mul, SubgroupClass.coe_zpow, hcp, htp, hxy]
        rw [conj_zpow, conj_zpow, conj_mul])
      have htm : t ∈ Subgroup.closure {t, c} := Subgroup.subset_closure (.inl rfl)
      have hcm : c ∈ Subgroup.closure {t, c} := Subgroup.subset_closure (.inr rfl)
      exact h1 ▸ mul_mem (zpow_mem hcm k) (zpow_mem htm k')
  -- the image of the fibre generates a normal subgroup
  have hnorm : ∀ z, z * t * z⁻¹ = t ∨ z * t * z⁻¹ = t⁻¹ := fun z => by
    have h1 := h.smul 1 (e'.symm z : Y) hN
    rw [one_smul, (e'.symm z).2, map_one, inv_one, mul_one] at h1
    have key : j (e'.symm (z * t * z⁻¹)) = p * (p⁻¹ * (j (e'.symm z) * p) *
        toPermLimit X (e.symm fibre) * (p⁻¹ * (j (e'.symm z) * p))⁻¹) * p⁻¹ := by
      simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, htp]
      group
    refine (conj_eq_or_of_mem_limitClosure (t := toPermLimit X (e.symm fibre)) (h.mem_left hv h1 hN)
      fun x hx => ?_).imp (fun h2 => hinj ?_) fun h2 => hinj ?_
    · have h2 := congrArg (fun y => toPermLimit X (e.symm y)) (conj_fibre_bordered (e ⟨x, hx⟩))
      simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, e.symm_apply_apply] at h2
      rw [h2]
      rcases Int.units_eq_one_or (sign (e ⟨x, hx⟩)) with h3 | h3 <;> simp [h3]
    · exact key.trans (by rw [h2]; exact htp.symm)
    · refine key.trans ?_
      rw [h2]
      simp only [map_inv, Subgroup.coe_inv, htp]
      group
  obtain ⟨k, k', rfl⟩ := mem_peripheralSubgroup.1 ht
  obtain rfl : k = 0 := hL'.exponent_eq_zero (y := 1) (p := k) (q := k') rfl ⟨by
    rintro _ ⟨i, rfl⟩ z
    rw [one_mul, inv_one, mul_one]
    change z * (periph m ^ k * fibre ^ k') ^ i * z⁻¹ ∈ _
    rw [← conj_zpow]
    refine Subgroup.zpow_mem _ ?_ i
    rcases hnorm z with h1 | h1 <;> rw [h1]
    exacts [Subgroup.mem_zpowers _, inv_mem (Subgroup.mem_zpowers _)]⟩
  obtain ⟨h1, u, d, h2⟩ := exists_periph_of_closure_eq (fun u v huv => periph_fibre_zpow_eq_one
    (fun i => (zero_lt_two.trans_le (hL'.two_le i)).ne') (.inr hL') huv) hgen one_ne_zero (m := k')
      (by group)
  rw [one_mul, inv_one, mul_one] at h2
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ, periph m ^ (0 : ℤ) * fibre ^ k' = fibre ^ (s : ℤ) := by
    rcases h1 with h1 | h1
    exacts [⟨1, by simpa using h1⟩, ⟨-1, by simpa using h1⟩]
  exact ⟨s, u, d, hs ▸ htp, h2 ▸ hcp⟩

/-- **Isomorphisms that induce the maps on the boundary tori respect the matching.** -/
theorem IsDartMatching.respectsMatching_of_tori
    (h : IsDartMatching (toPermLimit X) j T T' (MatchesDarts j T T' N)) (hj : Injective j)
    (ha : IsSeifertChart T v e a) (φ : BorderedGroup ε g n α β ≃* BorderedGroup ε' g' n' α' β')
    (hφ : ∀ l, ∃ b p, MatchesDarts j T T' N (v, a l) (v', b) p ∧
      j (e'.symm (φ fibre)) = p * toPermLimit X (e.symm fibre) * p⁻¹ ∧
      j (e'.symm (φ (periph l))) = p * toPermLimit X (e.symm (periph l)) * p⁻¹) :
    RespectsMatching (toPermLimit X) j T (MatchesDarts j T T' N) ((e.trans φ).trans e'.symm) := by
  refine h.respectsMatching_of_orbits _ fun c hc => ?_
  obtain ⟨l, k, hk⟩ := ha.exists_smul_eq c hc
  obtain ⟨b, p, hp, hf, ht⟩ := hφ l
  have hconj : ∀ x : stabilizer X v, (x : X) • a l = a l →
      j (e'.symm (φ (e x))) = p * toPermLimit X x * p⁻¹ := fun x hx => by
    obtain ⟨q, q', hq⟩ := mem_peripheralSubgroup.1 ((ha.smul_eq_iff l x).1 hx)
    have h1 : x = e.symm (periph l) ^ q * e.symm fibre ^ q' := e.injective (by simp [hq])
    rw [← hq, h1]
    simp only [map_mul, map_zpow, Subgroup.coe_mul, SubgroupClass.coe_zpow, hf, ht]
    rw [conj_zpow, conj_zpow, conj_mul]
  refine ⟨k, a l, hk, b, p, hp, fun x => ⟨⟨fun hx => ?_, fun hx => ?_⟩, hconj x⟩⟩
  · obtain ⟨y, hy, h1⟩ := hp.2.2.2.2.exists_right (x := x) (Prod.ext x.2 hx)
    rw [← hconj x hx] at h1
    exact hj h1 ▸ congrArg Prod.snd hy
  · obtain ⟨z, hz, h1⟩ := hp.2.2.2.2.exists_left (y := e'.symm (φ (e x)))
      (Prod.ext (e'.symm (φ (e x))).2 hx)
    have h2 := hconj ⟨z, congrArg Prod.fst hz⟩ (congrArg Prod.snd hz)
    have h3 := e.injective (φ.injective (e'.symm.injective (Subtype.ext (hj (h1.trans h2.symm)))))
    rw [h3]
    exact congrArg Prod.snd hz

end Tori

end UniversalPairing
