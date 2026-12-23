/-
Isomorphisms of the groups of Klein vertices that respect a matching of the edges.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Kinds
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.KleinVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Matching

/-!
# Matchings at Klein vertices

A Klein vertex has two edges, and its group exchanges them.  Let an element of the common
completion match an edge at a Klein vertex with one at a Klein vertex of the other tree.  If it also
matches the other two neighbours of these vertices, or carries the group of the one vertex into the
closure of that of the other, then the groups of the vertices have an isomorphism that respects the
matching.

## Main results

* `UniversalPairing.mem_limitClosure_or`: the closure of a group that is covered by two cosets.
* `UniversalPairing.IsVertexMatching.exists_respectsMatching_of_klein`: the isomorphism.
-/

open Function MulAction

namespace UniversalPairing

variable {X Y : Type} {V V' : Type*} [Group X] [Group Y] [MulAction X V] [MulAction Y V']

/-- The closure of a subgroup that is covered by two cosets of another one. -/
theorem mem_limitClosure_or {Z : Type*} [Group Z] {e : Z →* permLimit X} {K L : Subgroup Z} {k : Z}
    (hK : ∀ z ∈ K, z ∈ L ∨ k⁻¹ * z ∈ L) {p : permLimit X} (hp : p ∈ limitClosure e K) :
    p ∈ limitClosure e L ∨ (e k)⁻¹ * p ∈ limitClosure e L := by
  by_contra! h
  obtain ⟨⟨m, hm⟩, n, hn⟩ := And.intro (not_forall.1 h.1) (not_forall.1 h.2)
  obtain ⟨z, hz, hzp⟩ := hp (max m n)
  have hle : ∀ l ≤ max m n, permProj X l (e z) = permProj X l p := fun l hl => by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul] at hzp ⊢
    exact ker_permProj_antitone hl hzp
  rcases hK z hz with hz | hz
  · exact hm ⟨z, hz, hle m (le_max_left m n)⟩
  · exact hn ⟨_, hz, by simp only [map_mul, map_inv, hle n (le_max_right m n)]⟩

/-- Every neighbour of a Klein vertex may be taken for the one in the definition. -/
theorem IsKleinVertex.exists_exchange {T : SimpleGraph V} {v b : V} (h : IsKleinVertex X T v)
    (hadj : ∀ (x : X) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b)) (hb : T.Adj v b) :
    ∃ k : X, k • v = v ∧ k • b ≠ b ∧ (∀ c, T.Adj v c → c = b ∨ c = k • b) ∧
      ∃ x : X, x • v = v ∧ x • b = b ∧ x * k ≠ k * x := by
  obtain ⟨k, c, hk, hc, hkc, hall, x, hxv, hxc, hxk⟩ := h
  rcases hall b hb with rfl | rfl
  · exact ⟨k, hk, hkc, hall, x, hxv, hxc, hxk⟩
  have h2 : k • k • c = c := by
    rcases hall (k • k • c) (by simpa only [hk] using hadj k hb) with h | h
    · exact h
    · exact absurd (smul_left_cancel k h) hkc
  refine ⟨k, hk, fun h => hkc (smul_left_cancel k h), fun d hd => ?_, x, hxv, ?_, hxk⟩
  · rw [h2]
    exact (hall d hd).symm
  · rcases hall (x • k • c) (by simpa only [hxv] using hadj x hb) with h | h
    · exact absurd (smul_left_cancel x (h.trans hxc.symm)) hkc
    · exact h

section Exchange

variable {a b : V} {k : X} (hk : k • a = a) (hkb : k • b ≠ b)
  (hab : ∀ x : X, x • a = a → x • b = b ∨ x • b = k • b)
include hk hkb hab

/-- An element that exchanges the two edges at a vertex keeps their group. -/
theorem carriesStabilizer_exchange {P : Type*} [Group P] (i : X →* P) :
    CarriesStabilizer i i (a, b) (a, b) (i k) := by
  have hkk : k • k • b = b := by
    rw [smul_smul]
    refine (hab (k * k) (by rw [mul_smul, hk, hk])).resolve_right fun h => hkb ?_
    rw [mul_smul] at h
    exact smul_left_cancel k h
  have hfix : ∀ x : X, x • (a, b) = (a, b) → x • k • b = k • b := fun x hx => by
    have hxa : x • a = a := congrArg Prod.fst hx
    have hxb : x • b = b := congrArg Prod.snd hx
    rw [smul_smul]
    refine (hab (x * k) (by rw [mul_smul, hk, hxa])).resolve_left fun h => hkb ?_
    rw [mul_smul] at h
    exact smul_left_cancel x (h.trans hxb.symm)
  refine ⟨fun {x} hx => ⟨k * x * k⁻¹, Prod.ext ?_ ?_, by simp⟩,
    fun {x} hx => ⟨k⁻¹ * x * k, Prod.ext ?_ ?_, by simp [mul_assoc]⟩⟩
  · show (k * x * k⁻¹) • a = a
    rw [mul_smul, mul_smul, inv_smul_eq_iff.2 hk.symm, show x • a = a from congrArg Prod.fst hx, hk]
  · show (k * x * k⁻¹) • b = b
    rw [mul_smul, mul_smul, inv_smul_eq_iff.2 hkk.symm, hfix x hx, hkk]
  · show (k⁻¹ * x * k) • a = a
    rw [mul_smul, mul_smul, hk, show x • a = a from congrArg Prod.fst hx,
      inv_smul_eq_iff.2 hk.symm]
  · show (k⁻¹ * x * k) • b = b
    rw [mul_smul, mul_smul, hfix x hx, inv_smul_smul]

end Exchange

/-- **Matchings at Klein vertices.**  The element `p` matches an edge at the vertex `a` with one at
the vertex `a'`.  It also matches the other neighbours, or it carries the exchange of the edges at
`a` into the closure of the group of `a'`.  Then the groups of `a` and `a'` have an isomorphism that
respects the matching. -/
theorem IsVertexMatching.exists_respectsMatching_of_klein {j : Y →* permLimit X}
    {T : SimpleGraph V} {T' : SimpleGraph V'} {S : Set V} {S' : Set V'}
    {N : V → V' → permLimit X → Prop} (h : IsVertexMatching j T T' S S' N)
    (hD : IsDartMatching (toPermLimit X) j T T' (MatchesDarts j T T' N))
    (hi : Injective (toPermLimit X)) (hj : Injective j) (hT : IsTorusTree X T)
    (hT' : IsTorusTree Y T') {a b : V} {a' b' : V'} {p : permLimit X}
    (hp : MatchesDarts j T T' N (a, b) (a', b') p) {k : X} {k' : Y} (hk : k • a = a)
    (hkb : k • b ≠ b) (hall : ∀ c, T.Adj a c → c = b ∨ c = k • b)
    (hne : ∃ x : X, x • a = a ∧ x • b = b ∧ x * k ≠ k * x) (hk' : k' • a' = a')
    (hkb' : k' • b' ≠ b') (hall' : ∀ c, T'.Adj a' c → c = b' ∨ c = k' • b')
    (hfar : b ∈ S ∧ N (k • b) (k' • b') p ∨
      p * toPermLimit X k * p⁻¹ ∈ limitClosure j (stabilizer Y a')) :
    ∃ φ : stabilizer X a ≃* stabilizer Y a',
      RespectsMatching (toPermLimit X) j T (MatchesDarts j T T' N) φ := by
  have hab : ∀ x : X, x • a = a → x • b = b ∨ x • b = k • b := fun x hx =>
    hall _ (by simpa only [hx] using hT.smul_adj x hp.1)
  have hab' : ∀ y : Y, y • a' = a' → y • b' = b' ∨ y • b' = k' • b' := fun y hy =>
    hall' _ (by simpa only [hy] using hT'.smul_adj y hp.2.1)
  have hpc : CarriesStabilizer (toPermLimit X) j (a, b) (a', b') p := hp.2.2.2.2
  have hcomm : ∀ y y' : Y, y • (a', b') = (a', b') → y' • (a', b') = (a', b') → Commute y y' :=
    fun y y' hy hy' => by
      obtain ⟨e⟩ := hT'.edge hp.2.1
      exact congrArg Subtype.val (e.injective (show
        e (⟨y, congrArg Prod.fst hy, congrArg Prod.snd hy⟩ *
          ⟨y', congrArg Prod.fst hy', congrArg Prod.snd hy'⟩) =
        e (⟨y', congrArg Prod.fst hy', congrArg Prod.snd hy'⟩ *
          ⟨y, congrArg Prod.fst hy, congrArg Prod.snd hy⟩) by rw [map_mul, map_mul, mul_comm]))
  -- the exchanges correspond up to an element that commutes with the group of the edge
  have hs : ∀ y : Y, y • (a', b') = (a', b') →
      Commute ((j k')⁻¹ * (p * toPermLimit X k * p⁻¹)) (j y) := by
    rcases hfar with ⟨hb, hN⟩ | hcl
    · have hb' := (h.mem_iff hp.2.2.2.1).1 hb
      have h1 := h.smul k⁻¹ k'⁻¹ hN
      rw [inv_smul_smul, inv_smul_smul, map_inv, map_inv, inv_inv] at h1
      have h2 := h.mem_right hb' hp.2.2.2.1 h1
      have h3 := ((hpc.symm.trans (carriesStabilizer_exchange hk hkb hab (toPermLimit X))).trans
        hpc).trans (carriesStabilizer_exchange hk' hkb' hab' j).symm
      rw [show (j k')⁻¹ * p * toPermLimit X k * p⁻¹ =
        (j k')⁻¹ * (p * (toPermLimit X k * p⁻¹)) by group] at h2
      obtain ⟨z, hz, hzs⟩ := h.separates_right hb' a' a' hp.2.1.symm hp.2.1.symm _ h2
        ⟨fun hx => (h3.exists_right (smul_swap_eq_iff.1 hx)).imp fun y hy =>
            ⟨smul_swap_eq_iff.2 hy.1, hy.2⟩,
          fun hx => (h3.exists_left (smul_swap_eq_iff.1 hx)).imp fun y hy =>
            ⟨smul_swap_eq_iff.2 hy.1, hy.2⟩⟩
      intro y hy
      have h4 := hzs y (smul_swap_eq_iff.2 hy)
      rw [(hcomm z y (smul_swap_eq_iff.1 hz) hy).eq, mul_inv_cancel_right, mul_inv_eq_iff_eq_mul]
        at h4
      rwa [mul_assoc p]
    · have hcov : ∀ z ∈ stabilizer Y a', z ∈ stabilizer Y (a', b') ∨
          k'⁻¹ * z ∈ stabilizer Y (a', b') := fun z hz => by
        have hz' : z • a' = a' := hz
        refine (hab' z hz).imp (fun h => Prod.ext hz h) fun h => Prod.ext ?_ ?_
        · show (k'⁻¹ * z) • a' = a'
          rw [mul_smul, hz', inv_smul_eq_iff, hk']
        · show (k'⁻¹ * z) • b' = b'
          rw [mul_smul, h, inv_smul_smul]
      rcases mem_limitClosure_or hcov hcl with hq | hq
      · exfalso
        obtain ⟨x, hxa, hxb, hxk⟩ := hne
        obtain ⟨y, hy, hyx⟩ := hpc.exists_right (x := x) (Prod.ext hxa hxb)
        have h1 := commute_of_mem_limitClosure hq fun z hz => (hcomm z y hz hy).map j
        rw [hyx] at h1
        refine hxk (hi ?_)
        have h2 := h1.eq
        simp only [mul_assoc, inv_mul_cancel_left, mul_right_inj] at h2
        simp only [← mul_assoc, mul_left_inj] at h2
        rw [map_mul, map_mul, h2]
      · exact fun y hy => commute_of_mem_limitClosure hq fun z hz => (hcomm z y hz hy).map j
  have hle : stabilizer X a ⊓ stabilizer X b ≤ stabilizer X a := inf_le_left
  obtain ⟨e⟩ := hT.edge hp.1
  refine hD.exists_respectsMatching_of_exchange hi hj hp hk hk' hkb hkb' hall hab hab' (fun z => ?_)
    (fun x hxa hxb => ?_) ((MulEquiv.subgroupCongr ?_).trans
      ((Subgroup.subgroupOfEquivOfLe hle).trans e)) hne hT.torsionFree hT'.torsionFree
  · constructor
    · rintro ⟨x, hxa, hxb, rfl⟩
      obtain ⟨y, hy, hyx⟩ := hpc.exists_right (x := x) (Prod.ext hxa hxb)
      exact ⟨y, congrArg Prod.fst hy, congrArg Prod.snd hy, hyx⟩
    · rintro ⟨y, hya, hyb, rfl⟩
      obtain ⟨x, hx, hyx⟩ := hpc.exists_left (y := y) (Prod.ext hya hyb)
      exact ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx, hyx.symm⟩
  · obtain ⟨y, hy, hyx⟩ := hpc.exists_right (x := x) (Prod.ext hxa hxb)
    exact hyx ▸ hs y hy
  · rw [inf_comm, Subgroup.inf_subgroupOf_right]

end UniversalPairing
