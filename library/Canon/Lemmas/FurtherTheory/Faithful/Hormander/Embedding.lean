import Canon.QuantumRep.SUn.Representation

/-!
# Embedding by sections from local separation

Let `S k` be sets of continuous functions on a compact space with `S k * S l ⊆ S (k + l)`, such as
the sections of the powers of a line bundle. If every pair of points has a neighbourhood in which
`S k` separates for all large `k`, with a bound on `k` that may depend on the pair, then `S k`
separates all pairs for all large `k`.

The reason is that the exponents good for a pair are closed under addition, so that
compactness gives two coprime exponents good for all pairs, and all large numbers are combinations
of these.

## Main results

* `FurtherTheory.Faithful.eventually_forall_of_forall_eventually`: the argument for properties of
  numbers and points.
* `FurtherTheory.Faithful.eventuallyEmbeds_of_forall_eventually`: functions that separate locally
  separate all points.
-/

open Filter Topology QuantumRep.SUn

namespace FurtherTheory.Faithful

/-- All large numbers are combinations `a * K + b * L` with `0 < a` when `L` is congruent to one
modulo `K`. -/
theorem exists_eq_add_of_modEq_one {K L : ℕ} (hK : 0 < K) (h : L ≡ 1 [MOD K]) {n : ℕ}
    (hn : K * L + K ≤ n) : ∃ a b, 0 < a ∧ n = a * K + b * L := by
  have hmod : n % K * L ≡ n [MOD K] := by
    simpa using (Nat.mod_modEq n K).mul h
  have hle : n % K * L ≤ K * L := Nat.mul_le_mul_right L (Nat.mod_lt n hK).le
  obtain ⟨a, ha⟩ := (Nat.modEq_iff_dvd' (hle.trans (by omega))).1 hmod
  refine ⟨a, n % K, Nat.pos_of_ne_zero fun h0 => ?_, ?_⟩
  · subst h0
    omega
  · rw [mul_comm a]
    omega

/-- **From local to global exponents**: a property of numbers and points of a compact space that
holds near every point for all large numbers, and for every point is closed under addition of
the numbers, holds for all large numbers at all points. -/
theorem eventually_forall_of_forall_eventually {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {P : ℕ → X → Prop} (hP : ∀ x, ∀ᶠ k in atTop, ∀ᶠ y in 𝓝 x, P k y)
    (hadd : ∀ k l y, P k y → P l y → P (k + l) y) : ∀ᶠ k in atTop, ∀ y, P k y := by
  have hmul : ∀ k m y, 0 < m → P k y → P (m * k) y := fun k m y hm h => by
    induction m, hm using Nat.le_induction with
    | base => simpa using h
    | succ m _ ih => rw [add_mul, one_mul]; exact hadd _ _ _ ih h
  have key : ∀ K, 0 < K → ∃ k, 0 < k ∧ k ≡ 1 [MOD K] ∧ ∀ y, P k y := fun K hK => by
    have hk : ∀ x, ∃ k, 0 < k ∧ k ≡ 1 [MOD K] ∧ ∀ᶠ y in 𝓝 x, P k y := fun x => by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hP x)
      refine ⟨N * K + 1, by omega, ?_, hN _ (by nlinarith)⟩
      exact (Nat.modEq_zero_iff_dvd.2 (dvd_mul_left K N)).add_right 1
    choose k hk0 hk1 hkP using hk
    obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => {y | P (k x) y}) fun x _ => hkP x
    classical
    refine ⟨∏ x ∈ t, k x, Finset.prod_pos fun x _ => hk0 x, ?_, fun y => ?_⟩
    · clear ht
      induction t using Finset.induction_on with
      | empty => exact Nat.ModEq.refl _
      | insert a s ha ih => rw [Finset.prod_insert ha]; exact (hk1 a).mul ih
    · obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (ht.2 (Set.mem_univ y))
      rw [← Finset.mul_prod_erase t k hx, mul_comm]
      exact hmul _ _ _ (Finset.prod_pos fun x _ => hk0 x) hy
  obtain ⟨K, hK, -, hKP⟩ := key 1 one_pos
  obtain ⟨L, hL, hL1, hLP⟩ := key K hK
  refine eventually_atTop.2 ⟨K * L + K, fun n hn y => ?_⟩
  obtain ⟨a, b, ha, rfl⟩ := exists_eq_add_of_modEq_one hK hL1 hn
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simpa using hmul K a y ha (hKP y)
  · exact hadd _ _ _ (hmul K a y ha (hKP y)) (hmul L b y hb (hLP y))

/-- **Embedding from local separation**: if every point has a function of every large degree
that is not zero there, and every pair of points has a neighbourhood whose pairs over different
points of the base are separated in every large degree, then in all large degrees the functions
have no common zero and separate all pairs of points of the base. -/
theorem eventuallyEmbeds_of_forall_eventually {T B : Type*} [TopologicalSpace T] [CompactSpace T]
    {proj : T → B} {S : ℕ+ → Set (T → ℂ)} (hcont : ∀ k, ∀ F ∈ S k, Continuous F)
    (hmul : ∀ k l, ∀ F ∈ S k, ∀ G ∈ S l, F * G ∈ S (k + l))
    (hzero : ∀ x, ∀ᶠ k in atTop, ∃ F ∈ S k, F x ≠ 0)
    (hsep : ∀ x y, ∀ᶠ k in atTop, ∀ᶠ p in 𝓝 (x, y), proj p.1 ≠ proj p.2 →
      ∃ F ∈ S k, F p.1 = 0 ∧ F p.2 ≠ 0) :
    EventuallyEmbeds proj S := by
  have htop : ∀ {Q : ℕ+ → Prop}, (∀ᶠ k in atTop, Q k) → ∀ᶠ k : ℕ in atTop, ∀ hk : 0 < k,
      Q ⟨k, hk⟩ := fun {Q} h => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    exact eventually_atTop.2 ⟨N, fun k hk hk0 => hN _ hk⟩
  have key : ∀ᶠ k in atTop, ∀ p : T × T, ∀ hk : 0 < k, (∃ F ∈ S ⟨k, hk⟩, F p.1 ≠ 0) ∧
      (proj p.1 ≠ proj p.2 → ∃ F ∈ S ⟨k, hk⟩, F p.1 = 0 ∧ F p.2 ≠ 0) := by
    refine eventually_forall_of_forall_eventually (fun p => ?_) fun k l p h1 h2 hkl => ?_
    · filter_upwards [htop (hzero p.1), htop (hsep p.1 p.2), eventually_gt_atTop 0] with k h1 h2 h3
      obtain ⟨F, hF, hF0⟩ := h1 h3
      filter_upwards [((hcont _ F hF).comp continuous_fst).continuousAt.eventually_ne hF0, h2 h3]
        with q hq hq' hk
      exact ⟨⟨F, hF, hq⟩, hq'⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa only [zero_add] using h2 (by simpa using hkl)
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · exact h1 hk
      obtain ⟨⟨F, hF, hF0⟩, h1'⟩ := h1 hk
      obtain ⟨⟨G, hG, hG0⟩, h2'⟩ := h2 hl
      refine ⟨⟨F * G, hmul _ _ _ hF _ hG, mul_ne_zero hF0 hG0⟩, fun hp => ?_⟩
      obtain ⟨F', hF', hF1, hF2⟩ := h1' hp
      obtain ⟨G', hG', -, hG2⟩ := h2' hp
      exact ⟨F' * G', hmul _ _ _ hF' _ hG', mul_eq_zero_of_left hF1 _, mul_ne_zero hF2 hG2⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 key
  refine eventually_atTop.2 ⟨⟨N + 1, N.succ_pos⟩, fun k hk => ?_⟩
  have hNk : N ≤ (k : ℕ) := (Nat.le_succ N).trans hk
  exact ⟨fun x => (hN k hNk (x, x) k.pos).1, fun x y hxy => (hN k hNk (x, y) k.pos).2 hxy⟩

end FurtherTheory.Faithful
