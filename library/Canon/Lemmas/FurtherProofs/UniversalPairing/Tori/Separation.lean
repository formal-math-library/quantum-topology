/-
Edges at a node of a tree that are conjugate in all finite quotients.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.PowerGluing
import Mathlib.Order.Filter.Finite

/-!
# Edges that are conjugate in all finite quotients

Let a group `G` act on a tree so that the stabilisers of the nodes have finite quotients that see
the stabilisers of the edges exactly modulo `n`-th powers, for most products `n` of two large
primes.  Suppose that at one node `a` such quotients separate elements of edges that are not
equivalent under a subgroup of finite index.  Then this is so in finite quotients of `G`: if an
element `u` of the stabiliser of `a` conjugates an element of one edge to some element of another
modulo a small normal subgroup, then `u` carries the first edge to the second, up to an element of a
given normal subgroup of finite index.

## Main results

* `UniversalPairing.exists_normal_forall_exists_smul_eq`: all elements of all edges.
* `UniversalPairing.exists_normal_forall_exists_smul_eq_of_le`: one element.
-/

open MulAction

namespace UniversalPairing

variable {G α : Type*} [Group G] [MulAction G α] {T : SimpleGraph α}

/-- At almost all primes `p`, the elements of `N` in the stabiliser of `a` conjugate `x` to no
element of `N` other than one that fixes the edge from `a` to `b`, in finite quotients of this
stabiliser in which the elements of `N` that fix an edge at `a` have order dividing `p`. -/
def SeparatesAt (T : SimpleGraph α) (N : Subgroup G) (a b : α) (x : G) : Prop :=
  ∃ m : ℕ, ∀ p : ℕ, p.Prime → m ≤ p → ∃ K ≤ stabilizer G a, K.relIndex (stabilizer G a) ≠ 0 ∧
    (∀ h ∈ stabilizer G a, ∀ y ∈ K, h * y * h⁻¹ ∈ K) ∧
    (∀ c, T.Adj a c → ∀ y ∈ stabilizer G a ⊓ stabilizer G c, y ∈ N → y ^ p ∈ K) ∧
    ∀ y ∈ stabilizer G a ⊓ stabilizer G b, y ∈ N → y ≠ 1 →
      ∀ g ∈ stabilizer G a, g ∈ N → g * x * g⁻¹ * y⁻¹ ∉ K

variable (hT : T.IsTree) (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b))
  (hinv : ∀ (g : G) a b, T.Adj a b → g • a = b → g • b ≠ a) [Finite (orbitRel.Quotient G α)]
  (hloc : ∀ a, ∃ B : Set α, B.Finite ∧ ∀ b, T.Adj a b → ∃ g : G, g • a = a ∧ g • b ∈ B)
  (hpow : ∀ a : α, ∀ᶠ n in Nat.primePairs, ∃ K, IsPowerSubgroup T (⊤ : Subgroup G) n a K)

include hT hadj hinv hloc hpow in
/-- Elements that are separated at a node are separated in a finite quotient of the group. -/
theorem SeparatesAt.exists_normal {N : Subgroup G} [N.Normal] [N.FiniteIndex] {a b : α} {x : G}
    (h : SeparatesAt T N a b x) (hx : x ∈ stabilizer G a) :
    ∃ M : Subgroup G, M.Normal ∧ M.FiniteIndex ∧
      ∀ y ∈ stabilizer G a ⊓ stabilizer G b, y ∈ N → y ≠ 1 →
        ∀ g ∈ stabilizer G a, g ∈ N → g * x * g⁻¹ * y⁻¹ ∉ M := by
  obtain ⟨m, hm⟩ := h
  have hsep : ∀ᶠ n in Nat.primePairs, n.Coprime N.index ∧ ∃ K ≤ stabilizer G a,
      K.relIndex (stabilizer G a) ≠ 0 ∧ (∀ h ∈ stabilizer G a, ∀ y ∈ K, h * y * h⁻¹ ∈ K) ∧
      (∀ c, T.Adj a c → ∀ y ∈ stabilizer G a ⊓ stabilizer G c, y ∈ N → y ^ n ∈ K) ∧
      ∀ y ∈ stabilizer G a ⊓ stabilizer G b, y ∈ N → y ≠ 1 →
        ∀ g ∈ stabilizer G a, g ∈ N → g * x * g⁻¹ * y⁻¹ ∉ K := by
    refine Nat.eventually_primePairs.2 ⟨max m (N.index + 1), fun q hq hmq =>
      ⟨N.index + 1, fun p hp hNp => ⟨?_, ?_⟩⟩⟩
    · have hcop : ∀ r, r.Prime → N.index + 1 ≤ r → r.Coprime N.index := fun r hr hrN =>
        Nat.coprime_of_lt_prime Subgroup.FiniteIndex.index_ne_zero (by omega) hr
      exact (hcop q hq ((le_max_right _ _).trans hmq)).mul_left (hcop p hp hNp)
    · obtain ⟨K, hK, hK', hK'', hu, hxK⟩ := hm q hq ((le_max_left _ _).trans hmq)
      exact ⟨K, hK, hK', hK'', fun c hc y hy hyN => by
        rw [pow_mul]
        exact pow_mem (hu c hc y hy hyN) p, hxK⟩
  obtain ⟨n, ⟨hn, K, hK, hK', hK'', hu, hxK⟩, hreps, L, hL⟩ := (hsep.and ((Filter.eventually_all.2
    fun i : orbitRel.Quotient G α => hpow i.out).and (hpow a))).exists
  have hL' := hL.inf (N := N) hn
  obtain ⟨M, hM, hM', hMK⟩ := exists_normal_inf_stabilizer_le (N := N) (n := n) hT hadj hinv hloc
    (fun i => (hreps i).imp' (· ⊓ N) fun _ h => h.inf hn) (a := a) (K := K ⊓ (L ⊓ N))
    { le := inf_le_left.trans hK
      relIndex_ne_zero := Subgroup.relIndex_inf_ne_zero hK' hL'.relIndex_ne_zero
      conj_mem := fun y hy z hz => ⟨hK'' y hy z hz.1, hL'.conj_mem y hy z hz.2⟩
      mem_iff := fun c hc y hy => by
        refine ⟨fun h => (hL'.mem_iff c hc y hy).1 h.2, ?_⟩
        rintro ⟨z, hz, hzN, rfl⟩
        exact ⟨hu c hc z hz hzN, (hL'.mem_iff c hc _ hy).2 ⟨z, hz, hzN, rfl⟩⟩ }
  refine ⟨M, hM, hM', fun y hy hyN hy1 g hg hgN hgM => hxK y hy hyN hy1 g hg hgN ?_⟩
  have hst : g * x * g⁻¹ * y⁻¹ ∈ stabilizer G a :=
    mul_mem (mul_mem (mul_mem hg hx) (inv_mem hg)) (inv_mem hy.1)
  exact (hMK ⟨hgM, hst⟩).1

include hT hadj hinv hloc hpow in
/-- Let `x` fix the edge from `a` to `b'`, and suppose that for all small subgroups `N` of finite
index the powers in `N` of the conjugates of `x` are separated at `a` from the elements of the edge
to `b`, when no element of `N` carries the one edge to the other.  Then elements of the stabiliser
of `a` that conjugate `x` to an element of the edge to `b` in a small finite quotient carry the
first edge to the second, up to the elements of a given normal subgroup of finite index. -/
theorem exists_normal_forall_exists_smul_eq_of_le {a b b' : α} {x : G} (N₀ : Subgroup G) [N₀.Normal]
    [N₀.FiniteIndex] (hsep : ∀ (N : Subgroup G) [N.Normal] [N.FiniteIndex], N ≤ N₀ →
      ∀ u ∈ stabilizer G a, (∀ g ∈ stabilizer G a, g ∈ N → g • u • b' ≠ b) →
        SeparatesAt T N a b ((u * x * u⁻¹) ^ N.index))
    (hne : ∃ w ∈ stabilizer G a ⊓ stabilizer G b, w ≠ 1)
    (htf : ∀ w ∈ stabilizer G a ⊓ stabilizer G b, w ≠ 1 → ∀ m : ℕ, m ≠ 0 → w ^ m ≠ 1)
    (hx : x ∈ stabilizer G a) (N : Subgroup G) [N.Normal] [N.FiniteIndex] :
    ∃ M : Subgroup G, M.Normal ∧ M.FiniteIndex ∧ M ≤ N ∧ ∀ g ∈ stabilizer G a,
      ∀ y ∈ stabilizer G a ⊓ stabilizer G b, g * x * g⁻¹ * y⁻¹ ∈ M →
        ∃ h ∈ stabilizer G a, h ∈ N ∧ (h * g) • b' = b := by
  wlog hN : N ≤ N₀ generalizing N
  · obtain ⟨M, hM, hM', hMN, h⟩ := this (N ⊓ N₀) inf_le_right
    exact ⟨M, hM, hM', hMN.trans inf_le_left, fun g hg y hy hgM =>
      (h g hg y hy hgM).imp fun _ h => ⟨h.1, h.2.1.1, h.2.2⟩⟩
  have hi : N.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have key : ∀ q : G ⧸ N, ∃ M : Subgroup G, M.Normal ∧ M.FiniteIndex ∧ ∀ g ∈ stabilizer G a,
      (g : G ⧸ N) = q → (∀ h ∈ stabilizer G a, h ∈ N → (h * g) • b' ≠ b) →
        ∀ y ∈ stabilizer G a ⊓ stabilizer G b, g * x * g⁻¹ * y⁻¹ ∉ M := fun q => by
    by_cases hq : ∃ g₀ ∈ stabilizer G a, (g₀ : G ⧸ N) = q ∧
        ∀ h ∈ stabilizer G a, h ∈ N → (h * g₀) • b' ≠ b
    · obtain ⟨g₀, hg₀, rfl, hbad⟩ := hq
      obtain ⟨M, hM, hM', hMx⟩ := (hsep N hN g₀ hg₀
        (fun h hh hhN => by rw [smul_smul]; exact hbad h hh hhN)).exists_normal hT hadj hinv
          hloc hpow (pow_mem (mul_mem (mul_mem hg₀ hx) (inv_mem hg₀)) _)
      refine ⟨M, hM, hM', fun g hg hgq _ y hy hgM => ?_⟩
      -- a non-trivial element of the edge in `N` that agrees with a power of `y`
      obtain ⟨z, hz, hzN, hz1, hzy⟩ : ∃ z ∈ stabilizer G a ⊓ stabilizer G b, z ∈ N ∧ z ≠ 1 ∧
          (z : G ⧸ M) = (y : G ⧸ M) ^ N.index := by
        rcases eq_or_ne y 1 with rfl | hy1
        · obtain ⟨w, hw, hw1⟩ := hne
          have hk := (N ⊓ M).pow_index_mem w
          exact ⟨_, pow_mem hw _, hk.1, htf w hw hw1 _ Subgroup.FiniteIndex.index_ne_zero,
            by rw [(QuotientGroup.eq_one_iff _).2 hk.2, QuotientGroup.mk_one, one_pow]⟩
        · exact ⟨_, pow_mem hy _, N.pow_index_mem y, htf y hy hy1 _ hi, rfl⟩
      refine hMx z hz hzN hz1 (g * g₀⁻¹) (mul_mem hg (inv_mem hg₀)) ?_ ?_
      · refine (QuotientGroup.eq_one_iff _).1 ?_
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hgq, mul_inv_cancel]
      · rw [← conj_pow, show g * g₀⁻¹ * (g₀ * x * g₀⁻¹) * (g * g₀⁻¹)⁻¹ = g * x * g⁻¹ by group]
        refine (QuotientGroup.eq_one_iff _).1 ?_
        have h := (QuotientGroup.eq_one_iff (N := M) _).2 hgM
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at h
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, hzy, h,
          mul_inv_cancel]
    · exact ⟨⊤, inferInstance, inferInstance, fun g hg hgq h => absurd ⟨g, hg, hgq, h⟩ hq⟩
  choose M hM hM' hMq using key
  refine ⟨N ⊓ ⨅ q, M q, ?_, ?_, inf_le_left, fun g hg y hy hgM => ?_⟩
  · have := Subgroup.normal_iInf_normal hM
    infer_instance
  · have := Subgroup.finiteIndex_iInf hM'
    infer_instance
  · by_contra! h
    exact hMq g g hg rfl h y hy (Subgroup.mem_iInf.1 hgM.2 g)

include hT hadj hinv hloc hpow in
/-- **Edges that are conjugate in all finite quotients.**  Suppose that elements of edges at `a` are
separated at `a` when no element of the given subgroup of finite index carries one edge to the
other.  Then elements of the stabiliser of `a` that conjugate an element of the edge to `b'` to one
of the edge to `b` in a small finite quotient carry the first edge to the second, up to the elements
of a given normal subgroup of finite index. -/
theorem exists_normal_forall_exists_smul_eq {a : α}
    (hsep : ∀ (N : Subgroup G) [N.Normal] [N.FiniteIndex] b b', T.Adj a b → T.Adj a b' →
      (∀ g ∈ stabilizer G a, g ∈ N → g • b' ≠ b) →
      ∀ x ∈ stabilizer G a ⊓ stabilizer G b', x ∈ N → x ≠ 1 → SeparatesAt T N a b x)
    (htf : ∀ c, T.Adj a c → (∃ w ∈ stabilizer G a ⊓ stabilizer G c, w ≠ 1) ∧
      ∀ w ∈ stabilizer G a ⊓ stabilizer G c, w ≠ 1 → ∀ m : ℕ, m ≠ 0 → w ^ m ≠ 1)
    {b b' : α} (hb : T.Adj a b) (hb' : T.Adj a b') {x : G}
    (hx : x ∈ stabilizer G a ⊓ stabilizer G b') (hx1 : x ≠ 1) (N : Subgroup G) [N.Normal]
    [N.FiniteIndex] :
    ∃ M : Subgroup G, M.Normal ∧ M.FiniteIndex ∧ M ≤ N ∧ ∀ g ∈ stabilizer G a,
      ∀ y ∈ stabilizer G a ⊓ stabilizer G b, g * x * g⁻¹ * y⁻¹ ∈ M →
        ∃ h ∈ stabilizer G a, h ∈ N ∧ (h * g) • b' = b := by
  refine exists_normal_forall_exists_smul_eq_of_le hT hadj hinv hloc hpow ⊤
    (fun N _ _ _ u hu hbad => ?_) (htf b hb).1 (htf b hb).2 hx.1 N
  have hx' := conj_mem_inf_stabilizer hu hx
  have hb'' : T.Adj a (u • b') := by
    have h := hadj u a b' hb'
    rwa [show u • a = a from hu] at h
  exact hsep N b (u • b') hb hb'' hbad _ (pow_mem hx' N.index) (N.pow_index_mem _)
    ((htf _ hb'').2 _ hx' (fun h => hx1 (by simpa using h)) _ Subgroup.FiniteIndex.index_ne_zero)

end UniversalPairing
