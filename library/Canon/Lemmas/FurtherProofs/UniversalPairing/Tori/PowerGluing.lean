/-
Gluing finite quotients of vertex groups that see the edges modulo powers.
-/
import Canon.Lemmas.GroupTheory.CongruenceGluing.PrimePairs
import Canon.Lemmas.GroupTheory.TreeSeparability.Compatible

/-!
# Gluing finite quotients of vertex groups

Let a group `G` act on a tree, and let `N` be a normal subgroup.  Subgroups of finite index of the
stabilisers of the nodes which meet the stabiliser of every edge exactly in the `n`-th powers of its
elements in `N` agree on edges.  So each of them contains the elements of a normal subgroup of
finite index of `G` that fix the node.

## Main definitions

* `UniversalPairing.IsPowerSubgroup`: these subgroups.

## Main results

* `UniversalPairing.exists_normal_inf_stabilizer_le`: the normal subgroup of `G`.
-/

open MulAction

namespace UniversalPairing

variable {G α : Type*} [Group G] [MulAction G α] {T : SimpleGraph α} {N : Subgroup G} {n : ℕ}

/-- The elements of a stabiliser carry the stabilisers of edges to each other. -/
theorem conj_mem_inf_stabilizer {a b : α} {g x : G} (hg : g ∈ stabilizer G a)
    (hx : x ∈ stabilizer G a ⊓ stabilizer G b) :
    g * x * g⁻¹ ∈ stabilizer G a ⊓ stabilizer G (g • b) := by
  refine Subgroup.mem_inf.2 ⟨mul_mem (mul_mem hg hx.1) (inv_mem hg), ?_⟩
  have hb : x • b = b := hx.2
  change (g * x * g⁻¹) • g • b = g • b
  rw [mul_smul, inv_smul_smul, mul_smul, hb]

/-- A normal subgroup of finite index of the stabiliser of a node which meets the stabiliser of each
edge at the node in the `n`-th powers of its elements in `N`. -/
structure IsPowerSubgroup (T : SimpleGraph α) (N : Subgroup G) (n : ℕ) (a : α) (K : Subgroup G) :
    Prop where
  le : K ≤ stabilizer G a
  relIndex_ne_zero : K.relIndex (stabilizer G a) ≠ 0
  conj_mem : ∀ h ∈ stabilizer G a, ∀ x ∈ K, h * x * h⁻¹ ∈ K
  mem_iff : ∀ b, T.Adj a b → ∀ x ∈ stabilizer G a ⊓ stabilizer G b,
    x ∈ K ↔ ∃ y ∈ stabilizer G a ⊓ stabilizer G b, y ∈ N ∧ y ^ n = x

/-- The conjugates of such a subgroup. -/
theorem IsPowerSubgroup.comap_conj [hN : N.Normal]
    (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b))
    {a a' : α} {K : Subgroup G} (h : IsPowerSubgroup T N n a' K) {g : G} (hg : g • a = a') :
    IsPowerSubgroup T N n a (K.comap (MulAut.conj g).toMonoidHom) := by
  subst hg
  have hst : ∀ {x : G} {b : α}, g * x * g⁻¹ ∈ stabilizer G (g • b) ↔ x ∈ stabilizer G b :=
    fun {x b} => by simp [mem_stabilizer_iff, mul_smul]
  refine ⟨fun x hx => hst.1 (h.le hx), ?_, fun y hy x hx => ?_, fun b hb x hx => ?_⟩
  · rw [Subgroup.relIndex_comap, ← stabilizer_smul_eq_stabilizer_map_conj]
    exact h.relIndex_ne_zero
  · simpa [mul_assoc] using h.conj_mem _ (hst.2 hy) _ hx
  · refine (h.mem_iff (g • b) (hadj g a b hb) (g * x * g⁻¹) ⟨hst.2 hx.1, hst.2 hx.2⟩).trans ?_
    constructor
    · rintro ⟨y, hy, hyN, hyx⟩
      obtain ⟨y, rfl⟩ := (MulAut.conj g).surjective y
      refine ⟨y, ⟨hst.1 hy.1, hst.1 hy.2⟩, by simpa [mul_assoc] using hN.conj_mem _ hyN g⁻¹,
        (MulAut.conj g).injective ((map_pow _ _ _).trans hyx)⟩
    · rintro ⟨y, hy, hyN, rfl⟩
      exact ⟨g * y * g⁻¹, ⟨hst.2 hy.1, hst.2 hy.2⟩, hN.conj_mem y hyN g, conj_pow⟩

/-- Intersections with a normal subgroup of index prime to the exponent. -/
theorem IsPowerSubgroup.inf [hN : N.Normal] [N.FiniteIndex] {a : α} {K : Subgroup G}
    (h : IsPowerSubgroup T ⊤ n a K) (hn : n.Coprime N.index) : IsPowerSubgroup T N n a (K ⊓ N) where
  le := inf_le_left.trans h.le
  relIndex_ne_zero := Subgroup.relIndex_inf_ne_zero h.relIndex_ne_zero
    (Subgroup.isFiniteRelIndex_of_finiteIndex.relIndex_ne_zero)
  conj_mem y hy x hx := ⟨h.conj_mem y hy x hx.1, hN.conj_mem x hx.2 y⟩
  mem_iff b hb x hx := by
    constructor
    · rw [Subgroup.mem_inf]
      rintro ⟨hxK, hxN⟩
      obtain ⟨y, hy, -, rfl⟩ := (h.mem_iff b hb x hx).1 hxK
      refine ⟨y, hy, ?_, rfl⟩
      obtain ⟨u, v, huv⟩ : IsCoprime (n : ℤ) (N.index : ℤ) := Nat.isCoprime_iff_coprime.2 hn
      rw [← zpow_one y, ← huv, zpow_add, mul_comm u, mul_comm v, zpow_mul, zpow_mul, zpow_natCast,
        zpow_natCast]
      exact mul_mem (zpow_mem hxN _) (zpow_mem (N.pow_index_mem y) _)
    · rintro ⟨y, hy, hyN, rfl⟩
      exact ⟨(h.mem_iff b hb _ hx).2 ⟨y, hy, trivial, rfl⟩, pow_mem hyN _⟩

/-- **Gluing.**  If the stabilisers of all nodes have normal subgroups of finite index that meet
those of the edges in the `n`-th powers, each such subgroup contains the elements of a normal
subgroup of finite index of `G` that fix the node. -/
theorem exists_normal_inf_stabilizer_le [N.Normal] (hT : T.IsTree)
    (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b))
    (hinv : ∀ (g : G) a b, T.Adj a b → g • a = b → g • b ≠ a)
    [Finite (orbitRel.Quotient G α)]
    (hloc : ∀ a, ∃ B : Set α, B.Finite ∧ ∀ b, T.Adj a b → ∃ g : G, g • a = a ∧ g • b ∈ B)
    (hK : ∀ i : orbitRel.Quotient G α, ∃ K, IsPowerSubgroup T N n i.out K) {a : α} {K : Subgroup G}
    (h : IsPowerSubgroup T N n a K) :
    ∃ M : Subgroup G, M.Normal ∧ M.FiniteIndex ∧ M ⊓ stabilizer G a ≤ K := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : G, c • (Quotient.mk'' a : orbitRel.Quotient G α).out = a :=
    Quotient.exact' (Quotient.out_eq' (Quotient.mk'' a : orbitRel.Quotient G α)).symm
  have hP : ∀ i : orbitRel.Quotient G α, ∃ P, IsPowerSubgroup T N n i.out P ∧
      (i = Quotient.mk'' a → P = K.comap (MulAut.conj c).toMonoidHom) := fun i => by
    by_cases hi : i = Quotient.mk'' a
    · subst hi
      exact ⟨_, h.comap_conj hadj hc, fun _ => rfl⟩
    · obtain ⟨P, hP⟩ := hK i
      exact ⟨P, hP, fun h => absurd h hi⟩
  choose P hP hPa using hP
  obtain ⟨F, hF, -, hFa⟩ := SimpleGraph.IsTree.exists_equivariant_extension (fun i _ => P i)
    fun i x hx _ y hy => (hP i).conj_mem x hx y hy
  have hM : ∀ a, IsPowerSubgroup T N n a (F a a) := fun a => by
    obtain ⟨g, i, hg, hFi⟩ := hFa a a
    rw [hFi]
    exact (hP i).comap_conj hadj hg
  obtain ⟨M, hM₁, hM₂, hM₃⟩ := hT.exists_normal_of_compatible hadj hinv hloc
    (M := fun a => F a a) (fun a => (hM a).le) (fun a => (hM a).relIndex_ne_zero)
    (fun g a x hx => hF.conj_mem g hx) fun a b hab x hx hxb => by
      obtain ⟨y, hy, hyN, hyx⟩ := ((hM a).mem_iff b hab x ⟨(hM a).le hx, hxb⟩).1 hx
      exact ((hM b).mem_iff a hab.symm x ⟨hxb, (hM a).le hx⟩).2 ⟨y, hy.symm, hyN, hyx⟩
  refine ⟨M, hM₁, hM₂, (hM₃ a).trans ?_⟩
  obtain ⟨g, i, hg, hFi⟩ := hFa a a
  obtain rfl : i = Quotient.mk'' a := by
    rw [← Quotient.out_eq' i, ← hg]
    exact Quotient.sound' ⟨g, rfl⟩
  have hcg : c * g ∈ stabilizer G a := (mul_smul c g a).trans (by rw [hg, hc])
  rw [hFi, hPa _ rfl]
  intro x hx
  simpa [mul_assoc] using h.conj_mem _ (inv_mem hcg) _ hx

end UniversalPairing
