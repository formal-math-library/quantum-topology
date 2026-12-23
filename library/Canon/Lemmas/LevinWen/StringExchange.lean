import Canon.Lemmas.CombinatorialMap.Homology
import Canon.Lemmas.Quantum.Stabilizer.PauliPhases
import Mathlib.Data.List.Iterate

/-!
# Exchanging particles of the toric code with strings

Three strings that start at one corner of a cell decomposition exchange two particles: one particle
moves from the end of the first string to the end of the third, another one from the end of the
second to the end of the first, and then the first particle goes on to the end of the second. Each
string is passed once in either direction, so the phases of the string operators cancel. What is
left is the statistics of the particles.

## Main results

* `CombinatorialMapB.pathChain_dotProduct_turn`: how often a string that leaves a vertex is crossed
  by a dual string that turns round the vertex.
* `Quantum.exchange_eq_smul`: the exchange of two particles with unitary string operators.
* `LevinWen.exchange_eq`: on a combinatorial map the composite of a charge and a flux is a fermion,
  the other particles of the toric code are bosons.
-/

namespace CombinatorialMapB

variable {D V E F : Type*} [Fintype D]

/-- The chain of a list of darts, paired with a function on the edges, sums its values along the
list. -/
theorem pathChain_dotProduct [DecidableEq E] [Fintype E] (M : CombinatorialMapB D V E F)
    (γ : List D) (f : E → ZMod 2) :
    M.pathChain γ ⬝ᵥ f = (γ.map fun d => f (M.edge d)).sum := by
  induction γ with
  | nil => rw [pathChain_nil, zero_dotProduct]; rfl
  | cons d γ ih =>
    rw [pathChain_cons, add_dotProduct, ih, single_dotProduct, one_mul, List.map_cons,
      List.sum_cons]

/-- An edge path that starts away from a vertex and never comes to it has no dart there. -/
theorem IsPath.vert_ne {M : CombinatorialMapB D V E F} {v : V} :
    ∀ {γ : List D} {u w : V}, M.IsPath γ u w → u ≠ v → (∀ a ∈ γ, M.vert (M.flip a) ≠ v) →
      ∀ a ∈ γ, M.vert a ≠ v
  | b :: γ, u, w, h, hu, hv, a, ha => by
    obtain ⟨h1, h2⟩ : M.vert b = u ∧ M.IsPath γ (M.vert (M.flip b)) w := h
    rcases List.mem_cons.1 ha with rfl | ha
    · rwa [h1]
    · exact h2.vert_ne (hv b List.mem_cons_self) (fun c hc => hv c (List.mem_cons_of_mem b hc)) a
        ha

/-- The darts that follow a dart backwards round its vertex start there, too. -/
theorem vert_iterate_rot_symm (M : CombinatorialMapB D V E F) (d : D) (k : ℕ) :
    M.vert (M.rot.symm^[k] d) = M.vert d := by
  rw [M.vert_eq_iff]
  exact ⟨k, by
    rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
    exact (Function.LeftInverse.iterate M.rot.apply_symm_apply k) d⟩

/-- The darts that follow a dart backwards round its vertex form a path of the dual map. -/
theorem isPath_dual_iterate_rot_symm (M : CombinatorialMapB D V E F) :
    ∀ (d : D) (k : ℕ),
      M.dual.IsPath (List.iterate M.rot.symm d k) (M.face d) (M.face (M.rot.symm^[k] d))
  | _, 0 => rfl
  | d, k + 1 => by
    have h : M.face (M.flip d) = M.face (M.rot.symm d) := by
      rw [← M.face_flip_rot (M.rot.symm d), Equiv.apply_symm_apply]
    refine ⟨rfl, ?_⟩
    change M.dual.IsPath (List.iterate M.rot.symm (M.rot.symm d) k) (M.face (M.flip d)) _
    rw [h]
    exact M.isPath_dual_iterate_rot_symm (M.rot.symm d) k

/-- A string leaves the vertex of `d` along the `m`-th dart before `d` and does not come back. A
dual string turns round this vertex past `k` darts from `d` on, and then it does not cross the
string again. They cross exactly if `m < k`. -/
theorem pathChain_dotProduct_turn [DecidableEq E] [Fintype E] (M : CombinatorialMapB D V E F)
    {d : D} {m k N : ℕ} (hm : m < N) (hk : k ≤ N) (hN : (List.iterate M.rot.symm d N).Nodup)
    {α β : List D} {w : V} (hα : M.IsPath (M.rot.symm^[m] d :: α) (M.vert d) w)
    (hv : ∀ a ∈ M.rot.symm^[m] d :: α, M.vert (M.flip a) ≠ M.vert d)
    (hβ : ∀ a ∈ M.rot.symm^[m] d :: α, ∀ b ∈ β, M.edge a ≠ M.edge b) :
    M.pathChain (M.rot.symm^[m] d :: α) ⬝ᵥ
      M.dual.pathChain (List.iterate M.rot.symm d k ++ β) = if m < k then 1 else 0 := by
  classical
  have hT : ∀ b ∈ List.iterate M.rot.symm d k, M.vert b = M.vert d := fun b hb => by
    obtain ⟨i, -, rfl⟩ := List.mem_iterate.1 hb
    exact M.vert_iterate_rot_symm d i
  have hcount : ∀ a ∈ M.rot.symm^[m] d :: α,
      M.dual.pathChain (List.iterate M.rot.symm d k ++ β) (M.edge a) =
        ((List.iterate M.rot.symm d k).count a : ZMod 2) := fun a ha => by
    have h0 : (β.map M.edge).count (M.edge a) = 0 :=
      List.count_eq_zero.2 fun h => by
        obtain ⟨b, hb, hab⟩ := List.mem_map.1 h
        exact hβ a ha b hb hab.symm
    have h1 : ((List.iterate M.rot.symm d k).map M.edge).count (M.edge a) =
        (List.iterate M.rot.symm d k).count a := by
      rw [List.count, List.countP_map, List.count]
      refine List.countP_congr fun b hb => ?_
      simp only [Function.comp_apply, beq_iff_eq, M.edge_eq_iff]
      refine ⟨fun h => h.elim Eq.symm fun h => ?_, fun h => Or.inl h.symm⟩
      exact absurd (by rw [h, M.flip_flip, hT b hb]) (hv a ha)
    change (((List.iterate M.rot.symm d k ++ β).map M.edge).count (M.edge a) : ZMod 2) = _
    rw [List.map_append, List.count_append, h0, h1, add_zero]
  have hnd : (List.iterate M.rot.symm d k).Nodup := by
    rw [← min_eq_left hk, ← List.take_iterate]
    exact hN.sublist (List.take_sublist k _)
  have h2 : (α.map fun a => M.dual.pathChain (List.iterate M.rot.symm d k ++ β) (M.edge a)).sum =
      0 := List.sum_eq_zero fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    rw [hcount a (List.mem_cons_of_mem _ ha), List.count_eq_zero.2, Nat.cast_zero]
    exact fun h => hα.2.vert_ne (hv _ List.mem_cons_self)
      (fun c hc => hv c (List.mem_cons_of_mem _ hc)) a ha (hT a h)
  rw [pathChain_dotProduct, List.map_cons, List.sum_cons, h2, add_zero,
    hcount _ List.mem_cons_self, hnd.count]
  have h3 : M.rot.symm^[m] d ∈ List.iterate M.rot.symm d k ↔ m < k := by
    refine ⟨fun h => ?_, fun h => List.mem_iterate.2 ⟨m, h, rfl⟩⟩
    obtain ⟨i, hi, hmi⟩ := List.mem_iterate.1 h
    have := (hN.getElem_inj_iff (i := m) (j := i) (hi := by simpa using hm)
      (hj := by simpa using hi.trans_le hk)).1 (by simpa using hmi)
    exact this ▸ hi
  simp only [h3]
  split_ifs <;> simp

end CombinatorialMapB

namespace Quantum

/-- If three unitary elements commute pairwise up to one sign, then exchanging two particles with
them gives this sign. -/
theorem exchange_eq_smul {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {a b c : A}
    (ha : a ∈ unitary A) (hb : b ∈ unitary A) (hc : c ∈ unitary A) {ε : ℂ} (hε : ε * ε = 1)
    (hab : b * a = ε • (a * b)) (hac : a * c = ε • (c * a))
    (hbc : star c * star b = ε • (star b * star c)) :
    b * star c * (a * star b) * (c * star a) = ε • 1 := by
  have h1 : star c * a = ε • (a * star c) := by
    calc star c * a = star c * (a * c) * star c := by
          rw [mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem hc, mul_one]
      _ = ε • (a * star c) := by
          rw [hac, mul_smul_comm, smul_mul_assoc, ← mul_assoc (star c),
            Unitary.star_mul_self_of_mem hc, one_mul]
  calc b * star c * (a * star b) * (c * star a)
      = b * (star c * a) * star b * c * star a := by simp only [mul_assoc]
    _ = ε • (b * a * (star c * star b) * c * star a) := by
        rw [h1]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = ε • ε • (b * a * star b * (star c * c) * star a) := by
        rw [hbc]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = b * a * star b * star a := by
        rw [smul_smul, hε, one_smul, Unitary.star_mul_self_of_mem hc, mul_one]
    _ = ε • 1 := by
        rw [hab, smul_mul_assoc, smul_mul_assoc, mul_assoc a, Unitary.mul_star_self_of_mem hb,
          mul_one, Unitary.mul_star_self_of_mem ha]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A power of a product of `σˣ` is the product for a multiple of the chain. -/
theorem pauliXString_pow_val (c : ι → ZMod 2) (a : ZMod 2) :
    pauliXString c ^ a.val = pauliXString (a • c) := by
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a with rfl | rfl
  · rw [zero_smul, pauliXString_zero]
    rfl
  · rw [one_smul]
    exact pow_one _

/-- A power of a product of `σᶻ` is the product for a multiple of the chain. -/
theorem pauliZString_pow_val (c : ι → ZMod 2) (a : ZMod 2) :
    pauliZString c ^ a.val = pauliZString (a • c) := by
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a with rfl | rfl
  · rw [zero_smul, pauliZString_zero]
    rfl
  · rw [one_smul]
    exact pow_one _

/-- Two products of Pauli operators commute up to the sign that counts the qubits at which a `σˣ` of
one meets a `σᶻ` of the other. -/
theorem pauliXString_mul_pauliZString_mul (x z x' z' : ι → ZMod 2) :
    pauliXString x * pauliZString z * (pauliXString x' * pauliZString z') =
      (if x ⬝ᵥ z' + x' ⬝ᵥ z = 0 then 1 else -1 : ℂ) •
        (pauliXString x' * pauliZString z' * (pauliXString x * pauliZString z)) := by
  have hs : ∀ u v : ZMod 2, (if u = 0 then 1 else -1 : ℂ) * (if v = 0 then 1 else -1) =
      if u + v = 0 then 1 else -1 := by
    intro u v
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) u with rfl | rfl <;>
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) v with rfl | rfl <;>
        simp [show (1 : ZMod 2) + 1 = 0 from rfl]
  calc pauliXString x * pauliZString z * (pauliXString x' * pauliZString z')
      = pauliXString x * (pauliZString z * pauliXString x') * pauliZString z' := by
        simp only [mul_assoc]
    _ = (if x' ⬝ᵥ z = 0 then 1 else -1 : ℂ) •
          (pauliXString x' * (pauliXString x * pauliZString z') * pauliZString z) := by
        rw [pauliZString_mul_pauliXString, dotProduct_comm z, mul_smul_comm, smul_mul_assoc,
          ← mul_assoc (pauliXString x), (commute_pauliXString x x').eq, mul_assoc, mul_assoc,
          (commute_pauliZString z z').eq]
        simp only [mul_assoc]
    _ = _ := by
        rw [pauliXString_mul_pauliZString, mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm, hs]
        simp only [mul_assoc]

end Quantum

namespace LevinWen

open Quantum

variable {D V E F : Type*} [Fintype D] [Fintype E] [DecidableEq E]

/-- **The composite of a charge and a flux is a fermion on the lattice.** Three edge paths `γ i`
leave the vertex of a dart `d` along different darts and never come back to it. The dual paths
`γ' i` turn from the corner of `d` round this vertex to these darts, and then they do not cross the
other edge paths. If two particles of the type `t` are exchanged along these strings, then the state
gets the sign `-1` if `t` is the composite of the charge and the flux, and the sign `1`
otherwise. -/
theorem exchange_eq (M : CombinatorialMapB D V E F) {d : D} {n : Fin 3 → ℕ} (hn : StrictMono n)
    (hd : (List.iterate M.rot.symm d (n 2 + 1)).Nodup) {γ γ' : Fin 3 → List D}
    (hγ : ∀ i, (∃ w, M.IsPath (γ i) (M.vert d) w) ∧ [M.rot.symm^[n i] d] <+: γ i ∧
      List.iterate M.rot.symm d (n i) <+: γ' i)
    (hv : ∀ i, ∀ a ∈ γ i, M.vert (M.flip a) ≠ M.vert d ∧
      ∀ j ≠ i, ∀ b ∈ (γ' j).drop (n j), M.edge b ≠ M.edge a) (t : ZMod 2 × ZMod 2)
    {S : Fin 3 → EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2)}
    (hS : ∀ i, S i =
      pauliXString (t.1 • M.pathChain (γ i)) * pauliZString (t.2 • M.dual.pathChain (γ' i))) :
    S 1 * star (S 2) * (S 0 * star (S 1)) * (S 2 * star (S 0)) =
      if t = (1, 1) then -1 else 1 := by
  have hle : ∀ i, n i ≤ n 2 := fun i => hn.monotone (Fin.le_last i)
  have hdot : ∀ i j, i ≠ j →
      M.pathChain (γ i) ⬝ᵥ M.dual.pathChain (γ' j) = if n i < n j then 1 else 0 := fun i j hij => by
    obtain ⟨⟨w, hw⟩, ⟨α, hα⟩, -⟩ := hγ i
    obtain ⟨-, -, β, hβ⟩ := hγ j
    have hi := hv i
    rw [← hα] at hw hi ⊢
    rw [← hβ]
    refine M.pathChain_dotProduct_turn (Nat.lt_succ_of_le (hle i)) ((hle j).trans (Nat.le_succ _))
      hd hw (fun a ha => (hi a ha).1) fun a ha b hb => ((hi a ha).2 j hij.symm b ?_).symm
    rwa [← hβ, List.drop_left' (List.length_iterate _ _ _)]
  have hmul : ∀ i j, i ≠ j → S i * S j = (if t = (1, 1) then -1 else 1 : ℂ) • (S j * S i) :=
    fun i j hij => by
      have hsum : M.pathChain (γ i) ⬝ᵥ M.dual.pathChain (γ' j) +
          M.pathChain (γ j) ⬝ᵥ M.dual.pathChain (γ' i) = 1 := by
        rw [hdot i j hij, hdot j i hij.symm]
        rcases lt_or_gt_of_ne (hn.injective.ne hij) with h | h
        · rw [if_pos h, if_neg h.not_gt, add_zero]
        · rw [if_neg h.not_gt, if_pos h, zero_add]
      have ht := (by decide : ∀ s : ZMod 2 × ZMod 2, s.2 * s.1 = 0 ↔ s ≠ (1, 1)) t
      rw [hS i, hS j, pauliXString_mul_pauliZString_mul]
      congr 1
      rw [dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, ← smul_add,
        ← smul_add, hsum, smul_eq_mul, smul_eq_mul, mul_one]
      simp only [ht, ne_eq, ite_not]
  have hu : ∀ i, S i ∈ unitary _ := fun i => by
    rw [hS i]
    exact pauliXString_mul_pauliZString_mem_unitary _ _
  have hε : (if t = (1, 1) then -1 else 1 : ℂ) * (if t = (1, 1) then -1 else 1) = 1 := by
    split_ifs <;> simp
  have hstar : star (S 2) * star (S 1) =
      (if t = (1, 1) then -1 else 1 : ℂ) • (star (S 1) * star (S 2)) := by
    rw [← star_mul, ← star_mul, hmul 1 2 (by decide), star_smul]
    congr 1
    split_ifs <;> simp
  rw [exchange_eq_smul (hu 0) (hu 1) (hu 2) hε (hmul 1 0 (by decide)) (hmul 0 2 (by decide)) hstar]
  split_ifs <;> simp

omit [Fintype E] [DecidableEq E] in
/-- Where three edges lead from one vertex to other vertices, they are three strings along which
two particles can be exchanged. -/
theorem exists_strings (M : CombinatorialMapB D V E F) (d : D)
    (hd : (List.iterate M.rot.symm d 3).Nodup)
    (hv : ∀ a ∈ List.iterate M.rot.symm d 3, M.vert (M.flip a) ≠ M.vert d) :
    ∃ (n : Fin 3 → ℕ) (γ γ' : Fin 3 → List D),
      StrictMono n ∧ (List.iterate M.rot.symm d (n 2 + 1)).Nodup ∧
        ∀ i, (∃ w, M.IsPath (γ i) (M.vert d) w) ∧ [M.rot.symm^[n i] d] <+: γ i ∧
          (∃ q, M.dual.IsPath (γ' i) (M.face d) q) ∧ List.iterate M.rot.symm d (n i) <+: γ' i ∧
          ∀ a ∈ γ i, M.vert (M.flip a) ≠ M.vert d ∧
            ∀ j ≠ i, ∀ b ∈ (γ' j).drop (n j), M.edge b ≠ M.edge a := by
  refine ⟨fun i => i, fun i => [M.rot.symm^[i] d], fun i => List.iterate M.rot.symm d i,
    fun _ _ h => h, hd, fun i => ⟨⟨_, M.vert_iterate_rot_symm d i, rfl⟩, List.prefix_rfl,
      ⟨_, M.isPath_dual_iterate_rot_symm d i⟩, List.prefix_rfl, fun a ha => ⟨hv a ?_, ?_⟩⟩⟩
  · rw [List.mem_singleton.1 ha]
    exact List.mem_iterate.2 ⟨i, i.2, rfl⟩
  · intro j _ b hb
    rw [List.drop_of_length_le (List.length_iterate _ _ _).le] at hb
    exact absurd hb List.not_mem_nil

end LevinWen
