import Canon.Lemmas.FurtherNotions.ClusterLaurent.Seed

/-!
# The Laurent phenomenon for quantum cluster coordinates

An element of a division ring that is a Laurent polynomial in the quantum cluster coordinates of a
seed, and in those after each single mutation at a vertex of a set `S`, is a Laurent polynomial in
the coordinates after every sequence of mutations at vertices of `S`.

The induction step compares the mutations at two vertices `j` and `m`. If there are no arrows that
make the mutation at `j` change the monomial of `m`, an element that is Laurent before and after the
mutation at `j` is Laurent after the mutation at `m` in the first seed exactly if it is in the
second; otherwise this holds with the two seeds exchanged.

## Main results

* `coordinatesAlong_pair`: two mutations at one vertex undo each other.
* `mem_laurent_iff_of_nonpos`: the comparison of two mutations.
* `mem_laurent_coordinatesAlong`: the Laurent phenomenon.
-/

open Skein QuasiRFactorisation Cluster

namespace FurtherNotions.ClusterLaurent

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {t : kˣ} {D : Type*} [DivisionRing D]
  [Algebra k D]

/-- Two mutations of an exchange function at one vertex undo each other. -/
theorem mutateExchange_pair (ε : I → I → ℚ) (j : I) :
    CoordinateSeed.mutateExchange (CoordinateSeed.mutateExchange ε j) j = ε := by
  funext a b
  unfold CoordinateSeed.mutateExchange
  by_cases h : a = j ∨ b = j
  · simp [h]
  · simp only [h, if_false, or_true, true_or, if_true, abs_neg, neg_mul_neg]
    split_ifs
    · ring
    · rfl

variable (t) in
/-- The elements `X i` of a division ring are the coordinates of a seed with the exchange function
`ε`: the values at the generators of an embedded quantum torus whose form is twice the transpose of
`ε`. -/
def IsTorusSeed (ε : I → I → ℚ) (X : I → D) : Prop :=
  ∃ (ω : (I → ℤ) →+ (I → ℤ) →+ ℤ) (ρ : QuantumTorus k t ω →ₐ[k] D), Function.Injective ρ ∧
    (∀ a b, ω b a = -ω a b) ∧
    (∀ i i', (ω (Pi.single i 1) (Pi.single i' 1) : ℚ) = 2 * ε i' i) ∧
    ∀ i, ρ (QuantumTorus.e t ω (Pi.single i 1)) = X i

/-- The factors of the mutation formula at the coordinate of a seed do not vanish. -/
theorem IsTorusSeed.one_add_smul_ne_zero {ε : I → I → ℚ} {X : I → D} (h : IsTorusSeed t ε X)
    (j : I) (c : k) : 1 + c • X j ≠ 0 ∧ 1 + c • (X j)⁻¹ ≠ 0 := by
  obtain ⟨ω, ρ, hρ, -, -, hX⟩ := h
  have key : ∀ (c : k) (a : I → ℤ), a ≠ 0 → 1 + c • ρ (QuantumTorus.e t ω a) ≠ 0 := by
    intro c a ha h0
    rw [← map_smul, ← map_one ρ, ← map_add, map_eq_zero_iff ρ hρ] at h0
    exact QuantumTorus.one_add_smul_e_ne_zero c ha h0
  have hs : (Pi.single j 1 : I → ℤ) ≠ 0 := by simp
  rw [← hX j]
  refine ⟨key c _ hs, ?_⟩
  rw [inv_apply_e, smul_smul]
  exact key _ _ (neg_ne_zero.2 hs)

/-- Two mutations of the coordinates of a seed at one vertex undo each other. -/
theorem coordinatesAlong_pair {ε : I → I → ℚ} {X : I → D} (h : IsTorusSeed t ε X) {j : I}
    (hj : ∀ i, ∃ e : ℤ, ε j i = e) :
    coordinatesAlong (algebraMap k D ((t ^ 2 : kˣ) : k)) (CoordinateSeed.mutateExchange ε j)
      (coordinatesAlong (algebraMap k D ((t ^ 2 : kˣ) : k)) ε X [j]) [j] = X := by
  funext i
  simp only [coordinatesAlong, if_true]
  by_cases hi : i = j
  · rw [if_pos hi, inv_inv, hi]
  rw [if_neg hi, if_neg hi]
  obtain ⟨e, he⟩ := hj i
  have he' : CoordinateSeed.mutateExchange ε j j i = ((-e : ℤ) : ℚ) := by
    rw [CoordinateSeed.mutateExchange, if_pos (Or.inl rfl), he, Int.cast_neg]
  rw [he, he', Int.floor_intCast, Int.floor_intCast, mul_assoc]
  set q := algebraMap k D ((t ^ 2 : kˣ) : k) with hq
  have hfac : ∀ x : D, (∀ c : k, 1 + c • x ≠ 0) → ∀ n : ℕ,
      ((List.range n).map fun a : ℕ => 1 + q ^ (2 * a + 1) * x).prod ≠ 0 := by
    intro x hx n h0
    obtain ⟨a, -, ha⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h0)
    rw [hq, ← map_pow, ← Algebra.smul_def] at ha
    exact hx _ ha
  have hprod : IsQuantumXVariety.mutationFactor q (X j) e *
      IsQuantumXVariety.mutationFactor q (X j)⁻¹ (-e) = 1 := by
    have hc : ∀ x : D, Commute q x := fun x => Algebra.commute_algebraMap_left _ _
    rcases le_total e 0 with h0 | h0
    · rw [IsQuantumDouble.mutationFactor_of_nonpos _ _ h0,
        IsQuantumDouble.mutationFactor_of_nonneg (hc _) (by omega), Int.natAbs_neg, inv_inv]
      exact mul_inv_cancel₀ (hfac _ (fun c => (h.one_add_smul_ne_zero j c).1) _)
    · rw [IsQuantumDouble.mutationFactor_of_nonneg (hc _) h0,
        IsQuantumDouble.mutationFactor_of_nonpos _ _ (by omega), Int.natAbs_neg]
      exact inv_mul_cancel₀ (hfac _ (fun c => (h.one_add_smul_ne_zero j c).2) _)
  rw [hprod, mul_one]

variable [Finite I]

/-- The coordinates after a mutation belong to a seed with the mutated exchange function. -/
theorem IsTorusSeed.mutation (hq : ∀ m : ℕ, 0 < m → ((t : k) ^ 2) ^ (2 * m) ≠ 1) {ε : I → I → ℚ}
    {X : I → D} (h : IsTorusSeed t ε X) {j : I} (hj : ∀ i, ∃ e : ℤ, ε j i = e) :
    IsTorusSeed t (CoordinateSeed.mutateExchange ε j)
      (coordinatesAlong (algebraMap k D ((t ^ 2 : kˣ) : k)) ε X [j]) := by
  obtain ⟨ω, ρ, hρ, hω, hε, hX⟩ := h
  obtain ⟨-, ω', -, g, -, -, -, hg, hω', hε', hgX, -⟩ := exists_mutation hω hq hρ hε hX hj
  exact ⟨ω', g, hg, hω', hε', hgX⟩

/-- **Two mutations.** If `ε j m ≤ 0`, an element that is a Laurent polynomial before and after the
mutation at `j` is one after a further mutation at `m` in the first seed exactly if it is in the
second. -/
theorem mem_laurent_iff_of_nonpos (hq : ∀ m : ℕ, 0 < m → ((t : k) ^ 2) ^ (2 * m) ≠ 1)
    {ε : I → I → ℚ} {X : I → D} (h : IsTorusSeed t ε X) {j m : I} (hjm : m ≠ j)
    (hj : ∀ i, ∃ e : ℤ, ε j i = e) (hm : ∀ i, ∃ e : ℤ, ε m i = e) (hs : ε j m ≤ 0) {x : D}
    (hx : x ∈ laurent k X)
    (hxj : x ∈ laurent k (coordinatesAlong (algebraMap k D ((t ^ 2 : kˣ) : k)) ε X [j])) :
    x ∈ laurent k (coordinatesAlong (algebraMap k D ((t ^ 2 : kˣ) : k)) ε X [m]) ↔
      x ∈ laurent k (coordinatesAlong (algebraMap k D ((t ^ 2 : kˣ) : k)) ε X [j, m]) := by
  obtain ⟨ω, ρ, hρ, hω, hε, hX⟩ := h
  obtain ⟨y, rfl⟩ := (mem_laurent_iff ρ hX).1 hx
  obtain ⟨M, ω', hM, g, hMM, hMm, hMs, hg, hω', hε', hgX, hiff⟩ :=
    exists_mutation hω hq hρ hε hX hj
  obtain ⟨x', hx'⟩ := (mem_laurent_iff g hgX).1 hxj
  have hm' : ∀ i, ∃ e : ℤ, CoordinateSeed.mutateExchange ε j m i = e :=
    mutateExchange_integral_row {a | a = j ∨ a = m} (by rintro a (rfl | rfl); exacts [hj, hm])
      (Or.inl rfl) (Or.inr rfl)
  have hsingle : ∀ a : I, (0 : ℤ) < Pi.evalAddMonoidHom (fun _ => ℤ) a (Pi.single a 1) := by simp
  have hM' : ∀ a b, ω' (M a) (M b) = ω a b := fun a b => by rw [← hM, hMM, hMM]
  have hreg : QuantumTorus.e t ω (Pi.single j 1) ∈
      regular t ω (Pi.evalAddMonoidHom _ m) (Pi.single m 1) := by
    obtain ⟨e, he⟩ := hm j
    have he0 : 0 ≤ e := by
      have h1 := exchange_antisymm hω hε m j
      rw [he] at h1
      rw [h1] at hs
      exact_mod_cast neg_nonpos.1 hs
    refine e_mem_regular hω hq (hsingle m) (m := e.toNat) ?_
    have h2 := hε j m
    rw [he] at h2
    rw [Int.toNat_of_nonneg he0]
    exact_mod_cast h2
  have hmap := map_mem_regular_iff (t := t) (c := Pi.single m 1) (φ := Pi.evalAddMonoidHom _ m)
    (φ' := Pi.evalAddMonoidHom _ m) M M hM hM' hMM (hMm m hjm) (hMm m hjm) (hsingle m) (f := x')
  rw [hMs m hjm hs] at hmap
  rw [mem_laurent_mutation_iff hω hq hρ hε hX hm,
    mem_regular_iff_of_conj (hsingle m) (by simp [hjm.symm]) (hsingle j) hreg ((hiff x' y).1 hx'),
    hmap, ← mem_laurent_mutation_iff hω' hq hg hε' hgX hm', hx']
  rfl

/-- **The Laurent phenomenon.** An element that is a Laurent polynomial in the coordinates of a seed
and in those after each single mutation at a vertex of a set `S` with integral rows is a Laurent
polynomial in the coordinates after every sequence of mutations at vertices of `S`. -/
theorem mem_laurent_coordinatesAlong (hq : ∀ m : ℕ, 0 < m → ((t : k) ^ 2) ^ (2 * m) ≠ 1)
    {S : Set I} {x : D} (ks : List I) (hks : ∀ j ∈ ks, j ∈ S) {ε : I → I → ℚ} {X : I → D}
    (h : IsTorusSeed t ε X) (hS : ∀ j ∈ S, ∀ i, ∃ e : ℤ, ε j i = e) (hx : x ∈ laurent k X)
    (hxS : ∀ j ∈ S,
      x ∈ laurent k (coordinatesAlong (algebraMap k D ((t ^ 2 : kˣ) : k)) ε X [j])) :
    x ∈ laurent k (coordinatesAlong (algebraMap k D ((t ^ 2 : kˣ) : k)) ε X ks) := by
  induction ks generalizing ε X with
  | nil => exact hx
  | cons j ks ih =>
    have hj : j ∈ S := hks j (List.mem_cons_self ..)
    have hpair := coordinatesAlong_pair h (hS j hj)
    have hS' : ∀ m ∈ S, ∀ i, ∃ e : ℤ, CoordinateSeed.mutateExchange ε j m i = e :=
      fun m hm => mutateExchange_integral_row S hS hj hm
    refine ih (fun m hm => hks m (List.mem_cons_of_mem _ hm)) (h.mutation hq (hS j hj)) hS'
      (hxS j hj) fun m hm => ?_
    by_cases hmj : m = j
    · have hx' := hx
      rw [← hpair] at hx'
      rw [hmj]
      exact hx'
    rcases le_total (ε j m) 0 with hs | hs
    · exact (mem_laurent_iff_of_nonpos hq h hmj (hS j hj) (hS m hm) hs hx (hxS j hj)).1 (hxS m hm)
    · refine (mem_laurent_iff_of_nonpos hq (h.mutation hq (hS j hj)) hmj (hS' j hj) (hS' m hm) ?_
        (hxS j hj) (hpair.symm ▸ hx)).2 ?_
      · rw [CoordinateSeed.mutateExchange, if_pos (Or.inl rfl)]
        exact neg_nonpos.2 hs
      · show x ∈ laurent k (coordinatesAlong _ (CoordinateSeed.mutateExchange
          (CoordinateSeed.mutateExchange ε j) j) (coordinatesAlong _ _ _ [j]) [m])
        rw [hpair, mutateExchange_pair]
        exact hxS m hm

end FurtherNotions.ClusterLaurent
