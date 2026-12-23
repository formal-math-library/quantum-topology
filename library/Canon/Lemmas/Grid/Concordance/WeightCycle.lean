/-
The cycles of the grid complex behind the weight families of knots.
-/
import Canon.Lemmas.Grid.Concordance.TopCycle
import Canon.Lemmas.Grid.Concordance.WeightFamily
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Weight cycles

A weight cycle of a grid diagram with a marked column `μ` is a cycle `z` of `C⁻(G)` homologous to
`U_μ ^ p` times the generator of the homology, each of whose monomials `U ^ a x` satisfies
`A(x) - |a| + a μ ≤ K + j (a μ)`.  In `CFK^∞` it is a cycle `U ^ (-p) z` in the class of the
generator, with `i = p - a μ`, so such conditions describe its classes in the regions of the
plane of `i` and `j`; among them are the regions `(t/2) j + (1 - t/2) i ≤ s` that define `Υ`.
For a knot a weight cycle of level `K` is the same as a weight family of level `K + 1`.

## Main definitions

* `Grid.Diagram.HasWeightCycle`: some weight cycle of a level exists.
* `Grid.levelOffset t s p`: the offsets of the region of weight at most `s` for the parameter `t`.
* `Grid.Diagram.HasLevelClass G μ t s`: the class of the generator is found in that region.

## Main results

* `Grid.Diagram.HasWeightFamily.hasWeightCycle`, `Grid.Diagram.HasWeightCycle.hasWeightFamily`:
  the two notions agree for knots.
* `Grid.Diagram.hasLevelClass_iff`: the level classes are weight cycles.
* `Grid.Diagram.unknotTwo_hasLevelClass_iff`: on the unknot they are found exactly for `0 ≤ s`.
-/

open Finset MvPolynomial

namespace Grid

namespace Diagram

variable {n : ℕ} {G : Diagram n} {μ : Fin n} {p : ℕ} {j : ℕ → ℤ} {K : ℤ}

/-- The diagram has a cycle homologous to `U_μ ^ p` times a top cycle, with the monomials in the
levels `K + j (a μ) - a μ`. -/
def HasWeightCycle (G : Diagram n) (μ : Fin n) (p : ℕ) (j : ℕ → ℤ) (K : ℤ) : Prop :=
  ∃ z₀ b, G.differential (ZMod 2) (fun _ => 1) z₀ = 0 ∧ z₀ ∈ G.maslovPiece (ZMod 2) 0 ∧
    G.topCoeff z₀ = 1 ∧ b ∈ G.maslovPiece (ZMod 2) (1 - 2 * (p : ℤ)) ∧
    ∀ x, ∀ a ∈ ((((MvPolynomial.X μ : MvPolynomial (Fin n) (ZMod 2)) ^ p • z₀ +
        G.differential (ZMod 2) (fun _ => 1) b) x).support),
      G.totalAlexander x - ∑ i, (a i : ℤ) + (a μ : ℤ) ≤ K + j (a μ)

/-- Offsets that increase grow at least as fast as the argument. -/
private theorem add_le_offset (hj : ∀ k, j k + 1 ≤ j (k + 1)) (k e : ℕ) :
    j k + e ≤ j (k + e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have := hj (k + e)
    rw [← add_assoc k e 1]
    push_cast
    omega

/-- A sum of a sequence times the powers of a variable, of the defects. -/
private theorem differential_sum_pow (μ : Fin 1 → Fin n)
    (h : ℕ → Finset (Fin 1) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) (N : ℕ) :
    ∑ k ∈ range (N + 1), (MvPolynomial.X (μ 0) : MvPolynomial (Fin n) (ZMod 2)) ^ k •
        G.seqDiff μ h k {0} =
      G.differential (ZMod 2) (fun _ => 1) (∑ k ∈ range (N + 1),
          (MvPolynomial.X (μ 0) : MvPolynomial (Fin n) (ZMod 2)) ^ k • h k {0}) +
        (MvPolynomial.X (μ 0) : MvPolynomial (Fin n) (ZMod 2)) ^ (N + 1) • h N ∅ := by
  induction N with
  | zero => simp [seqDiff, familyDiff, familySum, prevFamily]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (N + 1), map_add, map_smul]
    simp only [seqDiff, familyDiff, familySum, prevFamily, Finset.sum_singleton,
      Finset.erase_singleton, smul_add, smul_smul, ← pow_succ]
    linear_combination (norm := abel)
      chain_add_self ((MvPolynomial.X (μ 0) : MvPolynomial (Fin n) (ZMod 2)) ^ (N + 1) • h N ∅)

/-- **A weight family of a knot of level `K + 1` gives a weight cycle of level `K`.** -/
theorem HasWeightFamily.hasWeightCycle {μ : Fin 1 → Fin n} {cl : Fin 1 → ℕ} {L : ℤ}
    (hj : ∀ k, j k + 1 ≤ j (k + 1)) (h : G.HasWeightFamily μ cl p j L) :
    G.HasWeightCycle (μ 0) p j (L - 1) := by
  classical
  obtain ⟨L₀, v, g, hv, hg, hl⟩ := h
  have hc : (numClusters cl : ℤ) = 1 := by simp [numClusters]
  set U : MvPolynomial (Fin n) (ZMod 2) := MvPolynomial.X (μ 0)
  set N₀ : ℕ := (∑ x, |G.maslov x|).toNat + p + 1 with hN₀
  set N : ℕ := p + N₀ with hN
  obtain ⟨hd₀, hd₁, hd₂⟩ := hv.sum_isTopCycle (N := N₀) (by omega)
  have hgN : g N ∅ = 0 := by
    refine G.eq_zero_of_mem_maslovPiece (hg N ∅) ?_
    rw [hc, hN, hN₀]
    push_cast [Finset.card_empty]
    omega
  have hshift : ∑ k ∈ range (N + 1), U ^ k • shiftSeq p v k {0} =
      U ^ p • ∑ k ∈ range (N₀ + 1), U ^ k • v k {0} := by
    rw [hN, show p + N₀ + 1 = p + (N₀ + 1) from add_assoc p N₀ 1, Finset.sum_range_add,
      Finset.sum_eq_zero fun k hk => by
        rw [shiftSeq, if_neg (by rw [Finset.mem_range] at hk; omega), Pi.zero_apply, smul_zero],
      zero_add, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [shiftSeq, if_pos (Nat.le_add_right p k), Nat.add_sub_cancel_left, smul_smul, ← pow_add]
  refine ⟨∑ k ∈ range (N₀ + 1), U ^ k • v k {0}, ∑ k ∈ range (N + 1), U ^ k • g k {0}, hd₀, hd₁,
    hd₂, Submodule.sum_mem _ fun k _ => ?_, fun x a ha => ?_⟩
  · convert (X_pow_smul_mem (μ 0) k (G.mem_totalLevel_sum_abs _) (hg k {0})).2 using 2
    rw [hc, Finset.card_singleton]
    push_cast
    ring
  · have hsum : U ^ p • ∑ k ∈ range (N₀ + 1), U ^ k • v k {0} +
        G.differential (ZMod 2) (fun _ => 1) (∑ k ∈ range (N + 1), U ^ k • g k {0}) =
        ∑ k ∈ range (N + 1), U ^ k • (shiftSeq p v k {0} + G.seqDiff μ g k {0}) := by
      simp only [smul_add, Finset.sum_add_distrib, hshift]
      rw [differential_sum_pow, hgN, smul_zero, add_zero]
    rw [hsum, Finsupp.finsetSum_apply] at ha
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (support_sum ha)
    simp only [U, Finsupp.smul_apply, smul_eq_mul, X_pow_eq_monomial] at hk
    obtain ⟨a', ha', rfl⟩ : ∃ a' ∈ ((shiftSeq p v k {0} + G.seqDiff μ g k {0}) x).support,
        Finsupp.single (μ 0) k + a' = a := by
      obtain ⟨b, hb, c, hc', rfl⟩ := Finset.mem_add.1 (support_mul _ _ hk)
      rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      exact ⟨c, hc', hb ▸ rfl⟩
    have h1 := G.mem_totalLevel_iff.1 (hl k {0}) x a' ha'
    have h2 := add_le_offset hj k (a' (μ 0))
    simp only [Finset.card_singleton, Nat.cast_one] at h1
    simp only [Finsupp.add_apply, Finsupp.single_apply, Nat.cast_add, Finset.sum_add_distrib,
      Nat.cast_ite, Nat.cast_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    omega

/-- The quotient of a chain by a power of a variable. -/
noncomputable def divPow (μ : Fin n) (k : ℕ)
    (z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2) :=
  z.mapRange (fun q => q.divMonomial (Finsupp.single μ k)) (zero_divMonomial _)

/-- The coefficients of the quotient. -/
theorem coeff_divPow (μ : Fin n) (k : ℕ)
    (z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) (x : Equiv.Perm (Fin n))
    (a : Fin n →₀ ℕ) : coeff a (divPow μ k z x) = coeff (Finsupp.single μ k + a) (z x) := by
  rw [divPow, Finsupp.mapRange_apply, coeff_divMonomial]

/-- The part of a chain with the `k`-th power of a variable has the monomials without it. -/
theorem support_part {k : ℕ} {z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    {x : Equiv.Perm (Fin n)} {a : Fin n →₀ ℕ}
    (ha : a ∈ ((divPow μ k z +
      (MvPolynomial.X μ : MvPolynomial (Fin n) (ZMod 2)) • divPow μ (k + 1) z) x).support) :
    a μ = 0 ∧ Finsupp.single μ k + a ∈ (z x).support := by
  classical
  rw [mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, coeff_add,
    coeff_divPow, coeff_X_mul'] at ha
  by_cases h : a μ = 0
  · rw [if_neg (by simpa using h), add_zero] at ha
    exact ⟨h, mem_support_iff.2 ha⟩
  · rw [if_pos (by simpa using h), coeff_divPow,
      show Finsupp.single μ (k + 1) + (a - Finsupp.single μ 1) = Finsupp.single μ k + a from
        Finsupp.ext fun i => by
          rcases eq_or_ne i μ with rfl | hi
          · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp [Finsupp.single_eq_of_ne hi],
      CharTwo.add_self_eq_zero] at ha
    exact absurd rfl ha

/-- A level may be checked after multiplication by a variable. -/
private theorem mem_totalLevel_of_X_smul {L : ℤ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (h : (MvPolynomial.X μ : MvPolynomial (Fin n) (ZMod 2)) • c ∈ G.totalLevel (L - 1)) :
    c ∈ G.totalLevel L := by
  refine G.mem_totalLevel_iff.2 fun x a ha => ?_
  have h1 := G.mem_totalLevel_iff.1 h x (Finsupp.single μ 1 + a) (by
    rw [Finsupp.smul_apply, smul_eq_mul, mem_support_iff, coeff_X_mul]
    exact mem_support_iff.1 ha)
  simp only [Finsupp.add_apply, Finsupp.single_apply, Nat.cast_add, Finset.sum_add_distrib,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
  omega

/-- The quotient by the power zero. -/
theorem divPow_zero (μ : Fin n) (z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    divPow μ 0 z = z :=
  Finsupp.ext fun x => MvPolynomial.ext _ _ fun a => by
    rw [coeff_divPow, Finsupp.single_zero, zero_add]

/-- The part with the `k`-th power of a variable of a chain in the levels `K + j (a μ) - a μ`. -/
theorem part_mem_totalLevel {z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hz : ∀ x, ∀ a ∈ (z x).support,
      G.totalAlexander x - ∑ i, (a i : ℤ) + (a μ : ℤ) ≤ K + j (a μ)) (k : ℕ) :
    divPow μ k z + (MvPolynomial.X μ : MvPolynomial (Fin n) (ZMod 2)) • divPow μ (k + 1) z ∈
      G.totalLevel (K + j k) := by
  refine G.mem_totalLevel_iff.2 fun x a ha => ?_
  obtain ⟨h0, h1⟩ := support_part ha
  have h2 := hz x _ h1
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, h0, add_zero] at h2
  simp only [Finsupp.single_apply, Nat.cast_add, Finset.sum_add_distrib, Nat.cast_ite,
    Nat.cast_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h2
  omega

/-- The boundaries of the quotients of a cycle in the levels `K + j (a μ) - a μ`. -/
theorem differential_divPow_mem_totalLevel (hj : ∀ k, j k + 1 ≤ j (k + 1))
    {z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hz : ∀ x, ∀ a ∈ (z x).support,
      G.totalAlexander x - ∑ i, (a i : ℤ) + (a μ : ℤ) ≤ K + j (a μ))
    (hdz : G.differential (ZMod 2) (fun _ => 1) z = 0) (k : ℕ) :
    G.differential (ZMod 2) (fun _ => 1) (divPow μ (k + 1) z) ∈ G.totalLevel (K + 1 + j k) := by
  have hstep : ∀ k, G.differential (ZMod 2) (fun _ => 1) (divPow μ k z) ∈ G.totalLevel (K + j k) →
      G.differential (ZMod 2) (fun _ => 1) (divPow μ (k + 1) z) ∈ G.totalLevel (K + 1 + j k) :=
    fun k hk => by
      refine mem_totalLevel_of_X_smul (μ := μ) ?_
      rw [show K + 1 + j k - 1 = K + j k by ring, ← map_smul]
      convert sub_mem (G.differential_mem_totalLevel (part_mem_totalLevel hz k)) hk using 1
      rw [map_add, add_sub_cancel_left]
  induction k with
  | zero =>
    refine hstep 0 ?_
    rw [divPow_zero, hdz]
    exact zero_mem _
  | succ k ih =>
    refine hstep (k + 1) (G.mem_totalLevel_iff.2 fun x a ha =>
      (G.mem_totalLevel_iff.1 ih x a ha).trans ?_)
    have := hj k
    omega

/-- The quotients of a homogeneous chain are homogeneous. -/
theorem divPow_mem_maslovPiece {e : ℤ} {z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hz : z ∈ G.maslovPiece (ZMod 2) e) (k : ℕ) :
    divPow μ k z ∈ G.maslovPiece (ZMod 2) (e + 2 * k) := by
  refine G.mem_maslovPiece_iff.2 fun x a ha => ?_
  have h1 := G.mem_maslovPiece_iff.1 hz x (Finsupp.single μ k + a) (by
    rw [mem_support_iff, ← coeff_divPow]
    exact mem_support_iff.1 ha)
  simp only [Finsupp.add_apply, Finsupp.single_apply, Nat.cast_add, Finset.sum_add_distrib,
    Nat.cast_ite, Nat.cast_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
  omega

/-- The powers of `U` below `p` times a cycle, added to the quotients of `U ^ p z₀ + e`, have the
shifted sequence and the parts as defects: the identity of the members. -/
private theorem parts_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (h2 : ∀ x : M, x + x = 0) (u : R) (D : ℕ → M) (z₀ e : M) (p k : ℕ)
    (hD : D 0 = u ^ p • z₀ + e) :
    (if k = p then z₀ else 0) + ((if k = 0 then e else 0) +
        (u • (D (k + 1) + if k < p then u ^ (p - 1 - k) • z₀ else 0) +
          prevFamily (fun i => D (i + 1) + if i < p then u ^ (p - 1 - i) • z₀ else 0) k)) =
      D k + u • D (k + 1) := by
  rcases k with - | k
  · simp only [prevFamily, add_zero, smul_add]
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [if_pos rfl, if_neg (lt_irrefl 0), smul_zero, hD, pow_zero, one_smul]
      ac_rfl
    · rw [if_neg (by omega : ¬ (0 = p)), if_pos hp, smul_smul, ← pow_succ',
        show p - 1 - 0 + 1 = p by omega, hD]
      ac_rfl
  · simp only [prevFamily, Nat.succ_ne_zero, if_false, zero_add, smul_add]
    rcases lt_trichotomy (k + 1) p with hk | hk | hk
    · rw [if_neg hk.ne, if_pos hk, if_pos (by omega : k < p), smul_smul, ← pow_succ',
        show p - 1 - (k + 1) + 1 = p - 1 - k by omega]
      linear_combination (norm := abel_nf) h2 (u ^ (p - 1 - k) • z₀)
    · rw [if_pos hk, if_neg hk.not_lt, if_pos (by omega : k < p), smul_zero,
        show p - 1 - k = 0 by omega, pow_zero, one_smul]
      linear_combination (norm := abel_nf) h2 z₀
    · rw [if_neg hk.ne', if_neg hk.asymm, if_neg (by omega : ¬ k < p), smul_zero]
      abel_nf

/-- **A weight cycle of level `K` gives a weight family of level `K + 1`.** -/
theorem HasWeightCycle.hasWeightFamily (hj : ∀ k, j k + 1 ≤ j (k + 1))
    (h : G.HasWeightCycle μ p j K) (cl : Fin 1 → ℕ) :
    G.HasWeightFamily (fun _ => μ) cl p j (K + 1) := by
  classical
  obtain ⟨z₀, b, hd₀, hM₀, ht₀, hbM, hz⟩ := h
  have hT : ∀ T : Finset (Fin 1), T = ∅ ∨ T = {0} := fun T => by
    rcases T.eq_empty_or_nonempty with h | ⟨t, ht⟩
    · exact Or.inl h
    · exact Or.inr (Finset.eq_singleton_iff_unique_mem.2
        ⟨Subsingleton.elim t 0 ▸ ht, fun u _ => Subsingleton.elim u 0⟩)
  have hne : (∅ : Finset (Fin 1)) ≠ {0} := (Finset.singleton_ne_empty 0).symm
  have hc : (numClusters cl : ℤ) = 1 := by simp [numClusters]
  set U : MvPolynomial (Fin n) (ZMod 2) := MvPolynomial.X μ
  set d := G.differential (ZMod 2) fun _ => 1
  set z := U ^ p • z₀ + d b with hzdef
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℤ, z₀ ∈ G.totalLevel L₀ := ⟨_, G.mem_totalLevel_sum_abs z₀⟩
  obtain ⟨v, hv, hv0, hv1⟩ := exists_isMinusFamily_of_cycle hL₀ hM₀ hd₀ ht₀ (fun _ => μ) cl
  -- the sequence: the quotients of `z`, the powers below `p` of the generator, and `b`
  let q : ℕ → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2) := fun k =>
    divPow μ (k + 1) z + if k < p then U ^ (p - 1 - k) • z₀ else 0
  let g : ℕ → Finset (Fin 1) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2) :=
    fun k T => if T = {0} then (if k = 0 then b else 0) else q k
  have hg0 : ∀ k, g k ∅ = q k := fun k => if_neg hne
  have hg1 : ∀ k, g k {0} = if k = 0 then b else 0 := fun k => if_pos rfl
  -- the members at `{0}` are the parts of `z`
  have hone : ∀ k, shiftSeq p v k {0} + G.seqDiff (fun _ => μ) g k {0} =
      divPow μ k z + U • divPow μ (k + 1) z := by
    intro k
    have hs : shiftSeq p v k {0} = if k = p then z₀ else 0 := by
      rcases lt_trichotomy k p with hk | rfl | hk
      · rw [shiftSeq, if_neg (by omega), if_neg (by omega), Pi.zero_apply]
      · rw [shiftSeq, if_pos le_rfl, if_pos rfl, Nat.sub_self, hv0]
      · rw [shiftSeq, if_pos (by omega), if_neg (by omega), hv1 _ _ (Or.inl (by omega))]
    have hg1' : G.differential (ZMod 2) (fun _ => 1) (g k {0}) = if k = 0 then d b else 0 := by
      rw [hg1, apply_ite (G.differential (ZMod 2) fun _ => 1), map_zero]
    have hq : prevFamily g k ∅ = prevFamily q k := by
      rcases k with - | k
      · rfl
      · exact hg0 k
    rw [hs, seqDiff, familyDiff, familySum, Finset.sum_singleton, Finset.erase_singleton, hg1',
      hg0, hq]
    exact parts_eq chain_add_self U (fun i => divPow μ i z) z₀ (d b) p k (divPow_zero μ z)
  -- the boundaries of the quotients
  have hdz : d z = 0 := by
    rw [hzdef, map_add, map_smul, hd₀, smul_zero, zero_add]
    exact G.differential_differential_two b
  have hzM : z ∈ G.maslovPiece (ZMod 2) (-2 * (p : ℤ)) := by
    refine add_mem ?_ ?_
    · convert (X_pow_smul_mem μ p hL₀ hM₀).2 using 2
      ring
    · convert G.differential_mem_maslovPiece (ZMod 2) (fun _ => 1) hbM using 2
      ring
  refine ⟨L₀ + 1, v, g, hv, fun k T => ?_, fun k T => ?_⟩ <;> rcases hT T with rfl | rfl
  · rw [hg0, hc, Finset.card_empty, show (1 : ℤ) + (2 * ((k : ℤ) - p) + 1) - (0 : ℕ) =
      2 * ((k : ℤ) + 1 - p) by push_cast; ring]
    refine add_mem ?_ ?_
    · convert divPow_mem_maslovPiece hzM (k + 1) using 2
      push_cast
      ring
    · split_ifs with hk
      · convert (X_pow_smul_mem μ (p - 1 - k) hL₀ hM₀).2 using 2
        omega
      · exact zero_mem _
  · rw [hg1, hc, Finset.card_singleton]
    split_ifs with hk
    · subst hk
      convert hbM using 2
      push_cast
      ring
    · exact zero_mem _
  · have hs : shiftSeq p v k ∅ = 0 := by
      unfold shiftSeq
      split_ifs
      · exact hv1 _ _ (Or.inr hne)
      · rfl
    rw [hs, zero_add, seqDiff, familyDiff, familySum, Finset.sum_empty, add_zero,
      Finset.card_empty, hg0, map_add, show (K + 1 + j k - (0 : ℕ) : ℤ) = K + 1 + j k by simp]
    refine add_mem (differential_divPow_mem_totalLevel hj hz hdz k) ?_
    split_ifs with hk
    · rw [map_smul, hd₀, smul_zero]
      exact zero_mem _
    · rw [map_zero]
      exact zero_mem _
  · rw [hone, Finset.card_singleton, show (K + 1 + j k - (1 : ℕ) : ℤ) = K + j k by
      push_cast; ring]
    exact part_mem_totalLevel hz k

end Diagram

/-- The offsets of the region of weight at most `s` for the parameter `t` and the shift `p`. -/
noncomputable def levelOffset (t s : ℝ) (p k : ℕ) : ℤ :=
  ⌊2 * (s + k - p) / t⌋

/-- For `0 < t ≤ 2` the offsets increase. -/
theorem levelOffset_add_one_le {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) (s : ℝ) (p k : ℕ) :
    levelOffset t s p k + 1 ≤ levelOffset t s p (k + 1) := by
  rw [levelOffset, levelOffset, ← Int.floor_add_one]
  refine Int.floor_le_floor ?_
  rw [div_add_one ht.ne', div_le_div_iff_of_pos_right ht]
  push_cast
  linarith

/-- A shift of the level by `K` raises `s` by `(t / 2) K`. -/
theorem levelOffset_add {t : ℝ} (ht : 0 < t) (s : ℝ) (p k : ℕ) (K : ℤ) :
    levelOffset t (s + t / 2 * K) p k = K + levelOffset t s p k := by
  rw [levelOffset, levelOffset, add_comm K, ← Int.floor_add_intCast]
  refine congrArg _ ?_
  field_simp
  ring

namespace Diagram

variable {n : ℕ} {G : Diagram n} {μ : Fin n}

/-- The class of the generator of the homology of `CFK^∞` is found in the region
`(t / 2) j + (1 - t / 2) i ≤ s`: by a cycle `U_μ ^ p z₀ + ∂ b` divided by `U_μ ^ p`, where a
monomial `U ^ a x` has `i = p - a μ` and `j = A(x) - |a| + p`. -/
def HasLevelClass (G : Diagram n) (μ : Fin n) (t s : ℝ) : Prop :=
  ∃ (p : ℕ) (z₀ b : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)),
    G.differential (ZMod 2) (fun _ => 1) z₀ = 0 ∧ z₀ ∈ G.maslovPiece (ZMod 2) 0 ∧
    G.topCoeff z₀ = 1 ∧ b ∈ G.maslovPiece (ZMod 2) (1 - 2 * (p : ℤ)) ∧
    ∀ x, ∀ a ∈ ((((MvPolynomial.X μ : MvPolynomial (Fin n) (ZMod 2)) ^ p • z₀ +
        G.differential (ZMod 2) (fun _ => 1) b) x).support),
      t / 2 * ((G.totalAlexander x - ∑ i, (a i : ℤ) + p : ℤ) : ℝ) +
        (1 - t / 2) * ((p : ℝ) - a μ) ≤ s

/-- **Level classes are weight cycles.** -/
theorem hasLevelClass_iff {t : ℝ} (ht : 0 < t) (s : ℝ) (K : ℤ) :
    G.HasLevelClass μ t (s + t / 2 * K) ↔
      ∃ p, G.HasWeightCycle μ p (levelOffset t s p) K := by
  refine exists_congr fun p => exists_congr fun z₀ => exists_congr fun b =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall₃_congr fun x a _ => ?_
  rw [← levelOffset_add ht, levelOffset, Int.le_floor, le_div_iff₀ ht]
  push_cast
  constructor <;> intro h <;> linarith

/-- The level may be raised. -/
theorem HasLevelClass.mono {t s s' : ℝ} (h : G.HasLevelClass μ t s) (hs : s ≤ s') :
    G.HasLevelClass μ t s' := by
  obtain ⟨p, z₀, b, h1, h2, h3, h4, h5⟩ := h
  exact ⟨p, z₀, b, h1, h2, h3, h4, fun x a ha => (h5 x a ha).trans hs⟩

/-- **On the diagram of size two of the unknot the classes are found exactly for `0 ≤ s`.** -/
theorem unknotTwo_hasLevelClass_iff (μ : Fin 2) {t s : ℝ} (ht : t ≤ 2) :
    unknotTwo.HasLevelClass μ t s ↔ 0 ≤ s := by
  have htop : unknotTwo.topState = Equiv.swap 0 1 := by decide
  refine ⟨?_, fun hs => ?_⟩
  · rintro ⟨p, z₀, b, -, hM, h1, hbM, h⟩
    set w := (MvPolynomial.X μ : MvPolynomial (Fin 2) (ZMod 2)) ^ p • z₀ +
      unknotTwo.differential (ZMod 2) (fun _ => 1) b
    have hA : unknotTwo.totalAlexander (Equiv.swap 0 1) = 0 := unknotTwo_totalAlexander_swap
    have hM0 : unknotTwo.maslov (Equiv.swap 0 1) = 0 :=
      htop ▸ maslov_topState (m := 1) unknotTwo
    -- at `U = 1` the coefficient of the top state is one
    have hev : eval (fun _ => (1 : ZMod 2)) (w (Equiv.swap 0 1)) = 1 := by
      have hc : z₀ (Equiv.swap 0 1) = 1 := by
        refine MvPolynomial.ext _ _ fun a => ?_
        by_cases ha : a = 0
        · subst ha
          rw [coeff_zero_one, ← htop]
          exact h1
        · rw [coeff_one, if_neg (Ne.symm ha)]
          by_contra hne
          have h2 := unknotTwo.mem_maslovPiece_iff.1 hM (Equiv.swap 0 1) a
            (mem_support_iff.2 hne)
          rw [hM0, Fin.sum_univ_two] at h2
          refine ha (Finsupp.ext fun i => ?_)
          fin_cases i <;> simp <;> omega
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hc, mul_one,
        unknotTwo_differential_apply_swap, map_add, map_mul, map_add, map_pow, eval_X, eval_X,
        eval_X, one_pow, CharTwo.add_self_eq_zero, zero_mul, add_zero]
    obtain ⟨a, ha⟩ : (w (Equiv.swap 0 1)).support.Nonempty := by
      rw [MvPolynomial.support_nonempty]
      intro h0
      rw [h0, map_zero] at hev
      exact zero_ne_one hev
    have hwM : w ∈ unknotTwo.maslovPiece (ZMod 2) (-2 * (p : ℤ)) := by
      refine add_mem ?_ ?_
      · convert (X_pow_smul_mem μ p (unknotTwo.mem_totalLevel_sum_abs z₀) hM).2 using 2
        ring
      · convert unknotTwo.differential_mem_maslovPiece (ZMod 2) (fun _ => 1) hbM using 2
        ring
    have h2 := unknotTwo.mem_maslovPiece_iff.1 hwM _ a ha
    have h3 := h _ a ha
    have h4 : (a μ : ℤ) ≤ ∑ i, (a i : ℤ) :=
      Finset.single_le_sum (fun i _ => Int.natCast_nonneg (a i)) (Finset.mem_univ μ)
    have h5 : (a μ : ℤ) ≤ p := by omega
    have h6 : (0 : ℝ) ≤ (1 - t / 2) * ((p : ℝ) - a μ) :=
      mul_nonneg (by linarith) (sub_nonneg.2 (by exact_mod_cast h5))
    rw [hA, show (0 : ℤ) - ∑ i, (a i : ℤ) + p = 0 by omega] at h3
    push_cast at h3
    linarith
  · refine ⟨0, Finsupp.single (Equiv.swap 0 1) 1, 0, unknotTwo_differential_single_swap 1, ?_, ?_,
      zero_mem _, fun x a ha => ?_⟩
    · exact Submodule.subset_span ⟨Equiv.swap 0 1, 0,
        by simp [← htop, maslov_topState (m := 1) unknotTwo], by simp⟩
    · rw [topCoeff_apply, htop, Finsupp.single_eq_same, map_one]
    · rw [pow_zero, one_smul, map_zero, add_zero, Finsupp.single_apply] at ha
      split_ifs at ha with hx
      · subst hx
        rw [MvPolynomial.support_one, Finset.mem_singleton] at ha
        subst ha
        simpa [unknotTwo_totalAlexander_swap] using hs
      · simp at ha

end Diagram

end Grid
