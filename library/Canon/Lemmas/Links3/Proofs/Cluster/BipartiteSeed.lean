/-
Two versions of the notions for bipartite seeds.
-/
import Canon.Lemmas.Cluster.Bipartite.ExpansionStep
import Canon.Lemmas.Cluster.Bipartite.GeneratingSubring
import Canon.Published3.Cluster.BipartiteSeed

/-!
# Bipartite seeds

Some proofs work with a block of a larger exchange matrix: a finite set `J` of exchangeable labels
with signs `ε`, such that the neighbours in `J` of each label `k` occur with positive exponent in
the product `Cluster.bipartiteVar ε S k = ∏ X l ^ (ε k * B l k)`.

* This product is the official monomial `Published3.Cluster.yHat` or its inverse, according to the
  sign.
* Such a block is a skew-symmetric submatrix that is officially bipartite, for the opposite signs,
  together with the absolute values of its entries.
* The variable `Cluster.neighbourVariable` of a neighbouring cluster counts each neighbour once.  It
  is the official one for the matrices of simply laced diagrams, and for no others.
-/

namespace Published3.Links.BipartiteSeed

variable {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)}

/-- **The signed product is the power of the official monomial `ŷ` with the sign as exponent.** -/
theorem bipartiteVar_eq (ε : ex → ℤ) (S : (Fin m → F) × Matrix (Fin m) ex ℤ) (k : ex) :
    _root_.Cluster.bipartiteVar ε S k = Cluster.yHat S.1 S.2 k ^ ε k := by
  rw [_root_.Cluster.bipartiteVar, Cluster.yHat, ← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun l _ => by rw [mul_comm, zpow_mul]

/-- **A bipartite block is an official bipartite matrix.** -/
theorem isBipartiteBlock_iff (a : ex → ex → ℕ) (J : Finset ex) (ε : ex → ℤ)
    (B : Matrix (Fin m) ex ℤ) :
    _root_.Cluster.IsBipartiteBlock a J ε B ↔ ∃ e : J → ℤˣ, (∀ k : J, ε k = -(e k : ℤ)) ∧
      (∀ k l : J, B (l : ex) k = -B (k : ex) l) ∧
      Cluster.IsBipartite (B.submatrix (fun l : J => ((l : ex) : Fin m)) fun k : J => (k : ex)) e ∧
      ∀ k l : J, a l k = (B (l : ex) k).natAbs := by
  constructor
  · intro h
    have hs (k : J) : ε k = 1 ∨ ε k = -1 := h.sign k k.2
    have hB (k l : J) : B (l : ex) k = ε k * a l k := h.apply_eq k.2 l.2
    have ho (k l : J) (h0 : a l k ≠ 0) : ε l = -ε k := h.opposite k k.2 l l.2 h0
    refine ⟨fun k => if ε k = 1 then -1 else 1, fun k => ?_, fun k l => ?_, fun l k hlk => ?_,
      fun k l => ?_⟩
    · rcases hs k with hk | hk <;> simp [hk]
    · rw [hB, hB, h.symm l l.2 k k.2]
      by_cases h0 : a l k = 0
      · simp [h0]
      · rw [ho k l h0, neg_mul, neg_neg]
    · rw [Matrix.submatrix_apply, hB] at hlk
      have h0 : a l k ≠ 0 := fun h0 => by simp [h0] at hlk
      have hk : ε k = 1 := (hs k).resolve_right fun hk => by
        rw [hk] at hlk
        omega
      simp [hk, ho k l h0]
    · rw [hB]
      rcases hs k with hk | hk <;> simp [hk]
  · rintro ⟨e, he, hB, h, ha⟩
    have key (k l : J) : (0 < B (l : ex) k ∧ ε k = 1 ∧ ε l = -1) ∨
        (B (l : ex) k < 0 ∧ ε k = -1 ∧ ε l = 1) ∨ B (l : ex) k = 0 := by
      rcases lt_trichotomy (B (l : ex) k) 0 with h0 | h0 | h0
      · have h1 := h k l (by rw [Matrix.submatrix_apply, hB]; omega)
        exact .inr (.inl ⟨h0, by simp [he, h1], by simp [he, h1]⟩)
      · exact .inr (.inr h0)
      · have h1 := h l k h0
        exact .inl ⟨h0, by simp [he, h1], by simp [he, h1]⟩
    refine ⟨fun k hk => ?_, fun k hk l hl => ?_, fun k hk l hl => ?_, fun k hk l hl h0 => ?_⟩
    · rw [he ⟨k, hk⟩]
      rcases Int.units_eq_one_or (e ⟨k, hk⟩) with h1 | h1 <;> simp [h1]
    · have h1 := ha ⟨k, hk⟩ ⟨l, hl⟩
      have h2 := key ⟨k, hk⟩ ⟨l, hl⟩
      dsimp only at h1 h2
      rcases h2 with ⟨h0, h2, -⟩ | ⟨h0, h2, -⟩ | h0
      · rw [h1, h2]; omega
      · rw [h1, h2]; omega
      · rw [h1, h0]; simp
    · have h1 := ha ⟨k, hk⟩ ⟨l, hl⟩
      have h2 := ha ⟨l, hl⟩ ⟨k, hk⟩
      have h3 := hB ⟨k, hk⟩ ⟨l, hl⟩
      dsimp only at h1 h2 h3
      omega
    · have h1 := ha ⟨k, hk⟩ ⟨l, hl⟩
      have h2 := key ⟨k, hk⟩ ⟨l, hl⟩
      dsimp only at h1 h2
      omega

open _root_.Cluster MvPolynomial in
/-- A monomial in the cluster is only `1` when all exponents are zero. -/
theorem eq_zero_of_prod_zpow_eq_one {n : ℕ} {e : Fin n → ℤ}
    (h : ∏ j, indeterminates (Fin.castAdd n j) ^ e j = 1) : e = 0 := by
  have h1 : ∏ j, (X (Fin.castAdd n j) : MvPolynomial (Fin (n + n)) ℚ) ^ (e j).toNat =
      ∏ j, X (Fin.castAdd n j) ^ (-e j).toNat := by
    refine IsFractionRing.injective _ (DoubledField n) ?_
    simp only [map_prod, map_pow]
    change ∏ j, indeterminates (Fin.castAdd n j) ^ (e j).toNat =
      ∏ j, indeterminates (Fin.castAdd n j) ^ (-e j).toNat
    rw [← div_eq_one_iff_eq (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _
      (indeterminates_ne_zero _)), ← Finset.prod_div_distrib, ← h]
    refine Finset.prod_congr rfl fun j _ => ?_
    conv_rhs => rw [← Int.toNat_sub_toNat_neg (e j), zpow_sub₀ (indeterminates_ne_zero _),
      zpow_natCast, zpow_natCast]
  funext i
  have h2 := congrArg (eval fun u => if u = Fin.castAdd n i then (2 : ℚ) else 1) h1
  simp only [map_prod, map_pow, eval_X, Fin.castAdd_inj, ite_pow, one_pow, Finset.prod_ite_eq',
    Finset.mem_univ, if_true] at h2
  have h3 := pow_right_injective₀ (two_pos (α := ℚ)) (by norm_num) h2
  simp only [Pi.zero_apply]
  omega

open _root_.Cluster in
/-- **The variables of the neighbouring clusters agree exactly when the matrix has the entry `-1` in
the row of the vertex at each neighbour and `0` at the other vertices**, as the Cartan matrix of a
simply laced diagram has. -/
theorem neighbourVariable_eq_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    neighbourVariable A k = Cluster.adjacentVariable A
      (fun i => indeterminates (Fin.castAdd n i)) (fun i => indeterminates (Fin.natAdd n i)) k ↔
    0 ≤ A k k ∧ ∀ j ≠ k, A k j = if A j k < 0 then -1 else 0 := by
  let c (j : Fin n) : ℤ := if A j k < 0 then 1 else 0
  let d (j : Fin n) : ℤ := if j = k then 0 else -A k j
  have hc : ∏ j ∈ neighbourVertices A k, indeterminates (Fin.castAdd n j) =
      ∏ j, indeterminates (Fin.castAdd n j) ^ c j := by
    rw [neighbourVertices, Finset.prod_filter]
    exact Finset.prod_congr rfl fun j _ => by simp only [c]; split_ifs <;> simp
  have hd : ∏ j ∈ Finset.univ.erase k, indeterminates (Fin.castAdd n j) ^ (-A k j) =
      ∏ j, indeterminates (Fin.castAdd n j) ^ d j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [d, if_true, zpow_zero, one_mul]
    exact Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
  rw [neighbourVariable, Cluster.adjacentVariable, div_left_inj' (indeterminates_ne_zero _),
    add_right_inj, hc, hd]
  constructor
  · intro h
    have h0 : c - d = 0 := eq_zero_of_prod_zpow_eq_one <| by
      simp only [Pi.sub_apply, zpow_sub₀ (indeterminates_ne_zero _), Finset.prod_div_distrib]
      rw [h, div_self (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _
        (indeterminates_ne_zero _))]
    refine ⟨?_, fun j hj => ?_⟩
    · have := congrFun h0 k
      simpa [c, d] using this
    · have := congrFun h0 j
      simp only [c, d, Pi.sub_apply, if_neg hj, Pi.zero_apply] at this
      split_ifs at this ⊢ <;> omega
  · rintro ⟨h0, h⟩
    refine Finset.prod_congr rfl fun j _ => congrArg _ ?_
    obtain rfl | hj := eq_or_ne j k
    · simp [c, d, h0]
    · simp only [c, d, if_neg hj, h j hj]
      split_ifs <;> rfl

end Published3.Links.BipartiteSeed
