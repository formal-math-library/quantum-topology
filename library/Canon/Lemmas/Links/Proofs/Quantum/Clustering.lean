import Canon.Lemmas.Quantum.NLTS.BinaryExpansion
import Canon.Published.Quantum.Clustering

/-!
# Clustering of approximate codewords, in two forms

Let `H` be a check matrix whose kernel contains the rows of `H'`. By `Published.Quantum.Clusters` a
vector that violates few checks of `H` is light or heavy modulo the row space of `H'`, and by
`Quantum.NLTS.IsClustering` a light vector has, modulo the same space, at most as many entries as a
multiple of the number of checks that it violates. The first form counts violated checks as a
fraction of all checks, and the second one counts them. The first form is about bits, to which the
second one is restricted here; it makes sense over every semiring.

## Main results

* `Published.Links.Clustering.isClustering_iff`: the two forms agree, for every pair of binary
  matrices, if the first one admits all fractions of violated checks.
* `Published.Links.Clustering.isClustering_and_not_clusters`: they do not for a negative constant.
* `Published.Links.Clustering.isClusteringFamily_iff`: they agree for families of CSS codes with
  about as many checks as qubits, where it matters only that there are constants.
-/

open Matrix Quantum.NLTS Published.Quantum

namespace Published.Links.Clustering

variable {n m m' : ℕ}

/-- The weight of a vector modulo the row space of a matrix is at most `w` exactly when a
combination of the rows can be added to the vector so that its weight is at most `w`. -/
theorem weightModulo_le_iff (H' : Matrix (Fin m') (Fin n) (ZMod 2)) (y : Fin n → ZMod 2) (w : ℝ) :
    (weightModulo (Submodule.span (ZMod 2) (Set.range H'.row)) y : ℝ) ≤ w ↔
      ∃ u : Fin m' → ZMod 2, (hammingNorm (y + u ᵥ* H') : ℝ) ≤ w := by
  rw [← range_vecMulLinear]
  constructor
  · intro h
    obtain ⟨_, ⟨u, rfl⟩, h1⟩ := Nat.sInf_mem
      (Set.Nonempty.image (fun s => hammingNorm (y + s)) ⟨_, LinearMap.mem_range_self
        H'.vecMulLinear 0⟩)
    exact ⟨u, (Nat.cast_le.2 h1.le).trans h⟩
  · rintro ⟨u, hu⟩
    refine le_trans (Nat.cast_le.2 (Nat.sInf_le ?_)) hu
    exact ⟨_, LinearMap.mem_range_self H'.vecMulLinear u, rfl⟩

variable {H : Matrix (Fin m) (Fin n) (ZMod 2)} {H' : Matrix (Fin m') (Fin n) (ZMod 2)}

/-- The weight modulo the row space of `H'` is at most the weight. -/
theorem weightModulo_le (H' : Matrix (Fin m') (Fin n) (ZMod 2)) (y : Fin n → ZMod 2) :
    (weightModulo (Submodule.span (ZMod 2) (Set.range H'.row)) y : ℝ) ≤ hammingNorm y :=
  (weightModulo_le_iff H' y _).2 ⟨0, by rw [zero_vecMul, add_zero]⟩

/-- A vector whose weight modulo the row space of `H'` is at most `b n` satisfies the bound of
`Quantum.NLTS.IsClustering`. -/
theorem weightModulo_le_of_isClustering (hH : H * H'ᵀ = 0) {a b : ℝ} (h : IsClustering H H' a b)
    {y : Fin n → ZMod 2}
    (hy : (weightModulo (Submodule.span (ZMod 2) (Set.range H'.row)) y : ℝ) ≤ b * n) :
    (weightModulo (Submodule.span (ZMod 2) (Set.range H'.row)) y : ℝ) ≤
      a * hammingNorm (H *ᵥ y) := by
  obtain ⟨u, hu⟩ := (weightModulo_le_iff H' y _).1 hy
  obtain ⟨v, hv⟩ := h (y + u ᵥ* H') (by rwa [Fintype.card_fin])
  refine (weightModulo_le_iff H' y _).2 ⟨u + v, ?_⟩
  rwa [mulVec_add, ← mulVec_transpose, mulVec_mulVec, hH, zero_mulVec, add_zero, mulVec_transpose,
    add_assoc, ← add_vecMul] at hv

/-- **Clustering of a pair of check matrices.** Let the rows of `H'` be in the kernel of `H`. Then
`Quantum.NLTS.IsClustering` holds with the constants `a ≥ 0` and `b` exactly when
`Published.Quantum.Clusters` holds, for all fractions of violated checks, with the constants
`a m / n` and `(⌊b n⌋ + 1) / n`: the first one turns numbers of violated checks into fractions, and
the second one turns the bound `≤ b n` for light vectors into a strict bound. -/
theorem isClustering_iff (hH : H * H'ᵀ = 0) {a b δ₀ : ℝ} (ha : 0 ≤ a) (hδ₀ : 1 < δ₀) :
    IsClustering H H' a b ↔ Clusters H H' (a * m / n) ((⌊b * n⌋₊ + 1) / n) δ₀ := by
  rcases n.eq_zero_or_pos with rfl | hn
  · -- without qubits all weights are zero
    have hw (y : Fin 0 → ZMod 2) :
        (weightModulo (Submodule.span (ZMod 2) (Set.range H'.row)) y : ℝ) ≤ 0 :=
      (weightModulo_le H' y).trans (by simp [Subsingleton.elim y 0])
    exact ⟨fun _ _ _ _ y _ => .inl ((hw y).trans (by simp)), fun _ x _ =>
      (weightModulo_le_iff H' x _).1 ((hw x).trans (by positivity))⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  constructor
  · intro h δ hδ _ y hy
    rw [div_mul_cancel₀ _ hn'.ne', or_iff_not_imp_right, not_le]
    intro hlt
    have hlt' : weightModulo (Submodule.span (ZMod 2) (Set.range H'.row)) y ≤ ⌊b * n⌋₊ :=
      Nat.lt_succ_iff.1 (by exact_mod_cast hlt)
    have e : a * m / n * δ * n = a * (δ * m) := by field_simp
    rw [e]
    rcases le_or_gt 0 (b * n) with hbn | hbn
    · exact (weightModulo_le_of_isClustering hH h
        ((Nat.cast_le.2 hlt').trans (Nat.floor_le hbn))).trans (mul_le_mul_of_nonneg_left hy ha)
    · rw [Nat.floor_of_nonpos hbn.le, Nat.le_zero] at hlt'
      rw [hlt', Nat.cast_zero]
      positivity
  · intro h x hx
    rw [Fintype.card_fin] at hx
    rw [← weightModulo_le_iff]
    have h1 : (hammingNorm (H *ᵥ x) : ℝ) ≤ m :=
      Nat.cast_le.2 (hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin m))
    have hm : (hammingNorm (H *ᵥ x) : ℝ) / m * m = hammingNorm (H *ᵥ x) :=
      div_mul_cancel_of_imp fun h0 => le_antisymm (h1.trans_eq h0) (Nat.cast_nonneg _)
    rcases h (hammingNorm (H *ᵥ x) / m) (by positivity)
      ((div_le_one_of_le₀ h1 (Nat.cast_nonneg _)).trans_lt hδ₀) x hm.ge with h2 | h2
    · refine h2.trans_eq ?_
      rw [← hm]
      field_simp
    · rw [div_mul_cancel₀ _ hn'.ne'] at h2
      have h3 := h2.trans (weightModulo_le H' x)
      have h4 : hammingNorm x ≤ ⌊b * n⌋₊ := Nat.le_floor hx
      exact absurd h3 (not_le.2 (by exact_mod_cast Nat.lt_succ_iff.2 h4))

/-- For a negative constant `a` the two forms differ: with `b = 0` only the vector zero is light, so
that `Quantum.NLTS.IsClustering` holds, and `Published.Quantum.Clusters` fails for this vector. -/
theorem isClustering_and_not_clusters (hm : 0 < m) (hn : 0 < n) {a δ₀ : ℝ} (ha : a < 0)
    (hδ₀ : 0 < δ₀) :
    IsClustering H H' a 0 ∧ ¬ Clusters H H' (a * m / n) ((⌊(0 : ℝ) * n⌋₊ + 1) / n) δ₀ := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  constructor
  · intro x hx
    have hx0 : x = 0 := hammingNorm_eq_zero.1
      (Nat.le_zero.1 (by exact_mod_cast hx.trans_eq (zero_mul _)))
    exact ⟨0, by simp [hx0]⟩
  · intro h
    have h0 := weightModulo_le H' 0
    rw [hammingNorm_zero, Nat.cast_zero] at h0
    replace h0 := h0.antisymm (Nat.cast_nonneg _)
    have h2 : (hammingNorm (H *ᵥ 0) : ℝ) ≤ δ₀ / 2 * m := by
      rw [mulVec_zero, hammingNorm_zero, Nat.cast_zero]
      positivity
    rcases h (δ₀ / 2) (half_pos hδ₀).le (half_lt_self hδ₀) 0 h2 with h1 | h1
    · rw [h0, show a * m / n * (δ₀ / 2) * n = a * (m * (δ₀ / 2)) by field_simp] at h1
      exact absurd h1 (not_le.2 (mul_neg_of_neg_of_pos ha (by positivity)))
    · rw [h0, div_mul_cancel₀ _ hn'.ne'] at h1
      exact absurd h1 (not_le.2 (by positivity))

/-- The bound of `Quantum.NLTS.IsClustering` gives that of `Published.Quantum.Clusters`, if there
are at most `R n` checks. -/
theorem clusters_of_isClustering (hH : H * H'ᵀ = 0) {a b R : ℝ} (ha : 0 ≤ a) (hm : m ≤ R * n)
    (h : IsClustering H H' a b) (δ₀ : ℝ) : Clusters H H' (a * R) b δ₀ := by
  intro δ hδ _ y hy
  rw [or_iff_not_imp_right, not_le]
  intro hlt
  calc _ ≤ a * hammingNorm (H *ᵥ y) := weightModulo_le_of_isClustering hH h hlt.le
    _ ≤ a * (δ * (R * n)) :=
      mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_left hm hδ)) ha
    _ = a * R * δ * n := by ring

/-- The bound of `Published.Quantum.Clusters` gives that of `Quantum.NLTS.IsClustering`, if there
are at least `r n` checks. -/
theorem isClustering_of_clusters {c₁ c₂ δ₀ r : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₀ : 0 < δ₀)
    (hr : 0 < r) (hm : r * n ≤ m) (h : Clusters H H' c₁ c₂ δ₀) :
    IsClustering H H' (c₁ / r + c₂ / (δ₀ * r)) (c₂ / 2) := by
  intro x hx
  rw [Fintype.card_fin] at hx
  rw [← weightModulo_le_iff]
  have hw := weightModulo_le H' x
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hnorm : (0 : ℝ) ≤ hammingNorm (H *ᵥ x) := Nat.cast_nonneg _
  have h1 : 0 ≤ c₁ / r * hammingNorm (H *ᵥ x) := by positivity
  have h2 : 0 ≤ c₂ / (δ₀ * r) * hammingNorm (H *ᵥ x) := by positivity
  rw [add_mul]
  rcases lt_or_ge (hammingNorm (H *ᵥ x) : ℝ) (δ₀ * m) with h3 | h3
  · have hm' : (0 : ℝ) < m := pos_of_mul_pos_right (hnorm.trans_lt h3) hδ₀.le
    rcases h (hammingNorm (H *ᵥ x) / m) (by positivity) ((div_lt_iff₀ hm').2 h3) x
      (div_mul_cancel₀ _ hm'.ne').ge with h4 | h4
    · refine h4.trans (le_trans ?_ (le_add_of_nonneg_right h2))
      have h5 : (n : ℝ) / m ≤ 1 / r := by rwa [div_le_div_iff₀ hm' hr, one_mul, mul_comm]
      calc c₁ * (hammingNorm (H *ᵥ x) / m) * n = c₁ * hammingNorm (H *ᵥ x) * (n / m) := by ring
        _ ≤ c₁ * hammingNorm (H *ᵥ x) * (1 / r) := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = c₁ / r * hammingNorm (H *ᵥ x) := by ring
    · nlinarith
  · refine hw.trans (hx.trans (le_trans ?_ (le_add_of_nonneg_left h1)))
    calc c₂ / 2 * n ≤ c₂ * n := mul_le_mul_of_nonneg_right (half_le_self hc₂.le) hn
      _ = c₂ / (δ₀ * r) * (δ₀ * (r * n)) := by field_simp
      _ ≤ c₂ / (δ₀ * r) * (δ₀ * m) := by gcongr
      _ ≤ c₂ / (δ₀ * r) * hammingNorm (H *ᵥ x) := by gcongr

/-- **Clustering in families of codes.** Let the numbers of checks of a family of CSS codes be
bounded above and below by multiples of the numbers of qubits. The family clusters approximate
codewords in the sense of `Published.Quantum.IsClusteringFamily` exactly when all its codes are
clustering in the sense of `Quantum.NLTS.IsClustering`, for both kinds of checks, with common
positive constants. -/
theorem isClusteringFamily_iff {I : Type*} {n mX mZ : I → ℕ}
    (C : ∀ i, _root_.Quantum.CSSCode (n i) (mX i) (mZ i)) {r R : ℝ} (hr : 0 < r)
    (hX : ∀ i, r * n i ≤ mX i ∧ mX i ≤ R * n i) (hZ : ∀ i, r * n i ≤ mZ i ∧ mZ i ≤ R * n i) :
    IsClusteringFamily C ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ i,
      IsClustering (C i).HZ (C i).HX a b ∧ IsClustering (C i).HX (C i).HZ a b := by
  constructor
  · rintro ⟨c₁, c₂, δ₀, hc₁, hc₂, hδ₀, h⟩
    exact ⟨_, _, add_pos (div_pos hc₁ hr) (div_pos hc₂ (mul_pos hδ₀ hr)), half_pos hc₂, fun i =>
      ⟨isClustering_of_clusters hc₁ hc₂ hδ₀ hr (hZ i).1 (h i).1,
        isClustering_of_clusters hc₁ hc₂ hδ₀ hr (hX i).1 (h i).2⟩⟩
  · rintro ⟨a, b, ha, hb, h⟩
    have hR {k l : ℕ} (h : (k : ℝ) ≤ R * l) : (k : ℝ) ≤ max R 1 * l :=
      h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) l.cast_nonneg)
    refine ⟨a * max R 1, b, 1, by positivity, hb, one_pos, fun i => ⟨?_, ?_⟩⟩
    · refine clusters_of_isClustering ?_ ha.le (hR (hZ i).2) (h i).1 1
      rw [← transpose_transpose (C i).HZ, ← transpose_mul, (C i).orthogonal, transpose_zero]
    · exact clusters_of_isClustering (C i).orthogonal ha.le (hR (hX i).2) (h i).2 1

end Published.Links.Clustering
