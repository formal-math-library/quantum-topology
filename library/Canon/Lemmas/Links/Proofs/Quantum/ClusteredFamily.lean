import Canon.Lemmas.Links.Proofs.Quantum.Clustering
import Canon.Lemmas.Quantum.NLTS.Depth.FromFamily

/-!
# Clustering families of sparse codes

`Published.Quantum.IsClusteringFamily` is a property of a family of CSS codes, and
`Quantum.NLTS.ClusteredFamily` claims that there are arbitrarily long codes that are sparse, have at
most three quarters as many checks as qubits and satisfy `Quantum.NLTS.IsClustering` for both kinds
of checks, with given constants. There are such constants exactly when there is a clustering family
of such codes whose lengths are unbounded.

The codes of a clustering family need not have as many checks of one kind as a multiple of the
number of qubits. They do if they are sparse and long and have few checks: a qubit that no check of
the first kind meets is then itself a combination of checks of the second kind.
-/

open Matrix Quantum.NLTS Published.Quantum

namespace Published.Links.ClusteredFamily

open Clustering

variable {n m m' : ℕ} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
  {H' : Matrix (Fin m') (Fin n) (ZMod 2)} {c₁ c₂ δ₀ : ℝ} {w : ℕ}

/-- If the rows of `H` have weight at most `w` and its approximate codewords cluster modulo the
`m'` rows of `H'`, then the number of columns is at most `m' + w m`: a unit vector in the kernel of
`H` is a combination of the rows of `H'`. -/
theorem le_card_checks (hw : ∀ a, hammingNorm (H a) ≤ w) (hn : 1 < c₂ * n) (hδ₀ : 0 < δ₀)
    (h : Clusters H H' c₁ c₂ δ₀) : n ≤ m' + w * m := by
  classical
  set S : Finset (Fin n) := Finset.univ.biUnion fun a ↦ Finset.univ.filter fun q ↦ H a q ≠ 0
  have hS : S.card ≤ w * m := by
    refine (Finset.card_biUnion_le_card_mul _ _ w fun a _ ↦ hw a).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, mul_comm]
  have hmem (q : {q // q ∉ S}) :
      Pi.basisFun (ZMod 2) (Fin n) q ∈ Submodule.span (ZMod 2) (Set.range H'.row) := by
    have h0 : H *ᵥ Pi.single (q : Fin n) 1 = 0 := by
      ext a
      by_contra hne
      exact q.2 (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, by simpa using hne⟩)
    have h1 : hammingNorm (Pi.single (q : Fin n) 1 : Fin n → ZMod 2) = 1 := by
      simp [hammingNorm, Pi.single_apply, Finset.filter_eq']
    have hz := (h 0 le_rfl hδ₀ (Pi.single q 1) (by simp [approximateCodewords, h0])).resolve_right
      (not_le.2 ((weightModulo_le H' _).trans_lt (by rwa [h1, Nat.cast_one])))
    rw [mul_zero, zero_mul, weightModulo_le_iff] at hz
    obtain ⟨u, hu⟩ := hz
    rw [Nat.cast_nonpos, hammingNorm_eq_zero] at hu
    rw [Pi.basisFun_apply, eq_neg_of_add_eq_zero_left hu, ← range_vecMulLinear]
    exact neg_mem (LinearMap.mem_range_self H'.vecMulLinear u)
  have hcard : Fintype.card {q // q ∉ S} ≤ m' := by
    rw [← finrank_span_eq_card ((Pi.basisFun (ZMod 2) (Fin n)).linearIndependent.comp _
      Subtype.val_injective)]
    exact (Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hmem))).trans
      ((finrank_range_le_card H'.row).trans_eq (Fintype.card_fin m'))
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe] at hcard
  omega

/-- The bound of `Published.Quantum.Clusters` gives that of `Quantum.NLTS.IsClustering`, if the rows
of `H` have weight at most `w` and there are at most three quarters as many checks as columns. The
constants depend on `w` and the constants of the clustering alone. -/
theorem isClustering_of_clusters_of_sparse (hw : ∀ a, hammingNorm (H a) ≤ w)
    (hm : 4 * (m + m') ≤ 3 * n) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₀ : 0 < δ₀)
    (h : Clusters H H' c₁ c₂ δ₀) :
    IsClustering H H' (c₁ / (4 * w + 1 : ℝ)⁻¹ + c₂ / (δ₀ * (4 * w + 1 : ℝ)⁻¹)) (c₂ / 2) := by
  rcases le_or_gt (c₂ * n) 1 with hn | hn
  · intro x hx
    rw [Fintype.card_fin] at hx
    have h0 : (hammingNorm x : ℝ) < 1 := by linarith
    rw [Nat.cast_lt_one, hammingNorm_eq_zero] at h0
    exact ⟨0, by simp [h0]⟩
  · refine isClustering_of_clusters hc₁ hc₂ hδ₀ (by positivity) ?_ h
    rw [inv_mul_le_iff₀ (by positivity)]
    have hle := le_card_checks hw hn hδ₀ h
    have hle' : n ≤ (4 * w + 1) * m := by
      rw [add_mul, mul_assoc]
      omega
    exact_mod_cast hle'

/-- **Clustering in families of sparse codes.** A family of CSS codes that are sparse and have at
most three quarters as many checks as qubits clusters approximate codewords in the sense of
`Published.Quantum.IsClusteringFamily` exactly when its members satisfy `Quantum.NLTS.IsClustering`,
for both kinds of checks, with common positive constants. -/
theorem isClusteringFamily_iff_of_sparse {I : Type*} {n mX mZ : I → ℕ}
    (C : ∀ i, _root_.Quantum.CSSCode (n i) (mX i) (mZ i)) (hw : ∀ i, (C i).IsSparse w)
    (hm : ∀ i, 4 * (mX i + mZ i) ≤ 3 * n i) :
    IsClusteringFamily C ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ i,
      IsClustering (C i).HX (C i).HZ a b ∧ IsClustering (C i).HZ (C i).HX a b := by
  constructor
  · rintro ⟨c₁, c₂, δ₀, hc₁, hc₂, hδ₀, h⟩
    exact ⟨_, _, by positivity, half_pos hc₂, fun i ↦
      ⟨isClustering_of_clusters_of_sparse (hw i).rowX (hm i) hc₁ hc₂ hδ₀ (h i).2,
        isClustering_of_clusters_of_sparse (hw i).rowZ (by rw [add_comm]; exact hm i) hc₁ hc₂ hδ₀
          (h i).1⟩⟩
  · rintro ⟨a, b, ha, hb, h⟩
    have hle (i : I) : mX i ≤ 1 * n i ∧ mZ i ≤ 1 * n i := by have := hm i; omega
    refine ⟨a * 1, b, 1, by positivity, hb, one_pos, fun i ↦ ⟨?_, ?_⟩⟩
    · refine clusters_of_isClustering ?_ ha.le (by exact_mod_cast (hle i).2) (h i).2 1
      rw [← transpose_transpose (C i).HZ, ← transpose_mul, (C i).orthogonal, transpose_zero]
    · exact clusters_of_isClustering (C i).orthogonal ha.le (by exact_mod_cast (hle i).1)
        (h i).1 1

/-- **The clustered families of codes.** There are positive constants with which
`Quantum.NLTS.ClusteredFamily` holds exactly when there is a family of CSS codes of unbounded
lengths, sparse and with at most three quarters as many checks as qubits, that clusters approximate
codewords in the sense of `Published.Quantum.IsClusteringFamily`. -/
theorem exists_clusteredFamily_iff (w : ℕ) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ClusteredFamily w c₁ c₂) ↔
      ∃ (n mX mZ : ℕ → ℕ) (C : ∀ i, _root_.Quantum.CSSCode (n i) (mX i) (mZ i)),
        (∀ N, ∃ i, N ≤ n i) ∧ (∀ i, (C i).IsSparse w) ∧ (∀ i, 4 * (mX i + mZ i) ≤ 3 * n i) ∧
          IsClusteringFamily C := by
  constructor
  · rintro ⟨c₁, c₂, hc₁, hc₂, h⟩
    choose n hn mX mZ C hw hm h using h
    refine ⟨n, mX, mZ, C, fun N ↦ ⟨N, hn N⟩, hw, hm,
      (isClusteringFamily_iff_of_sparse C hw hm).2 ⟨c₁, c₂, hc₁, hc₂, fun i ↦ ?_⟩⟩
    simpa only [IsClustering, Fintype.card_fin] using h i
  · rintro ⟨n, mX, mZ, C, hn, hw, hm, h⟩
    obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := (isClusteringFamily_iff_of_sparse C hw hm).1 h
    refine ⟨c₁, c₂, hc₁, hc₂, fun N ↦ ?_⟩
    obtain ⟨i, hi⟩ := hn N
    refine ⟨n i, hi, mX i, mZ i, C i, hw i, hm i, ?_⟩
    simpa only [IsClustering, Fintype.card_fin] using h i

end Published.Links.ClusteredFamily
