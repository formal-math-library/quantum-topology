/-
The level classes of a corner sum.
-/
import Canon.Lemmas.Grid.ConnectedSum.Product
import Canon.Lemmas.Grid.Concordance.WeightCycle

/-!
# Level classes of corner sums

The product of two classes of the generator is a class of the generator of the corner sum, in the
region whose weight is the sum of the two weights.

## Main results

* `Grid.Diagram.IsCornerSum.hasLevelClass`.
-/

open Fin Finset MvPolynomial

namespace Grid

/-- The total of a renamed exponent. -/
theorem sum_mapDomain {σ τ : Type*} [Fintype σ] [Fintype τ] (f : σ → τ) (a : σ →₀ ℕ) :
    ∑ i, (Finsupp.mapDomain f a i : ℤ) = ∑ j, (a j : ℤ) := by
  rw [← Finsupp.sum_fintype (Finsupp.mapDomain f a) (fun _ c => (c : ℤ)) (by simp),
    Finsupp.sum_mapDomain_index (by simp) (by simp), Finsupp.sum_fintype _ _ (by simp)]

namespace Diagram

variable {o k : ℕ} [NeZero k] {G : Diagram (o + 1 + k)} {G₁ : Diagram (o + 1)} {G₂ : Diagram k}
  (hG : G.IsCornerSum G₁ G₂)
  {I : Matrix (Equiv.Perm (Fin (o + 1 + k))) (Equiv.Perm (Fin (o + 1 + k)))
    (CellRing (o + 1 + k))}
  (hIT : ∀ v u, ∀ D ∈ (I v u).coeff.support, G.IsStripChain 0 v u D)
  {c₁ : Equiv.Perm (Fin (o + 1)) →₀ MvPolynomial (Fin (o + 1)) (ZMod 2)}
  {c₂ : Equiv.Perm (Fin k) →₀ MvPolynomial (Fin k) (ZMod 2)}
include hG hIT

/-- The gradings of the monomials of a product. -/
theorem IsCornerSum.gradings_of_mem_support_productChain
    {u : Equiv.Perm (Fin (o + 1 + k))} {a : Fin (o + 1 + k) →₀ ℕ}
    (h : a ∈ (G.productChain I c₁ c₂ u).support) :
    ∃ x, ∃ a₁ ∈ (c₁ x).support, ∃ y, ∃ a₂ ∈ (c₂ y).support,
      G.maslov u - 2 * ∑ i, (a i : ℤ) = (G₁.maslov x - 2 * ∑ i, (a₁ i : ℤ)) +
          (G₂.maslov y - 2 * ∑ i, (a₂ i : ℤ)) ∧
      (Fintype.card G.Component = 1 → Fintype.card G₁.Component = 1 →
        Fintype.card G₂.Component = 1 →
          G.totalAlexander u - ∑ i, (a i : ℤ) ≤ (G₁.totalAlexander x - ∑ i, (a₁ i : ℤ)) +
            (G₂.totalAlexander y - ∑ i, (a₂ i : ℤ))) ∧
      a₁ (last o) + a₂ 0 ≤ a (castAdd k (last o)) := by
  obtain ⟨x, a₁, ha₁, y, a₂, ha₂, D, hD, rfl⟩ := exists_of_mem_support_productChain c₁ c₂ h
  have hs := hIT _ _ D hD
  have hsum : ∑ i, (G.markExponent D i : ℤ) = ∑ i, D (i, G.O i) :=
    Finset.sum_congr rfl fun i _ => by
      rw [markExponent_apply, Int.toNat_of_nonneg (hG.nonneg_at_marks hs i).1]
  refine ⟨x, a₁, ha₁, y, a₂, ha₂, ?_, fun hc hc₁ hc₂ => ?_, ?_⟩
  · have hM := hs.2.2
    rw [hG.maslov_glue] at hM
    simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib, sum_mapDomain, hsum]
    linarith
  · have hA := hs.1.totalAlexander_sub G
    rw [hG.totalAlexander_glue hc hc₁ hc₂] at hA
    have hX : 0 ≤ ∑ i, D (i, G.X i) :=
      Finset.sum_nonneg fun i _ => (hG.nonneg_at_marks hs i).2
    simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib, sum_mapDomain, hsum]
    linarith
  · rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.mapDomain_apply (castAdd_injective _ _),
      ← blockLine_zero, Finsupp.mapDomain_apply blockLine_injective]
    exact Nat.le_add_right _ _

/-- The product adds the Maslov gradings. -/
theorem IsCornerSum.productChain_mem_maslovPiece {e₁ e₂ : ℤ}
    (h₁ : c₁ ∈ G₁.maslovPiece (ZMod 2) e₁) (h₂ : c₂ ∈ G₂.maslovPiece (ZMod 2) e₂) :
    G.productChain I c₁ c₂ ∈ G.maslovPiece (ZMod 2) (e₁ + e₂) := by
  refine G.mem_maslovPiece_iff.2 fun u a ha => ?_
  obtain ⟨x, a₁, ha₁, y, a₂, ha₂, hM, -, -⟩ :=
    hG.gradings_of_mem_support_productChain hIT ha
  rw [hM, G₁.mem_maslovPiece_iff.1 h₁ x a₁ ha₁, G₂.mem_maslovPiece_iff.1 h₂ y a₂ ha₂]

omit hIT

/-- **The weights of the classes of a corner sum add.** -/
theorem IsCornerSum.hasLevelClass (hc : Fintype.card G.Component = 1)
    (hc₁ : Fintype.card G₁.Component = 1) (hc₂ : Fintype.card G₂.Component = 1)
    {t s₁ s₂ : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 2) (h₁ : G₁.HasLevelClass (last o) t s₁)
    (h₂ : G₂.HasLevelClass 0 t s₂) :
    G.HasLevelClass (castAdd k (last o)) t (s₁ + s₂) := by
  classical
  obtain ⟨I, J, hI1, hI, hJ, hIJ, hJJ, hIT, hJT⟩ := hG.exists_reduction
    fun i j => (Fintype.card_le_one_iff_subsingleton.1 hc.le).elim _ _
  obtain ⟨p₁, z₁, b₁, hd₁, hM₁, ht₁, hb₁, hw₁⟩ := h₁
  obtain ⟨p₂, z₂, b₂, hd₂, hM₂, ht₂, hb₂, hw₂⟩ := h₂
  set U₁ : MvPolynomial (Fin (o + 1)) (ZMod 2) := MvPolynomial.X (last o)
  set U₂ : MvPolynomial (Fin k) (ZMod 2) := MvPolynomial.X 0
  set U : MvPolynomial (Fin (o + 1 + k)) (ZMod 2) := MvPolynomial.X (castAdd k (last o))
  have hU₁ : rename (castAdd k) U₁ = U := rename_X _ _
  have hU₂ : rename (blockLine (o := o)) U₂ = U := by rw [rename_X, blockLine_zero]
  set d₁ := G₁.differential (ZMod 2) fun _ => 1
  set d₂ := G₂.differential (ZMod 2) fun _ => 1
  set d := G.differential (ZMod 2) fun _ => 1
  set w₁ := U₁ ^ p₁ • z₁ + d₁ b₁ with hw₁def
  have hd : ∀ u v, d (G.productChain I u v) =
      G.productChain I (d₁ u) v + G.productChain I u (d₂ v) := fun u v =>
    hG.differential_productChain u v hJ hJJ hIJ hIT hJT
  have hdw₁ : d₁ w₁ = 0 := by
    rw [hw₁def, map_add, map_smul, hd₁, smul_zero, zero_add]
    exact G₁.differential_differential_two b₁
  have hwM₁ : w₁ ∈ G₁.maslovPiece (ZMod 2) (-2 * (p₁ : ℤ)) := by
    refine add_mem ?_ ?_
    · convert (X_pow_smul_mem (last o) p₁ (G₁.mem_totalLevel_sum_abs z₁) hM₁).2 using 2
      ring
    · convert G₁.differential_mem_maslovPiece (ZMod 2) (fun _ => 1) hb₁ using 2
      ring
  refine ⟨p₁ + p₂, G.productChain I z₁ z₂,
    U ^ p₂ • G.productChain I b₁ z₂ + G.productChain I w₁ b₂, ?_, ?_, ?_, ?_, fun u a ha => ?_⟩
  · rw [hd, hd₁, hd₂, productChain_zero_left, productChain_zero_right, add_zero]
  · simpa using hG.productChain_mem_maslovPiece hIT hM₁ hM₂
  · rw [hG.topCoeff_productChain z₁ z₂ hI1 hI, ht₁, ht₂, mul_one]
  · refine add_mem ?_ ?_
    · convert (X_pow_smul_mem (castAdd k (last o)) p₂ (G.mem_totalLevel_sum_abs _)
        (hG.productChain_mem_maslovPiece hIT hb₁ hM₂)).2 using 2
      push_cast
      ring
    · convert hG.productChain_mem_maslovPiece hIT hwM₁ hb₂ using 2
      push_cast
      ring
  · have heq : U ^ (p₁ + p₂) • G.productChain I z₁ z₂ +
        d (U ^ p₂ • G.productChain I b₁ z₂ + G.productChain I w₁ b₂) =
        G.productChain I w₁ (U₂ ^ p₂ • z₂ + d₂ b₂) := by
      simp only [map_add, map_smul, hd, hdw₁, hd₂, productChain_zero_left, productChain_zero_right,
        add_zero, zero_add, productChain_add_right, productChain_smul_right, map_pow, hU₂]
      rw [hw₁def]
      simp only [productChain_add_left, productChain_smul_left, map_pow, hU₁, smul_add, smul_smul,
        ← pow_add, add_comm p₂ p₁]
      abel
    rw [heq] at ha
    obtain ⟨x, a₁, ha₁, y, a₂, ha₂, -, hA, hμ⟩ :=
      hG.gradings_of_mem_support_productChain hIT ha
    have e₁ := hw₁ x a₁ ha₁
    have e₂ := hw₂ y a₂ ha₂
    have hA' : ((G.totalAlexander u - ∑ i, (a i : ℤ) + ((p₁ + p₂ : ℕ) : ℤ) : ℤ) : ℝ) ≤
        ((G₁.totalAlexander x - ∑ i, (a₁ i : ℤ) + p₁ : ℤ) : ℝ) +
          ((G₂.totalAlexander y - ∑ i, (a₂ i : ℤ) + p₂ : ℤ) : ℝ) := by
      have := hA hc hc₁ hc₂
      rw [← Int.cast_add, Int.cast_le]
      push_cast
      linarith
    have hμ' : ((p₁ + p₂ : ℕ) : ℝ) - a (castAdd k (last o)) ≤
        ((p₁ : ℝ) - a₁ (last o)) + ((p₂ : ℝ) - a₂ 0) := by
      have : ((a₁ (last o) + a₂ 0 : ℕ) : ℝ) ≤ (a (castAdd k (last o)) : ℝ) := by exact_mod_cast hμ
      push_cast at this ⊢
      linarith
    calc _ ≤ t / 2 * (((G₁.totalAlexander x - ∑ i, (a₁ i : ℤ) + p₁ : ℤ) : ℝ) +
            ((G₂.totalAlexander y - ∑ i, (a₂ i : ℤ) + p₂ : ℤ) : ℝ)) +
          (1 - t / 2) * (((p₁ : ℝ) - a₁ (last o)) + ((p₂ : ℝ) - a₂ 0)) :=
        add_le_add (mul_le_mul_of_nonneg_left hA' (by linarith))
          (mul_le_mul_of_nonneg_left hμ' (by linarith))
      _ ≤ s₁ + s₂ := by linarith

end Diagram

end Grid
