/-
The Lie algebra of the Cartan matrix of type `A_n` is the Lie algebra of trace-zero matrices.
-/
import Canon.Lemmas.Gauge.SerreSpanning
import Canon.QuantumGroup.DualPoissonGroup
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Type `A_n` as trace-zero matrices

In the Lie algebra of the Cartan matrix of type `A_n` the brackets
`[E i, [E (i + 1), …, E (i + d)]]`, the same brackets of the `F i` and the `H i` span. The linear
map to matrices with `E i ↦ e (i, i + 1)`, `F i ↦ e (i + 1, i)` and brackets going to commutators
is therefore injective, and its image consists of the matrices of trace zero.

## Main definitions

* `FurtherTheory.DualPoissonTypeA.toMatrix n`: the map to `(n + 1) × (n + 1)` matrices.

## Main results

* `toMatrix_lie`, `toMatrix_injective`, `exists_toMatrix_eq`: it is a faithful map onto the
  matrices of trace zero that takes brackets to commutators.
* `mem_posNilradical_iff`, `mem_negNilradical_iff`: the nilradicals are the strictly upper and
  the strictly lower triangular matrices.
-/

noncomputable section

open CartanMatrix

namespace FurtherTheory.DualPoissonTypeA

/-! ### Root vectors of a family of type `A` -/

section Chain

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- The bracket `[e i, [e (i + 1), …, e (i + d)]]` of `d + 1` consecutive vectors. -/
def chain (e : ℕ → L) : ℕ → ℕ → L
  | i, 0 => e i
  | i, d + 1 => ⁅e i, chain e (i + 1) d⁆

/-- A family with the relations of Serre of the type `A`. -/
structure IsTypeAFamily (e : ℕ → L) : Prop where
  /-- Distant vectors commute. -/
  far : ∀ i j, i + 1 < j ∨ j + 1 < i → ⁅e i, e j⁆ = 0
  /-- Neighbours satisfy the cubic relation. -/
  near : ∀ i j, j = i + 1 ∨ i = j + 1 → ⁅e i, ⁅e i, e j⁆⁆ = 0

variable {e : ℕ → L}

omit [LieAlgebra ℂ L] in
/-- A vector outside a chain and not next to it commutes with it. -/
theorem IsTypeAFamily.lie_chain_outside (he : IsTypeAFamily e) (l : ℕ) :
    ∀ d i, l + 1 < i ∨ i + d + 1 < l → ⁅e l, chain e i d⁆ = 0
  | 0, i, h => he.far l i (by omega)
  | d + 1, i, h => by
    rw [chain, leibniz_lie, he.far l i (by omega), he.lie_chain_outside l d (i + 1) (by omega),
      zero_lie, lie_zero, add_zero]

/-- A vector of a chain commutes with the chain. -/
theorem IsTypeAFamily.lie_chain_inside (he : IsTypeAFamily e) (l : ℕ) :
    ∀ d i, i ≤ l → l ≤ i + d → ⁅e l, chain e i d⁆ = 0
  | 0, i, h, h' => by obtain rfl : l = i := (by omega); exact lie_self _
  | 1, i, h, h' => by
    obtain rfl | rfl : l = i ∨ l = i + 1 := by omega
    · exact he.near l (l + 1) (Or.inl rfl)
    · change ⁅e (i + 1), ⁅e i, e (i + 1)⁆⁆ = 0
      rw [← lie_skew (e i), lie_neg, he.near (i + 1) i (Or.inr rfl), neg_zero]
  | d + 2, i, h, h' => by
    have hw : ⁅e i, chain e (i + 1 + 1) d⁆ = 0 := he.lie_chain_outside i d _ (by omega)
    have hx : ⁅e i, chain e (i + 1) (d + 1)⁆ = ⁅⁅e i, e (i + 1)⁆, chain e (i + 1 + 1) d⁆ := by
      rw [chain, leibniz_lie, hw, lie_zero, add_zero]
    rcases Nat.lt_or_ge (i + 1) l with hl | hl
    · rw [chain, leibniz_lie, he.far l i (by omega),
        he.lie_chain_inside l (d + 1) (i + 1) (by omega) (by omega), zero_lie, lie_zero,
        add_zero]
    · obtain rfl | rfl : l = i ∨ l = i + 1 := by omega
      · rw [chain, hx, leibniz_lie, he.near l (l + 1) (Or.inl rfl), hw, zero_lie, lie_zero,
          add_zero]
      · have hin : ⁅e (i + 1), chain e (i + 1) (d + 1)⁆ = 0 :=
          he.lie_chain_inside (i + 1) (d + 1) (i + 1) le_rfl (by omega)
        have h1 : ⁅e (i + 1), chain e i (d + 2)⁆ =
            ⁅⁅e (i + 1), e i⁆, chain e (i + 1) (d + 1)⁆ := by
          rw [chain, leibniz_lie, hin, lie_zero, add_zero]
        have h2 : ⁅e (i + 1), chain e i (d + 2)⁆ =
            -⁅⁅e (i + 1), e i⁆, chain e (i + 1) (d + 1)⁆ := by
          have hs : ⁅e (i + 1), ⁅e i, e (i + 1)⁆⁆ = 0 := by
            rw [← lie_skew (e i), lie_neg, he.near (i + 1) i (Or.inr rfl), neg_zero]
          conv_lhs => rw [chain, hx, leibniz_lie, hs, zero_lie, zero_add]
          rw [← lie_skew (e (i + 1)) (e i), neg_lie, neg_neg]
          rfl
        have h3 := h1.symm.trans h2
        rw [← sub_eq_zero, sub_neg_eq_add] at h3
        have h4 : (2 : ℂ) • ⁅⁅e (i + 1), e i⁆, chain e (i + 1) (d + 1)⁆ = 0 := by
          rwa [two_smul]
        rw [h1]
        exact (smul_eq_zero.1 h4).resolve_left two_ne_zero

omit [LieAlgebra ℂ L] in
/-- A vector next to the end of a chain prolongs it, with a sign. -/
theorem IsTypeAFamily.lie_chain_next (he : IsTypeAFamily e) :
    ∀ d i, ⁅e (i + d + 1), chain e i d⁆ = -chain e i (d + 1)
  | 0, i => by simp only [Nat.add_zero, chain]; rw [lie_skew]
  | d + 1, i => by
    have h := he.lie_chain_next d (i + 1)
    rw [show i + 1 + d + 1 = i + (d + 1) + 1 by omega] at h
    rw [chain, leibniz_lie, he.far _ i (by omega), h, zero_lie, zero_add, lie_neg]
    rfl

omit [LieAlgebra ℂ L] in
/-- A chain which passes a vanishing vector vanishes. -/
theorem chain_eq_zero {n : ℕ} (h : ∀ i, n ≤ i → e i = 0) :
    ∀ d i, n ≤ i + d → chain e i d = 0
  | 0, i, hi => h i hi
  | d + 1, i, hi => by rw [chain, chain_eq_zero h d (i + 1) (by omega), lie_zero]

/-- The span of the chains is stable under the vectors of the family. -/
theorem IsTypeAFamily.lie_chain_mem (he : IsTypeAFamily e) (l i d : ℕ) :
    ⁅e l, chain e i d⁆ ∈ Submodule.span ℂ (Set.range fun q : ℕ × ℕ => chain e q.1 q.2) := by
  by_cases h₁ : l + 1 = i
  · subst h₁
    exact Submodule.subset_span ⟨(l, d + 1), rfl⟩
  · by_cases h₂ : l = i + d + 1
    · subst h₂
      rw [he.lie_chain_next]
      exact neg_mem (Submodule.subset_span ⟨(i, d + 1), rfl⟩)
    · rcases Nat.lt_or_ge l i with h | h
      · rw [he.lie_chain_outside l d i (by omega)]
        exact zero_mem _
      · rcases Nat.lt_or_ge (i + d) l with h' | h'
        · rw [he.lie_chain_outside l d i (by omega)]
          exact zero_mem _
        · rw [he.lie_chain_inside l d i h h']
          exact zero_mem _

variable {h g : ℕ → L}

/-- A vector with which every `e i` is an eigenvector has every chain as one. -/
theorem exists_lie_chain_eq_smul {z : L} (hz : ∀ i, ∃ c : ℂ, ⁅z, e i⁆ = c • e i) :
    ∀ d i, ∃ c : ℂ, ⁅z, chain e i d⁆ = c • chain e i d
  | 0, i => hz i
  | d + 1, i => by
    obtain ⟨a, ha⟩ := hz i
    obtain ⟨b, hb⟩ := exists_lie_chain_eq_smul hz d (i + 1)
    exact ⟨a + b, by rw [chain, leibniz_lie, ha, hb, smul_lie, lie_smul, add_smul]⟩

/-- An opposite vector takes a chain into the span of the `h l` and of the chains. -/
theorem IsTypeAFamily.lie_opposite_chain_mem (he : IsTypeAFamily e)
    (hh : ∀ l i, ∃ c : ℂ, ⁅h l, e i⁆ = c • e i)
    (hg : ∀ l i, ⁅g l, e i⁆ ∈ Submodule.span ℂ (Set.range h)) :
    ∀ d i l, ⁅g l, chain e i d⁆ ∈
      Submodule.span ℂ (Set.range h ∪ Set.range fun q : ℕ × ℕ => chain e q.1 q.2)
  | 0, i, l => Submodule.span_mono Set.subset_union_left (hg l i)
  | d + 1, i, l => by
    set W := Submodule.span ℂ (Set.range h ∪ Set.range fun q : ℕ × ℕ => chain e q.1 q.2) with hW
    have hx : ∀ i d, chain e i d ∈ W := fun i d => Submodule.subset_span (Or.inr ⟨(i, d), rfl⟩)
    rw [chain, leibniz_lie]
    refine add_mem ?_ ?_
    · suffices key : ∀ y ∈ Submodule.span ℂ (Set.range h), ⁅y, chain e (i + 1) d⁆ ∈ W from
        key _ (hg l i)
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨k, rfl⟩ := hz
        obtain ⟨c, hc⟩ := exists_lie_chain_eq_smul (hh k) d (i + 1)
        rw [hc]
        exact W.smul_mem c (hx _ _)
      | zero => rw [zero_lie]; exact zero_mem _
      | add y z _ _ hy hz => rw [add_lie]; exact add_mem hy hz
      | smul c z _ hz => rw [smul_lie]; exact W.smul_mem c hz
    · suffices key : ∀ y ∈ W, ⁅e i, y⁆ ∈ W from
        key _ (he.lie_opposite_chain_mem hh hg d (i + 1) l)
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨k, rfl⟩ | ⟨q, rfl⟩
        · obtain ⟨c, hc⟩ := hh k i
          rw [← lie_skew, hc]
          exact W.neg_mem (W.smul_mem c (hx i 0))
        · exact Submodule.span_mono Set.subset_union_right (he.lie_chain_mem i q.1 q.2)
      | zero => rw [lie_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [lie_add]; exact add_mem hy hz
      | smul c z _ hz => rw [lie_smul]; exact W.smul_mem c hz

end Chain

/-! ### The generators, indexed by natural numbers -/

variable (n : ℕ)

/-- The Lie algebra of the Cartan matrix of type `A_n`. -/
abbrev Sl : Type := Matrix.ToLieAlgebra ℂ (CartanMatrix.A n)

/-- `H i`, or zero out of range. -/
def natH (i : ℕ) : Sl n := if h : i < n then serreH (CartanMatrix.A n) ⟨i, h⟩ else 0

/-- `E i`, or zero out of range. -/
def natE (i : ℕ) : Sl n := if h : i < n then serreE (CartanMatrix.A n) ⟨i, h⟩ else 0

/-- `F i`, or zero out of range. -/
def natF (i : ℕ) : Sl n := if h : i < n then serreF (CartanMatrix.A n) ⟨i, h⟩ else 0

/-- An entry of the Cartan matrix of type `A_n`. -/
theorem cartanA_apply (i j : Fin n) : CartanMatrix.A n i j =
    if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := rfl

/-- The `E i` form a family of type `A`. -/
theorem isTypeAFamily_natE : IsTypeAFamily (natE n) := by
  constructor <;> intro i j hij <;> unfold natE <;> split_ifs with hi hj <;> try simp
  · have h := serre_ad_E_pow (CartanMatrix.A n) ⟨i, hi⟩ ⟨j, hj⟩
    rw [cartanA_apply, if_neg (by simp [Fin.ext_iff]; omega), if_neg (by simp; omega)] at h
    simpa using h
  · refine serre_lie_E_E_E _ ?_
    rw [cartanA_apply, if_neg (by simp [Fin.ext_iff]; omega), if_pos (by simp; omega)]

/-- The `F i` form a family of type `A`. -/
theorem isTypeAFamily_natF : IsTypeAFamily (natF n) := by
  constructor <;> intro i j hij <;> unfold natF <;> split_ifs with hi hj <;> try simp
  · have h := serre_ad_F_pow (CartanMatrix.A n) ⟨i, hi⟩ ⟨j, hj⟩
    rw [cartanA_apply, if_neg (by simp [Fin.ext_iff]; omega), if_neg (by simp; omega)] at h
    simpa using h
  · refine serre_lie_F_F_F _ ?_
    rw [cartanA_apply, if_neg (by simp [Fin.ext_iff]; omega), if_pos (by simp; omega)]

/-- `[E i, E (i + 1), …]`. -/
abbrev posVec (i d : ℕ) : Sl n := chain (natE n) i d

/-- `[F i, F (i + 1), …]`. -/
abbrev negVec (i d : ℕ) : Sl n := chain (natF n) i d

/-- The `H i` and the root vectors span. -/
theorem span_rootVectors_eq_top : Submodule.span ℂ (Set.range (natH n) ∪
    ((Set.range fun q : ℕ × ℕ => posVec n q.1 q.2) ∪
      Set.range fun q : ℕ × ℕ => negVec n q.1 q.2)) = ⊤ := by
  set W := Submodule.span ℂ (Set.range (natH n) ∪
    ((Set.range fun q : ℕ × ℕ => posVec n q.1 q.2) ∪
      Set.range fun q : ℕ × ℕ => negVec n q.1 q.2)) with hW
  have R := chevalleyRelations_serre (CartanMatrix.A n)
  have hH : ∀ i, natH n i ∈ W := fun i => Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hP : ∀ i d, posVec n i d ∈ W := fun i d =>
    Submodule.subset_span (Or.inr (Or.inl ⟨(i, d), rfl⟩))
  have hN : ∀ i d, negVec n i d ∈ W := fun i d =>
    Submodule.subset_span (Or.inr (Or.inr ⟨(i, d), rfl⟩))
  have hHE : ∀ l i, ∃ c : ℂ, ⁅natH n l, natE n i⁆ = c • natE n i := fun l i => by
    unfold natH natE
    split_ifs with h1 h2
    · exact ⟨_, (R.lie_H_E _ _).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm⟩
    all_goals exact ⟨0, by simp⟩
  have hHF : ∀ l i, ∃ c : ℂ, ⁅natH n l, natF n i⁆ = c • natF n i := fun l i => by
    unfold natH natF
    split_ifs with h1 h2
    · exact ⟨_, (R.lie_H_F _ _).trans (by rw [← Int.cast_smul_eq_zsmul ℂ, neg_smul])⟩
    all_goals exact ⟨0, by simp⟩
  have hEF : ∀ l i, ⁅natE n l, natF n i⁆ ∈ Submodule.span ℂ (Set.range (natH n)) := fun l i => by
    unfold natE natF
    split_ifs with h1 h2
    · rw [R.lie_E_F]
      split_ifs
      · exact Submodule.subset_span ⟨l, dif_pos h1⟩
      · exact zero_mem _
    all_goals simp
  have hFE : ∀ l i, ⁅natF n l, natE n i⁆ ∈ Submodule.span ℂ (Set.range (natH n)) :=
    fun l i => by rw [← lie_skew]; exact neg_mem (hEF i l)
  refine serre_eq_top_of_lie_mem _ W (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (fun i => ?_) fun i => ?_
  · simpa [natH] using hH i
  · simpa [chain, natE] using hP i 0
  · simpa [chain, natF] using hN i 0
  all_goals intro w hw; refine ChevalleyRelations.lie_mem_of_mem_span ?_ hw
  · rintro _ (⟨j, rfl⟩ | ⟨⟨j, d⟩, rfl⟩ | ⟨⟨j, d⟩, rfl⟩)
    · unfold natH
      split_ifs <;> simp [R.lie_H_H]
    · obtain ⟨c, hc⟩ := exists_lie_chain_eq_smul (fun k => hHE i k) d j
      rw [show serreH (CartanMatrix.A n) i = natH n i by simp [natH], hc]
      exact W.smul_mem c (hP j d)
    · obtain ⟨c, hc⟩ := exists_lie_chain_eq_smul (fun k => hHF i k) d j
      rw [show serreH (CartanMatrix.A n) i = natH n i by simp [natH], hc]
      exact W.smul_mem c (hN j d)
  · rw [show serreE (CartanMatrix.A n) i = natE n i by simp [natE]]
    rintro _ (⟨j, rfl⟩ | ⟨⟨j, d⟩, rfl⟩ | ⟨⟨j, d⟩, rfl⟩)
    · obtain ⟨c, hc⟩ := hHE j i
      rw [← lie_skew, hc]
      exact W.neg_mem (W.smul_mem c (hP i 0))
    · exact Submodule.span_mono (fun z hz => Or.inr (Or.inl hz))
        ((isTypeAFamily_natE n).lie_chain_mem i j d)
    · exact Submodule.span_mono (Set.union_subset_union_right _ Set.subset_union_right)
        ((isTypeAFamily_natF n).lie_opposite_chain_mem hHF hEF d j i)
  · rw [show serreF (CartanMatrix.A n) i = natF n i by simp [natF]]
    rintro _ (⟨j, rfl⟩ | ⟨⟨j, d⟩, rfl⟩ | ⟨⟨j, d⟩, rfl⟩)
    · obtain ⟨c, hc⟩ := hHF j i
      rw [← lie_skew, hc]
      exact W.neg_mem (W.smul_mem c (hN i 0))
    · exact Submodule.span_mono (Set.union_subset_union_right _ Set.subset_union_left)
        ((isTypeAFamily_natE n).lie_opposite_chain_mem hHE hFE d j i)
    · exact Submodule.span_mono (fun z hz => Or.inr (Or.inr hz))
        ((isTypeAFamily_natF n).lie_chain_mem i j d)

/-! ### Matrix units indexed by natural numbers -/

/-- The matrix with entry one in row `i` and column `j`; zero if they are out of range. -/
def unit (i j : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun a b => if a.val = i ∧ b.val = j then 1 else 0

/-- The product of two matrix units. -/
theorem unit_mul (i j k l : ℕ) :
    unit n i j * unit n k l = if j = k ∧ j ≤ n then unit n i l else 0 := by
  ext a c
  simp only [unit, Matrix.mul_apply, Matrix.of_apply]
  by_cases h : j = k ∧ j ≤ n
  · obtain ⟨rfl, hj⟩ := h
    rw [if_pos ⟨rfl, hj⟩, Finset.sum_eq_single ⟨j, by omega⟩]
    · by_cases ha : a.val = i <;> simp [ha]
    · intro b _ hb
      rw [if_neg (fun h => hb (Fin.ext h.2)), zero_mul]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : a.val = i ∧ b.val = j
    · rw [if_neg (fun hk : b.val = k ∧ c.val = l => h ⟨hb.2.symm.trans hk.1, by omega⟩),
        mul_zero]
    · rw [if_neg hb, zero_mul]

/-- A matrix unit out of range is zero. -/
theorem unit_eq_zero {i j : ℕ} (h : n < i ∨ n < j) : unit n i j = 0 := by
  ext a b
  simp only [unit, Matrix.of_apply, Matrix.zero_apply]
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  omega

/-- The image of `H i`. -/
def diagVec (i : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := unit n i i - unit n (i + 1) (i + 1)

/-! ### The map to matrices -/

/-- Matrix units are eigenvectors of the commutator with `diagVec n i`. -/
theorem diagVec_comm_unit {i a b : ℕ} (hi : i < n) (hb : b ≤ n) :
    diagVec n i * unit n a b - unit n a b * diagVec n i =
      (((if a = i then 1 else 0) - (if a = i + 1 then 1 else 0) -
        (if b = i then 1 else 0) + (if b = i + 1 then 1 else 0) : ℤ)) • unit n a b := by
  have hl : ∀ k, k ≤ n → unit n k k * unit n a b =
      (if a = k then 1 else 0 : ℤ) • unit n a b := fun k hk => by
    rw [unit_mul]
    by_cases h : a = k
    · subst h; simp [hk]
    · rw [if_neg (by omega), if_neg h, zero_smul]
  have hr : ∀ k, k ≤ n → unit n a b * unit n k k =
      (if b = k then 1 else 0 : ℤ) • unit n a b := fun k _ => by
    rw [unit_mul]
    by_cases h : b = k
    · subst h; simp [hb]
    · rw [if_neg (by omega), if_neg h, zero_smul]
  rw [diagVec, sub_mul, mul_sub, hl i (by omega), hl (i + 1) (by omega), hr i (by omega),
    hr (i + 1) (by omega), ← sub_smul, ← sub_smul, ← sub_smul]
  congr 1
  ring

/-- The matrices `e (i, i+1)`, `e (i+1, i)` and `e (i, i) - e (i+1, i+1)` satisfy the relations. -/
theorem exists_toMatrix : ∃ φ : Sl n →ₗ[ℂ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
    (∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) ∧
      (∀ i : Fin n, φ (serreH (CartanMatrix.A n) i) = diagVec n i) ∧
        (∀ i : Fin n, φ (serreE (CartanMatrix.A n) i) = unit n i (i + 1)) ∧
          ∀ i : Fin n, φ (serreF (CartanMatrix.A n) i) = unit n (i + 1) i := by
  have hpow : ∀ i j : Fin n, (-CartanMatrix.A n i j).toNat =
      if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 := fun i j => by
    rw [cartanA_apply]
    split_ifs with h1 h2 h3 <;> simp_all
  refine exists_serre_lift (CartanMatrix.A n) (fun i => diagVec n i)
    (fun i => unit n i (i + 1)) (fun i => unit n (i + 1) i) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intro i j <;> have := i.isLt <;> have := j.isLt
  · have h := fun a => diagVec_comm_unit n (i := i.val) (a := a) (b := a) i.isLt
    have h1 := h j.val (by omega)
    have h2 := h (j.val + 1) (by omega)
    change _ * (unit n j j - unit n (j + 1) (j + 1)) - (unit n j j - unit n (j + 1) (j + 1)) * _ = 0
    rw [mul_sub, sub_mul, sub_sub_sub_comm, h1, h2]
    simp
  · simp only [diagVec, unit_mul]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, if_pos ⟨rfl, by omega⟩, if_pos ⟨rfl, by omega⟩]
    · rw [if_neg h, if_neg fun hh => h (Fin.ext (by omega)),
        if_neg fun hh => h (Fin.ext (by omega)), sub_zero]
  · rw [cartanA_apply, diagVec_comm_unit n i.isLt (by omega)]
    simp only [Fin.ext_iff]
    congr 1
    split_ifs <;> omega
  · rw [cartanA_apply, diagVec_comm_unit n i.isLt (by omega), ← neg_zsmul]
    simp only [Fin.ext_iff]
    congr 1
    split_ifs <;> omega
  · rw [hpow]
    by_cases h : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · rw [if_pos h, Function.iterate_one]
      simp only [unit_mul, mul_sub, sub_mul, mul_ite, ite_mul, mul_zero, zero_mul]
      split_ifs <;> (try omega) <;> simp
    · rw [if_neg h, Function.iterate_zero, id_eq]
      simp only [unit_mul]
      split_ifs <;> first | omega | simp
  · rw [hpow]
    by_cases h : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · rw [if_pos h, Function.iterate_one]
      simp only [unit_mul, mul_sub, sub_mul, mul_ite, ite_mul, mul_zero, zero_mul]
      split_ifs <;> (try omega) <;> simp
    · rw [if_neg h, Function.iterate_zero, id_eq]
      simp only [unit_mul]
      split_ifs <;> first | omega | simp

/-- The map of the Lie algebra of type `A_n` to matrices with `E i ↦ e (i, i + 1)` and
`F i ↦ e (i + 1, i)`. -/
def toMatrix : Sl n →ₗ[ℂ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (exists_toMatrix n).choose

/-- `toMatrix` takes brackets to commutators. -/
theorem toMatrix_lie (x y : Sl n) :
    toMatrix n ⁅x, y⁆ = toMatrix n x * toMatrix n y - toMatrix n y * toMatrix n x :=
  (exists_toMatrix n).choose_spec.1 x y

/-- The values of `toMatrix` on the generators. -/
theorem toMatrix_gen (i : Fin n) :
    toMatrix n (serreH (CartanMatrix.A n) i) = diagVec n i ∧
      toMatrix n (serreE (CartanMatrix.A n) i) = unit n i (i + 1) ∧
        toMatrix n (serreF (CartanMatrix.A n) i) = unit n (i + 1) i :=
  ⟨(exists_toMatrix n).choose_spec.2.1 i, (exists_toMatrix n).choose_spec.2.2.1 i,
    (exists_toMatrix n).choose_spec.2.2.2 i⟩

/-- The image of a positive root vector. -/
theorem toMatrix_posVec : ∀ d i, toMatrix n (posVec n i d) = unit n i (i + d + 1)
  | 0, i => by
    by_cases h : i < n
    · simpa [posVec, chain, natE, h] using (toMatrix_gen n ⟨i, h⟩).2.1
    · rw [unit_eq_zero n (by omega)]
      simp [posVec, chain, natE, h]
  | d + 1, i => by
    rw [show posVec n i (d + 1) = ⁅natE n i, posVec n (i + 1) d⁆ from rfl, toMatrix_lie,
      toMatrix_posVec d (i + 1), show toMatrix n (natE n i) = _ from toMatrix_posVec 0 i, unit_mul,
      unit_mul, if_neg (c := i + 1 + d + 1 = i ∧ _) (by omega), sub_zero]
    split_ifs with h
    · congr 1; omega
    · rw [unit_eq_zero n (by omega)]

/-- The image of a negative root vector. -/
theorem toMatrix_negVec : ∀ d i,
    toMatrix n (negVec n i d) = (-1 : ℂ) ^ d • unit n (i + d + 1) i
  | 0, i => by
    by_cases h : i < n
    · simpa [negVec, chain, natF, h] using (toMatrix_gen n ⟨i, h⟩).2.2
    · rw [unit_eq_zero n (by omega)]
      simp [negVec, chain, natF, h]
  | d + 1, i => by
    have h0 : toMatrix n (natF n i) = unit n (i + 1) i := by
      simpa [negVec, chain] using toMatrix_negVec 0 i
    rw [show negVec n i (d + 1) = ⁅natF n i, negVec n (i + 1) d⁆ from rfl, toMatrix_lie,
      toMatrix_negVec d (i + 1), h0, mul_smul_comm, smul_mul_assoc, unit_mul, unit_mul,
      if_neg (c := i = i + 1 + d + 1 ∧ _) (by omega), smul_zero, zero_sub, pow_succ', neg_one_mul,
      neg_smul]
    split_ifs with h
    · congr 3; omega
    · rw [unit_eq_zero n (i := i + (d + 1) + 1) (j := i) (by omega)]

/-! ### The inverse map -/

/-- The entry in row `i` and column `j`; zero out of range. -/
def entry (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i j : ℕ) : ℂ :=
  if h : i ≤ n ∧ j ≤ n then M ⟨i, by omega⟩ ⟨j, by omega⟩ else 0

/-- The sum of the diagonal entries up to `l`. -/
def diagSum (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (l : ℕ) : ℂ :=
  ∑ a ∈ Finset.range (l + 1), entry n M a a

/-- A left inverse of `toMatrix`. -/
def ofMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ[ℂ] Sl n where
  toFun M := (∑ l ∈ Finset.range n, diagSum n M l • natH n l) +
    ∑ i ∈ Finset.range n, ∑ d ∈ Finset.range n,
      (entry n M i (i + d + 1) • posVec n i d +
        ((-1 : ℂ) ^ d * entry n M (i + d + 1) i) • negVec n i d)
  map_add' M N := by
    have he : ∀ i j, entry n (M + N) i j = entry n M i j + entry n N i j := fun i j => by
      unfold entry; split_ifs <;> simp
    simp only [diagSum, he, Finset.sum_add_distrib, add_smul, mul_add]
    abel
  map_smul' c M := by
    have he : ∀ i j, entry n (c • M) i j = c * entry n M i j := fun i j => by
      unfold entry; split_ifs <;> simp
    simp only [diagSum, he, ← Finset.mul_sum, mul_smul, RingHom.id_apply, smul_add,
      Finset.smul_sum, mul_left_comm _ c]

/-- The value of `ofMatrix`. -/
theorem ofMatrix_apply (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ofMatrix n M = (∑ l ∈ Finset.range n, diagSum n M l • natH n l) +
      ∑ i ∈ Finset.range n, ∑ d ∈ Finset.range n,
        (entry n M i (i + d + 1) • posVec n i d +
          ((-1 : ℂ) ^ d * entry n M (i + d + 1) i) • negVec n i d) := rfl

/-- The entries of a matrix unit. -/
theorem entry_unit {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (a b : ℕ) :
    entry n (unit n i j) a b = if a = i ∧ b = j then 1 else 0 := by
  unfold entry unit
  split_ifs <;> simp_all

/-- `ofMatrix` takes a matrix unit above the diagonal to its root vector. -/
theorem ofMatrix_unit_upper {i d : ℕ} (h : i + d < n) :
    ofMatrix n (unit n i (i + d + 1)) = posVec n i d := by
  have he := entry_unit n (show i ≤ n by omega) (show i + d + 1 ≤ n by omega)
  rw [ofMatrix_apply, Finset.sum_eq_zero (s := Finset.range n) fun l _ => by
    rw [diagSum, Finset.sum_eq_zero fun a _ => by rw [he, if_neg (by omega)], zero_smul],
    zero_add, Finset.sum_eq_single i, Finset.sum_eq_single d]
  · rw [he, if_pos ⟨rfl, rfl⟩, he, if_neg (by omega)]
    simp
  · intro d' _ hd
    rw [he, if_neg (by omega), he, if_neg (by omega)]
    simp
  · intro hd; simp at hd; omega
  · intro i' _ hi
    refine Finset.sum_eq_zero fun d' _ => ?_
    rw [he, if_neg (by omega), he, if_neg (by omega)]
    simp
  · intro hi; simp at hi; omega

/-- `ofMatrix` takes a matrix unit below the diagonal to its root vector, up to the sign. -/
theorem ofMatrix_unit_lower {i d : ℕ} (h : i + d < n) :
    ofMatrix n (unit n (i + d + 1) i) = (-1 : ℂ) ^ d • negVec n i d := by
  have he := entry_unit n (show i + d + 1 ≤ n by omega) (show i ≤ n by omega)
  rw [ofMatrix_apply, Finset.sum_eq_zero (s := Finset.range n) fun l _ => by
    rw [diagSum, Finset.sum_eq_zero fun a _ => by rw [he, if_neg (by omega)], zero_smul],
    zero_add, Finset.sum_eq_single i, Finset.sum_eq_single d]
  · rw [he, if_neg (by omega), he, if_pos ⟨rfl, rfl⟩]
    simp
  · intro d' _ hd
    rw [he, if_neg (by omega), he, if_neg (by omega)]
    simp
  · intro hd; simp at hd; omega
  · intro i' _ hi
    refine Finset.sum_eq_zero fun d' _ => ?_
    rw [he, if_neg (by omega), he, if_neg (by omega)]
    simp
  · intro hi; simp at hi; omega

/-- `ofMatrix` is a left inverse of `toMatrix`. -/
theorem ofMatrix_toMatrix (x : Sl n) : ofMatrix n (toMatrix n x) = x := by
  suffices h : (ofMatrix n).comp (toMatrix n) = LinearMap.id from LinearMap.congr_fun h x
  have hE0 : ∀ i, n ≤ i → natE n i = 0 := fun i hi => dif_neg (by omega)
  have hF0 : ∀ i, n ≤ i → natF n i = 0 := fun i hi => dif_neg (by omega)
  refine LinearMap.ext_on (span_rootVectors_eq_top n) ?_
  rintro _ (⟨l, rfl⟩ | ⟨⟨i, d⟩, rfl⟩ | ⟨⟨i, d⟩, rfl⟩) <;>
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
  · by_cases hl : l < n
    · rw [show natH n l = serreH (CartanMatrix.A n) ⟨l, hl⟩ from dif_pos hl,
        (toMatrix_gen n ⟨l, hl⟩).1, diagVec, map_sub, ofMatrix_apply, ofMatrix_apply]
      have h1 := entry_unit n (show l ≤ n by omega) (show l ≤ n by omega)
      have h2 := entry_unit n (show l + 1 ≤ n by omega) (show l + 1 ≤ n by omega)
      have z1 : ∀ i d : ℕ, entry n (unit n l l) i (i + d + 1) = 0 ∧
          entry n (unit n l l) (i + d + 1) i = 0 := fun i d =>
        ⟨by rw [h1, if_neg (by omega)], by rw [h1, if_neg (by omega)]⟩
      have z2 : ∀ i d : ℕ, entry n (unit n (l + 1) (l + 1)) i (i + d + 1) = 0 ∧
          entry n (unit n (l + 1) (l + 1)) (i + d + 1) i = 0 := fun i d =>
        ⟨by rw [h2, if_neg (by omega)], by rw [h2, if_neg (by omega)]⟩
      simp only [(z1 _ _).1, (z1 _ _).2, (z2 _ _).1, (z2 _ _).2, zero_smul, mul_zero, add_zero,
        Finset.sum_const_zero, ← Finset.sum_sub_distrib, ← sub_smul, diagSum]
      rw [Finset.sum_eq_single l]
      · rw [Finset.sum_eq_single l]
        · rw [h1, h2, if_pos ⟨rfl, rfl⟩, if_neg (by omega), sub_zero, one_smul, natH,
            dif_pos hl]
        · intro a _ ha
          rw [h1, h2, if_neg (by omega)]
          simp at *
          omega
        · simp
      · intro a _ ha
        simp only [h1, h2, and_self, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_range]
        split_ifs <;> (try omega) <;> simp
      · simp [hl]
    · simp [natH, hl]
  · rw [toMatrix_posVec]
    by_cases h : i + d < n
    · exact ofMatrix_unit_upper n h
    · rw [unit_eq_zero n (by omega), map_zero]
      exact (chain_eq_zero hE0 d i (by omega)).symm
  · rw [toMatrix_negVec, map_smul]
    by_cases h : i + d < n
    · rw [ofMatrix_unit_lower n h, smul_smul, ← mul_pow]
      simp
    · rw [unit_eq_zero n (by omega), map_zero, smul_zero]
      exact (chain_eq_zero hF0 d i (by omega)).symm

/-- `toMatrix` is injective. -/
theorem toMatrix_injective : Function.Injective (toMatrix n) :=
  Function.LeftInverse.injective (ofMatrix_toMatrix n)

/-- The images have trace zero. -/
theorem trace_toMatrix (x : Sl n) : Matrix.trace (toMatrix n x) = 0 := by
  have h : x ∈ LinearMap.ker ((Matrix.traceLinearMap (Fin (n + 1)) ℂ ℂ).comp (toMatrix n)) := by
    have hu : ∀ i j : ℕ, i ≤ n → Matrix.trace (unit n i j) = if i = j then 1 else 0 :=
      fun i j hi => by
        rw [Matrix.trace, Finset.sum_eq_single ⟨i, by omega⟩]
        · simp [unit, Matrix.diag]
        · intro b _ hb
          simp [unit, Matrix.diag]
          exact fun h => absurd (Fin.ext h) hb
        · simp
    refine (?_ : LinearMap.ker ((Matrix.traceLinearMap (Fin (n + 1)) ℂ ℂ).comp (toMatrix n)) = ⊤).ge
      Submodule.mem_top
    refine serre_eq_top _ _ (fun i => ?_) (fun i => ?_) (fun i => ?_) fun a _ b _ => ?_
    all_goals simp only [LinearMap.mem_ker, LinearMap.comp_apply, Matrix.traceLinearMap_apply]
    · rw [(toMatrix_gen n i).1, diagVec, Matrix.trace_sub, hu _ _ (by omega), hu _ _ (by omega)]
      simp
    · rw [(toMatrix_gen n i).2.1, hu _ _ (by omega)]
      simp
    · rw [(toMatrix_gen n i).2.2, hu _ _ (by omega)]
      simp
    · rw [toMatrix_lie, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  simpa using h

/-- Every matrix of trace zero is the image of its value under `ofMatrix`. -/
theorem toMatrix_ofMatrix {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hM : Matrix.trace M = 0) :
    toMatrix n (ofMatrix n M) = M := by
  have hpos := toMatrix_posVec n
  have hneg := toMatrix_negVec n
  ext a b
  rw [ofMatrix_apply]
  simp only [map_add, map_sum, map_smul, hpos, hneg, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_smul, smul_eq_mul]
  have hh : ∀ l ∈ Finset.range n, diagSum n M l * toMatrix n (natH n l) a b =
      diagSum n M l * (unit n l l a b - unit n (l + 1) (l + 1) a b) := fun l hl => by
    rw [natH, dif_pos (Finset.mem_range.1 hl), (toMatrix_gen n _).1]
    rfl
  rw [Finset.sum_congr rfl hh]
  have hM' : ∀ a b : Fin (n + 1), entry n M a b = M a b := fun a b => by
    rw [entry, dif_pos ⟨by omega, by omega⟩]
  have hsign : ∀ d (x : ℂ), (-1 : ℂ) ^ d * x * (-1) ^ d = x := fun d x => by
    rw [mul_comm, ← mul_assoc, ← mul_pow]; simp
  simp only [hsign, unit, Matrix.of_apply]
  rcases Nat.lt_trichotomy a.val b.val with hab | hab | hab
  · rw [Finset.sum_eq_zero (s := Finset.range n) fun l _ => by
        rw [if_neg (by omega), if_neg (by omega)]; simp,
      zero_add, Finset.sum_eq_single a.val, Finset.sum_eq_single (b.val - a.val - 1)]
    · rw [if_pos (by omega), if_neg (by omega)]
      simp [show a.val + (b.val - a.val - 1) + 1 = b.val by omega, hM']
    · intro d _ hd
      rw [if_neg (by omega), if_neg (by omega)]; simp
    · simp; omega
    · intro i _ hi
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [if_neg (by omega), if_neg (by omega)]; simp
    · simp; omega
  · obtain rfl : a = b := Fin.ext hab
    rw [Finset.sum_eq_zero (s := Finset.range n) (f := fun i => ∑ d ∈ Finset.range n, _)
      fun i _ => Finset.sum_eq_zero fun d _ => by
        rw [if_neg (by omega), if_neg (by omega)]; simp, add_zero]
    simp only [and_self, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_range]
    have htr : ∑ i ∈ Finset.range (n + 1), entry n M i i = 0 := by
      rw [← hM, Matrix.trace, ← Fin.sum_univ_eq_sum_range (fun i => entry n M i i) (n + 1)]
      exact Finset.sum_congr rfl fun c _ => hM' c c
    rcases Nat.eq_zero_or_pos a.val with h0 | h0
    · rw [Finset.sum_eq_zero (s := Finset.range n) (f := fun l => if a.val = l + 1 then _ else _)
        fun l _ => if_neg (by omega), sub_zero]
      split_ifs with h
      · simp [diagSum, h0, ← hM']
      · have hn : n = 0 := by omega
        rw [Finset.sum_eq_single 0 (fun i hi hi0 => absurd (Finset.mem_range.1 hi) (by omega))
          (by simp)] at htr
        simpa [← hM', h0] using htr.symm
    · rw [Finset.sum_eq_single (a.val - 1) (f := fun l => if a.val = l + 1 then _ else _)
        (fun l _ hl => if_neg (by omega)) (fun hl => if_neg (by simp at hl; omega)),
        if_pos (show a.val = a.val - 1 + 1 by omega)]
      split_ifs with h
      · simp [diagSum, Finset.sum_range_succ _ a.val, show a.val - 1 + 1 = a.val by omega, hM']
      · have ha : a.val = n := by omega
        rw [Finset.sum_range_succ, show Finset.range n = Finset.range a.val by rw [ha],
          show entry n M n n = entry n M a.val a.val by rw [ha]] at htr
        rw [diagSum, show a.val - 1 + 1 = a.val by omega, ← hM']
        linear_combination -htr
  · rw [Finset.sum_eq_zero (s := Finset.range n) fun l _ => by
        rw [if_neg (by omega), if_neg (by omega)]; simp,
      zero_add, Finset.sum_eq_single b.val, Finset.sum_eq_single (a.val - b.val - 1)]
    · rw [if_neg (by omega), if_pos (by omega)]
      simp [show b.val + (a.val - b.val - 1) + 1 = a.val by omega, hM']
    · intro d _ hd
      rw [if_neg (by omega), if_neg (by omega)]; simp
    · simp; omega
    · intro i _ hi
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [if_neg (by omega), if_neg (by omega)]; simp
    · simp; omega

/-- **The Lie algebra of type `A_n` is the Lie algebra of trace-zero matrices.** -/
theorem exists_toMatrix_eq {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hM : Matrix.trace M = 0) : ∃ x, toMatrix n x = M :=
  ⟨ofMatrix n M, toMatrix_ofMatrix n hM⟩

/-! ### The nilradicals -/

/-- `M` is zero below the diagonal `k` steps above the main one: it lies in the `k`-th term of the
filtration of the upper triangular matrices. -/
def IsUpperBy {N : ℕ} (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ a b : Fin N, b.val < a.val + k → M a b = 0

/-- The filtration is multiplicative. -/
theorem IsUpperBy.mul {N k l : ℕ} {M M' : Matrix (Fin N) (Fin N) ℂ} (h : IsUpperBy k M)
    (h' : IsUpperBy l M') : IsUpperBy (k + l) (M * M') := fun a c hc => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rcases Nat.lt_or_ge b.val (a.val + k) with hb | hb
  · rw [h a b hb, zero_mul]
  · rw [h' b c (by omega), mul_zero]

/-- The filtration decreases. -/
theorem IsUpperBy.mono {N k l : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (h : IsUpperBy k M)
    (hl : l ≤ k) : IsUpperBy l M := fun a b hb => h a b (by omega)

/-- **`𝔫₊` consists of the strictly upper triangular matrices.** -/
theorem mem_posNilradical_iff (x : Sl n) :
    x ∈ posNilradical (CartanMatrix.A n) ↔ IsUpperBy 1 (toMatrix n x) := by
  constructor
  · intro hx
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      intro a b hab
      simp [(toMatrix_gen n i).2.1, unit]
      omega
    | zero => simp [IsUpperBy]
    | add y z _ _ hy hz => intro a b h; simp [hy a b h, hz a b h]
    | smul c y _ hy => intro a b h; simp [hy a b h]
    | lie y z _ _ hy hz =>
      intro a b h
      simp [toMatrix_lie, (hy.mul hz).mono (l := 1) (by omega) a b h,
        (hz.mul hy).mono (l := 1) (by omega) a b h]
  · intro h
    rw [← ofMatrix_toMatrix n x, ofMatrix_apply]
    have hpos : ∀ d i, posVec n i d ∈ posNilradical (CartanMatrix.A n) := by
      intro d
      induction d with
      | zero =>
        intro i
        unfold posVec chain natE
        split_ifs
        · exact LieSubalgebra.subset_lieSpan ⟨_, rfl⟩
        · exact zero_mem _
      | succ d ih =>
        intro i
        refine (posNilradical _).lie_mem ?_ (ih (i + 1))
        unfold natE
        split_ifs
        · exact LieSubalgebra.subset_lieSpan ⟨_, rfl⟩
        · exact zero_mem _
    have hz : ∀ i j, j ≤ i → entry n (toMatrix n x) i j = 0 := fun i j hij => by
      unfold entry
      split_ifs
      · exact h _ _ (by simp; omega)
      · rfl
    refine add_mem (sum_mem fun l _ => ?_) (sum_mem fun i _ => sum_mem fun d _ => ?_)
    · simp [diagSum, hz _ _ le_rfl]
    · rw [hz (i + d + 1) i (by omega), mul_zero, zero_smul, add_zero]
      exact SMulMemClass.smul_mem _ (hpos d i)

/-- **`𝔫₋` consists of the strictly lower triangular matrices.** -/
theorem mem_negNilradical_iff (x : Sl n) :
    x ∈ negNilradical (CartanMatrix.A n) ↔ IsUpperBy 1 (toMatrix n x).transpose := by
  constructor
  · intro hx
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      intro a b hab
      simp [(toMatrix_gen n i).2.2, unit]
      omega
    | zero => simp [IsUpperBy]
    | add y z _ _ hy hz =>
      intro a b h
      have := hy a b h
      have := hz a b h
      simp_all
    | smul c y _ hy =>
      intro a b h
      have := hy a b h
      simp_all
    | lie y z _ _ hy hz =>
      intro a b h
      rw [toMatrix_lie, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.sub_apply, (hy.mul hz).mono (l := 1) (by omega) a b h,
        (hz.mul hy).mono (l := 1) (by omega) a b h, sub_zero]
  · intro h
    rw [← ofMatrix_toMatrix n x, ofMatrix_apply]
    have hneg : ∀ d i, negVec n i d ∈ negNilradical (CartanMatrix.A n) := by
      intro d
      induction d with
      | zero =>
        intro i
        unfold negVec chain natF
        split_ifs
        · exact LieSubalgebra.subset_lieSpan ⟨_, rfl⟩
        · exact zero_mem _
      | succ d ih =>
        intro i
        refine (negNilradical _).lie_mem ?_ (ih (i + 1))
        unfold natF
        split_ifs
        · exact LieSubalgebra.subset_lieSpan ⟨_, rfl⟩
        · exact zero_mem _
    have hz : ∀ i j, i ≤ j → entry n (toMatrix n x) i j = 0 := fun i j hij => by
      unfold entry
      split_ifs with hh
      · exact h ⟨j, by omega⟩ ⟨i, by omega⟩ (by simp; omega)
      · rfl
    refine add_mem (sum_mem fun l _ => ?_) (sum_mem fun i _ => sum_mem fun d _ => ?_)
    · simp [diagSum, hz _ _ le_rfl]
    · rw [hz i (i + d + 1) (by omega), zero_smul, zero_add]
      exact SMulMemClass.smul_mem _ (hneg d i)

end FurtherTheory.DualPoissonTypeA

end
