import Canon.Lemmas.Lie.TwistedRMatrix.Weights

/-!
# Obtuse families in a torus

A finite family in the torus of a periodic grading is obtuse when it pairs rationally with the
weights, its different members have a nonpositive pairing, and it does not split into orthogonal
parts. The coefficients of a rational relation of such a family have one strict sign. So the
members, taken with degrees on which an additive function is positive, are linearly independent.

## Main definitions

* `LieAlgebra.IsObtuseFamily`: the obtuse families.

## Main results

* `LieAlgebra.IsObtuseFamily.forall_pos_or_neg`: the coefficients of a relation.
* `LieAlgebra.IsObtuseFamily.linearIndependent_pair`: the members with their degrees.
* `LieAlgebra.IsObtuseFamily.exists_apply_eq`: values on the members with their degrees.
-/

noncomputable section

open Module

namespace LieAlgebra

variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  {N : ℕ} {V : ℤ → Submodule K L} {h : LieSubalgebra K L} {γ : ι → L}

/-- A family in the torus with rational pairings with the weights and nonpositive ones of different
members, not the union of two orthogonal parts. -/
structure IsObtuseFamily (N : ℕ) (V : ℤ → Submodule K L) (h : LieSubalgebra K L) (γ : ι → L) :
    Prop where
  torus : IsLoopTorus N V h
  mem : ∀ i, γ i ∈ h
  exists_rat : ∀ i s n, IsLoopWeight V h s n → ∃ q : ℚ, killingForm K L s (γ i) = q
  exists_rat_self : ∀ i, ∃ q : ℚ, killingForm K L (γ i) (γ i) = q
  exists_rat_nonpos : ∀ i j, i ≠ j → ∃ q : ℚ, q ≤ 0 ∧ killingForm K L (γ i) (γ j) = q
  eq_univ : ∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ j ∉ S, killingForm K L (γ i) (γ j) = 0) →
    S = Set.univ

namespace IsObtuseFamily

variable [FiniteDimensional K L] [IsAlgClosed K] [IsKilling K L] [CharZero K] [Fintype ι]
  (hγ : IsObtuseFamily N V h γ)
include hγ

/-- A rational combination of the family with a nonpositive norm is zero. -/
theorem sum_eq_zero_of_norm {c : ι → ℚ} {q : ℚ} (hq : q ≤ 0)
    (hc : killingForm K L (∑ i, (c i : K) • γ i) (∑ i, (c i : K) • γ i) = q) :
    ∑ i, (c i : K) • γ i = 0 := by
  obtain ⟨r, hr0, hr, hr1⟩ := hγ.torus.exists_rat_killingForm_self
    (x := ∑ i, (c i : K) • γ i) (sum_mem fun i _ ↦ h.smul_mem _ (hγ.mem i)) fun s m hs ↦ by
      choose q hq using fun i ↦ hγ.exists_rat i s m hs
      exact ⟨∑ i, c i * q i, by simp [map_sum, hq]⟩
  have hqr : q = r := by exact_mod_cast hc.symm.trans hr
  exact hr1 (le_antisymm (hqr ▸ hq) hr0)

omit [FiniteDimensional K L] [IsAlgClosed K] [IsKilling K L] [CharZero K] [Fintype ι] in
/-- The pairings of the family are rational, and nonpositive off the diagonal. -/
theorem exists_matrix : ∃ q : ι → ι → ℚ, (∀ i j, killingForm K L (γ i) (γ j) = q i j) ∧
    ∀ i j, i ≠ j → q i j ≤ 0 := by
  have hex : ∀ i j, ∃ q : ℚ, killingForm K L (γ i) (γ j) = q ∧ (i ≠ j → q ≤ 0) := fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · obtain ⟨q, hq⟩ := hγ.exists_rat_self i
      exact ⟨q, hq, fun h ↦ absurd rfl h⟩
    · obtain ⟨q, hq0, hq⟩ := hγ.exists_rat_nonpos i j hij
      exact ⟨q, hq, fun _ ↦ hq0⟩
  choose q hq hq0 using hex
  exact ⟨q, hq, hq0⟩

omit [FiniteDimensional K L] [IsAlgClosed K] [IsKilling K L] in
/-- A nonnegative relation is zero or has positive coefficients. -/
theorem forall_pos_of_nonneg {c : ι → ℚ} (hc0 : ∀ i, 0 ≤ c i) (hc : ∑ i, (c i : K) • γ i = 0) :
    (∀ i, 0 < c i) ∨ ∀ i, c i = 0 := by
  refine or_iff_not_imp_right.2 fun hne i ↦ ?_
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨q, hq, hq0⟩ := hγ.exists_matrix
  have huniv := hγ.eq_univ {i | 0 < c i} ⟨i₀, lt_of_le_of_ne (hc0 i₀) hi₀.symm⟩ fun i hi j hj ↦ by
    have hi : 0 < c i := hi
    have hj : c j = 0 := le_antisymm (not_lt.1 hj) (hc0 j)
    have hsum : ∑ k, c k * q k j = 0 := by
      have h1 := congrArg (fun x ↦ killingForm K L x (γ j)) hc
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hq, map_zero,
        LinearMap.zero_apply, smul_eq_mul] at h1
      exact_mod_cast h1
    have hterm := (Finset.sum_eq_zero_iff_of_nonpos fun k _ ↦ ?_).1 hsum i (Finset.mem_univ i)
    · rw [hq, (mul_eq_zero.1 hterm).resolve_left hi.ne', Rat.cast_zero]
    · rcases eq_or_ne k j with rfl | hkj
      · rw [hj, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (hc0 k) (hq0 k j hkj)
  exact (huniv ▸ Set.mem_univ i : i ∈ {i | 0 < c i})

/-- A rational relation has coefficients of one strict sign. -/
theorem forall_pos_or_neg {c : ι → ℚ} (hc : ∑ i, (c i : K) • γ i = 0) :
    (∀ i, 0 < c i) ∨ (∀ i, c i < 0) ∨ ∀ i, c i = 0 := by
  obtain ⟨q, hq, hq0⟩ := hγ.exists_matrix
  have heq : ∑ i, ((max (c i) 0 : ℚ) : K) • γ i = ∑ i, ((max (-c i) 0 : ℚ) : K) • γ i := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, ← Rat.cast_sub]
    congr 2
    rcases le_total 0 (c i) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
  have hnorm : killingForm K L (∑ i, ((max (c i) 0 : ℚ) : K) • γ i)
      (∑ i, ((max (c i) 0 : ℚ) : K) • γ i) =
        ((∑ j, ∑ i, max (-c j) 0 * (max (c i) 0 * q i j) : ℚ) : K) := by
    nth_rw 2 [heq]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hq, smul_eq_mul,
      Finset.mul_sum]
    push_cast
    rfl
  have hle : ∑ j, ∑ i, max (-c j) 0 * (max (c i) 0 * q i j) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ Finset.sum_nonpos fun i _ ↦ by
      rcases eq_or_ne i j with rfl | hij
      · rcases le_total 0 (c i) with h0 | h0
        · rw [max_eq_right (a := -c i) (by linarith), zero_mul]
        · rw [max_eq_right h0, zero_mul, mul_zero]
      · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hq0 i j hij))
  have h1 := hγ.sum_eq_zero_of_norm hle hnorm
  rcases hγ.forall_pos_of_nonneg (fun i ↦ le_max_right _ _) h1 with h2 | h2
  · exact Or.inl fun i ↦ (lt_max_iff.1 (h2 i)).resolve_right (lt_irrefl 0)
  rcases hγ.forall_pos_of_nonneg (fun i ↦ le_max_right _ _) (heq ▸ h1) with h3 | h3
  · exact Or.inr (Or.inl fun i ↦ by
      have := (lt_max_iff.1 (h3 i)).resolve_right (lt_irrefl 0)
      linarith)
  · refine Or.inr (Or.inr fun i ↦ le_antisymm ?_ ?_)
    · exact (le_max_left _ _).trans (h2 i).le
    · have := (le_max_left (-c i) 0).trans (h3 i).le
      linarith

/-- A rational relation of the members with degrees on which an additive function is positive is
zero. -/
theorem eq_zero_of_pair {n : ι → ℤ} {f : L × ℤ →+ ℚ} (hf : ∀ i, 0 < f (γ i, n i)) {c : ι → ℚ}
    (hc : ∑ i, (c i : K) • γ i = 0) (hn : ∑ i, c i * n i = 0) (i : ι) : c i = 0 := by
  have hsum : ∑ i, c i * f (γ i, n i) = 0 := by
    have h1 : ∀ i, c i * f (γ i, n i) = f ((c i : K) • γ i, 0) + c i * n i * f (0, 1) := fun i ↦ by
      have h2 := map_ratCast_smul (f.comp (AddMonoidHom.inl L ℤ)) K ℚ (c i) (γ i)
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.inl_apply, Rat.cast_id, smul_eq_mul] at h2
      rw [h2, show (γ i, n i) = (γ i, 0) + n i • ((0, 1) : L × ℤ) by ext <;> simp, map_add,
        map_zsmul, zsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_add_distrib, ← Finset.sum_mul, hn, zero_mul,
      add_zero, ← map_sum]
    have : ∑ i, (((c i : K) • γ i, 0) : L × ℤ) = 0 := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum, hc]; rfl
      · rw [Prod.snd_sum, Finset.sum_const_zero]; rfl
    rw [this, map_zero]
  rcases hγ.forall_pos_or_neg hc with h4 | h4 | h4
  · exact absurd hsum (Finset.sum_pos (fun i _ ↦ mul_pos (h4 i) (hf i)) ⟨i, Finset.mem_univ i⟩).ne'
  · exact absurd hsum (Finset.sum_neg (fun i _ ↦ mul_neg_of_neg_of_pos (h4 i) (hf i))
      ⟨i, Finset.mem_univ i⟩).ne
  · exact h4 i

/-- The members with degrees on which an additive function is positive are independent. -/
theorem linearIndependent_pair {n : ι → ℤ} {f : L × ℤ →+ ℚ} (hf : ∀ i, 0 < f (γ i, n i)) :
    LinearIndependent K fun i ↦ ((⟨γ i, hγ.mem i⟩ : h), (n i : K)) := by
  rw [Fintype.linearIndependent_iff]
  intro z hz i
  have h1 : ∑ i, z i • γ i = 0 := by
    have := congrArg (fun p : h × K ↦ (p.1 : L)) hz
    simpa [Prod.fst_sum] using this
  have h2 : ∑ i, z i * n i = 0 := by
    have := congrArg Prod.snd hz
    simpa [Prod.snd_sum] using this
  obtain ⟨q, hq, -⟩ := hγ.exists_matrix
  have hrat : ∀ (φ : Dual ℚ K) (a : K) (r : ℚ), φ (a * r) = φ a * r := fun φ a r ↦ by
    rw [mul_comm a, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  rw [← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro φ
  have hφ : ∀ j, ∑ i, φ (z i) * q i j = 0 := fun j ↦ by
    have h3 := congrArg (fun x ↦ φ (killingForm K L x (γ j))) h1
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hq, map_zero,
      LinearMap.zero_apply, smul_eq_mul, hrat] at h3
    exact h3
  refine hγ.eq_zero_of_pair hf (c := fun i ↦ φ (z i))
    (hγ.sum_eq_zero_of_norm (q := 0) le_rfl ?_) ?_ i
  · simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hq, smul_eq_mul]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).trans Rat.cast_zero.symm
    have := congrArg (Rat.cast (K := K)) (hφ j)
    push_cast at this
    rw [this, mul_zero]
  · have h3 := congrArg φ h2
    rw [map_sum, map_zero] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hrat, Rat.cast_intCast]

/-- An element of the torus and a multiple of the degree have any given values on the members with
degrees on which an additive function is positive. -/
theorem exists_apply_eq {n : ι → ℤ} {f : L × ℤ →+ ℚ} (hf : ∀ i, 0 < f (γ i, n i)) (w : ι → K) :
    ∃ x ∈ h, ∃ a : K, ∀ i, killingForm K L (γ i) x + n i * a = w i := by
  obtain ⟨l, hl⟩ := LinearMap.exists_extend
    ((Basis.span (hγ.linearIndependent_pair hf)).constr K w)
  obtain ⟨x, hx, hlx⟩ := hγ.torus.exists_killingForm_eq (l ∘ₗ LinearMap.inl K h K)
  refine ⟨x, hx, l (0, 1), fun i ↦ ?_⟩
  have h1 := LinearMap.congr_fun hl (Basis.span (hγ.linearIndependent_pair hf) i)
  rw [LinearMap.comp_apply, Basis.constr_basis, Submodule.subtype_apply, Basis.span_apply] at h1
  rw [← h1, LieModule.traceForm_comm, hlx ⟨γ i, hγ.mem i⟩, LinearMap.comp_apply,
    LinearMap.inl_apply, ← smul_eq_mul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

end IsObtuseFamily

end LieAlgebra
