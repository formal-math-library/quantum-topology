/-
The trace form on `sl₂`-triples of complex matrices.
-/
import Canon.Lemmas.Gauge.Su2Triple
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The trace form on `sl₂`-triples of complex matrices

For an `sl₂`-triple `(h, e, f)` of complex matrices the eigenvalues of `h` are integers, of sum
zero when counted with the dimensions of the generalised eigenspaces, and not all zero.  Hence
`tr (h * h)`, the sum of their squares, is an even integer at least `2`.

* `Module.End.exists_trace_eq_sum_finrank_maxGenEigenspace`: over an algebraically closed field,
  the traces of an endomorphism and of its square as sums over the eigenvalues.
* `IsSl2Triple.exists_nat_trace_mul_self`: `tr (h * h) = 2 m` for a positive integer `m`.
* `IsSl2Triple.exists_real_trace_mul_self`: `tr (h * h) = 2 r` with `r` real and `1 ≤ r`.
-/

open Matrix LieModule Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Over an algebraically closed field the traces of an endomorphism `T` of a finite-dimensional
space and of its square are the sums of `d μ` and of `d μ ^ 2` over the finitely many eigenvalues
`μ` of `T`, with `d` the dimension of the generalised eigenspace. -/
theorem Module.End.exists_trace_eq_sum_finrank_maxGenEigenspace {K V : Type*} [Field K]
    [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : Module.End K V) :
    ∃ s : Finset K, (∀ μ ∈ s, T.HasEigenvalue μ) ∧ (∀ μ ∉ s, T.maxGenEigenspace μ = ⊥) ∧
      LinearMap.trace K V T = ∑ μ ∈ s, (finrank K (T.maxGenEigenspace μ) : K) * μ ∧
      LinearMap.trace K V (T * T) = ∑ μ ∈ s, (finrank K (T.maxGenEigenspace μ) : K) * μ ^ 2 := by
  classical
  have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    T.independent_maxGenEigenspace T.iSup_maxGenEigenspace_eq_top
  have h_fin : {μ | T.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep T.independent_maxGenEigenspace
  have hf : ∀ μ, Set.MapsTo T (T.maxGenEigenspace μ) (T.maxGenEigenspace μ) :=
    fun μ ↦ T.mapsTo_maxGenEigenspace_of_comm rfl μ
  have hff : ∀ μ, Set.MapsTo (T * T) (T.maxGenEigenspace μ) (T.maxGenEigenspace μ) :=
    fun μ ↦ (hf μ).comp (hf μ)
  have key1 (μ : K) : LinearMap.trace K _ (T.restrict (hf μ)) =
      (finrank K (T.maxGenEigenspace μ) : K) * μ := by
    have hnil := T.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ
    have := LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent (f := 1)
      (g := T.restrict (hf μ)) μ (Commute.one_left _) hnil
    rw [LinearMap.trace_one] at this
    rw [mul_comm, ← this]
    rfl
  have key2 (μ : K) : LinearMap.trace K _ ((T * T).restrict (hff μ)) =
      (finrank K (T.maxGenEigenspace μ) : K) * μ ^ 2 := by
    have hnil := T.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ
    have := LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent (f := T.restrict (hf μ))
      (g := T.restrict (hf μ)) μ (Commute.refl _) hnil
    rw [key1] at this
    have h2 : (T * T).restrict (hff μ) = T.restrict (hf μ) ∘ₗ T.restrict (hf μ) := rfl
    rw [h2, this]
    ring
  refine ⟨h_fin.toFinset, fun μ hμ ↦ ?_, fun μ hμ ↦ ?_, ?_, ?_⟩
  · have hμ' : T.maxGenEigenspace μ ≠ ⊥ := h_fin.mem_toFinset.mp hμ
    rw [T.maxGenEigenspace_eq] at hμ'
    exact Module.End.hasEigenvalue_of_hasGenEigenvalue hμ'
  · simpa using hμ
  · rw [LinearMap.trace_eq_sum_trace_restrict' hds h_fin hf]
    exact Finset.sum_congr rfl fun μ _ ↦ key1 μ
  · rw [LinearMap.trace_eq_sum_trace_restrict' hds h_fin hff]
    exact Finset.sum_congr rfl fun μ _ ↦ key2 μ

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- In an `sl₂` triple of complex matrices `tr (h * h) = 2 m` for a positive integer `m`: the
eigenvalues of `h` are integers of sum zero (with multiplicities), not all zero, so that the sum
of their squares is even and at least `2`. -/
theorem IsSl2Triple.exists_nat_trace_mul_self {h e f : Matrix n n ℂ} (t : IsSl2Triple h e f) :
    ∃ m : ℕ, 1 ≤ m ∧ (h * h).trace = 2 * m := by
  classical
  set T : Module.End ℂ (n → ℂ) := Matrix.toLinAlgEquiv' h with hT
  have hpow (μ : ℂ) (N : ℕ) (v : n → ℂ) :
      ((T - μ • (1 : Module.End ℂ (n → ℂ))) ^ N) v = ((h - μ • (1 : Matrix n n ℂ)) ^ N) *ᵥ v := by
    rw [← Matrix.toLinAlgEquiv'_apply, map_pow, map_sub, map_smul, map_one]
  obtain ⟨s, hs, hs', htr, htr2⟩ := T.exists_trace_eq_sum_finrank_maxGenEigenspace
  have hint : ∀ μ ∈ s, ∃ z : ℤ, μ = z := by
    intro μ hμ
    obtain ⟨v, hv⟩ := (hs μ hμ).exists_hasEigenvector
    have h1 : ⁅h, v⁆ = μ • v := by
      have := hv.apply_eq_smul
      rwa [hT, Matrix.toLinAlgEquiv'_apply] at this
    exact t.exists_int_of_lie_eq_smul (R := ℂ) hv.2 h1
  choose! k hk using hint
  have hd : ∀ μ ∈ s, 1 ≤ finrank ℂ (T.maxGenEigenspace μ) := by
    intro μ hμ
    obtain ⟨v, hv⟩ := (hs μ hμ).exists_hasEigenvector
    have hv' : v ∈ T.maxGenEigenspace μ := Module.End.eigenspace_le_maxGenEigenspace hv.1
    exact Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v, hv'⟩, fun h0 ↦ hv.2 (congrArg Subtype.val h0)⟩)
  have h0 : h.trace = 0 := by
    rw [← t.lie_e_f, Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  set d : ℂ → ℤ := fun μ ↦ (finrank ℂ (T.maxGenEigenspace μ) : ℤ) with hd_def
  have htrT : LinearMap.trace ℂ _ T = h.trace := Matrix.trace_toLin'_eq h
  have htrT2 : LinearMap.trace ℂ _ (T * T) = (h * h).trace := by
    rw [← Matrix.trace_toLin'_eq (h * h)]
    congr 1
    exact (map_mul Matrix.toLinAlgEquiv' h h).symm
  have e1 : ∑ μ ∈ s, d μ * k μ = 0 := by
    have : ((∑ μ ∈ s, d μ * k μ : ℤ) : ℂ) = 0 := by
      push_cast
      rw [← h0, ← htrT, htr]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      have := hk μ hμ
      simp only [hd_def, Int.cast_natCast]
      rw [← this]
    exact_mod_cast this
  have e2 : (h * h).trace = ((∑ μ ∈ s, d μ * k μ ^ 2 : ℤ) : ℂ) := by
    push_cast
    rw [← htrT2, htr2]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have := hk μ hμ
    simp only [hd_def, Int.cast_natCast]
    rw [← this]
  have hne : ∃ μ ∈ s, k μ ≠ 0 := by
    by_contra! hall
    have hs0 : ∀ μ ∈ s, μ = 0 := fun μ hμ ↦ by rw [hk μ hμ, hall μ hμ, Int.cast_zero]
    have htop : T.maxGenEigenspace 0 = ⊤ := by
      rw [eq_top_iff, ← T.iSup_maxGenEigenspace_eq_top]
      refine iSup_le fun μ ↦ ?_
      by_cases hμ : μ ∈ s
      · rw [hs0 μ hμ]
      · rw [hs' μ hμ]; exact bot_le
    have hN : h ^ (finrank ℂ (n → ℂ)) = 0 := by
      rw [T.maxGenEigenspace_eq_genEigenspace_finrank] at htop
      apply Matrix.toLinAlgEquiv'.injective
      rw [map_zero]
      refine LinearMap.ext fun v ↦ ?_
      have hv : v ∈ T.genEigenspace 0 (finrank ℂ (n → ℂ)) := htop ▸ Submodule.mem_top
      rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, hpow] at hv
      rw [Matrix.toLinAlgEquiv'_apply, LinearMap.zero_apply, ← hv]
      simp
    have hcomm (N : ℕ) : (h - (2 : ℂ) • (1 : Matrix n n ℂ)) ^ N * e = e * h ^ N := by
      induction N with
      | zero => simp
      | succ N ih =>
        have h1 : (h - (2 : ℂ) • (1 : Matrix n n ℂ)) * e = e * h := by
          have := t.lie_h_e_nsmul
          rw [Ring.lie_def] at this
          rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', this,
            two_smul, two_smul]
        rw [pow_succ, mul_assoc, h1, ← mul_assoc, ih, mul_assoc, ← pow_succ]
    have h2 : (2 : ℂ) ∉ s := fun h2 ↦ by simpa using hs0 2 h2
    have hbot := hs' 2 h2
    have hker (v : n → ℂ) : e *ᵥ v = 0 := by
      have hmem : e *ᵥ v ∈ T.maxGenEigenspace 2 := by
        rw [Module.End.mem_maxGenEigenspace]
        refine ⟨finrank ℂ (n → ℂ), ?_⟩
        rw [hpow, Matrix.mulVec_mulVec, hcomm, hN, mul_zero, Matrix.zero_mulVec]
      rw [hbot] at hmem
      exact (Submodule.mem_bot ℂ).mp hmem
    apply t.e_ne_zero
    ext i j
    simpa using congrFun (hker (Pi.single j 1)) i
  obtain ⟨μ₀, hμ₀, hk₀⟩ := hne
  have hd' : ∀ μ ∈ s, 1 ≤ d μ := fun μ hμ ↦ by
    simp only [hd_def]
    exact_mod_cast hd μ hμ
  have hsq : ∀ μ, k μ ≠ 0 → 1 ≤ k μ ^ 2 := fun μ hμ ↦ by
    have h1 := sq_nonneg (k μ)
    have h2 : k μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
    omega
  obtain ⟨μ₁, hμ₁, hne₁, hk₁⟩ : ∃ μ₁ ∈ s, μ₁ ≠ μ₀ ∧ k μ₁ ≠ 0 := by
    by_contra! hall
    have h1 := Finset.sum_eq_single_of_mem (f := fun μ ↦ d μ * k μ) μ₀ hμ₀
      (fun μ hμ hne ↦ by simp [hall μ hμ hne])
    rw [e1] at h1
    have hpos : d μ₀ ≠ 0 := by have := hd' μ₀ hμ₀; omega
    exact mul_ne_zero hpos hk₀ h1.symm
  have hsum : 2 ≤ ∑ μ ∈ s, d μ * k μ ^ 2 := by
    have hsub : ({μ₀, μ₁} : Finset ℂ) ⊆ s := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hnn : ∀ μ ∈ s, μ ∉ ({μ₀, μ₁} : Finset ℂ) → 0 ≤ d μ * k μ ^ 2 := fun μ hμ _ ↦
      mul_nonneg (by have := hd' μ hμ; omega) (sq_nonneg _)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
    rw [Finset.sum_pair hne₁.symm] at h1
    have a₀ : 1 ≤ d μ₀ * k μ₀ ^ 2 := one_le_mul_of_one_le_of_one_le (hd' μ₀ hμ₀) (hsq μ₀ hk₀)
    have a₁ : 1 ≤ d μ₁ * k μ₁ ^ 2 := one_le_mul_of_one_le_of_one_le (hd' μ₁ hμ₁) (hsq μ₁ hk₁)
    linarith
  have heven : Even (∑ μ ∈ s, d μ * k μ ^ 2) := by
    have h1 : ∑ μ ∈ s, d μ * k μ ^ 2 = ∑ μ ∈ s, d μ * (k μ * (k μ - 1)) := by
      rw [← sub_zero (∑ μ ∈ s, d μ * k μ ^ 2), ← e1, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun μ _ ↦ by ring
    rw [h1]
    exact Finset.even_sum _ fun μ _ ↦ (Int.even_mul_pred_self (k μ)).mul_left _
  obtain ⟨m, hm⟩ := heven
  refine ⟨m.toNat, by omega, ?_⟩
  rw [e2, hm]
  have hm' : ((m.toNat : ℤ) : ℂ) = (m : ℂ) := by rw [Int.toNat_of_nonneg (by omega)]
  rw [← Int.cast_natCast, hm']
  push_cast
  ring

/-- In an `sl₂` triple of complex matrices `tr (h * h) = 2 r` with `r` real and at least `1`. -/
theorem IsSl2Triple.exists_real_trace_mul_self {h e f : Matrix n n ℂ} (t : IsSl2Triple h e f) :
    ∃ r : ℝ, 1 ≤ r ∧ (h * h).trace = 2 * r := by
  obtain ⟨m, hm, htr⟩ := t.exists_nat_trace_mul_self
  exact ⟨m, by exact_mod_cast hm, by rw [htr]; push_cast; ring⟩
