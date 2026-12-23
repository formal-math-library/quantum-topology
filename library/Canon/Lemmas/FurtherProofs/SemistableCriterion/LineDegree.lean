/-
The lines of a vector bundle on a curve.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Halves
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Degree
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Degrees of lines

A vector of the generic fibre of a vector bundle on a curve spans a line bundle, which is given by a
divisor.

## Main results

* `CurveField.exists_divisor_restrict`: the divisor of a line.
* `CurveField.exists_bundleDegree_le`: a bundle has a line of at least its slope minus the genus.
* `CurveField.bundleDegree_restrict_span_le`: maps of bundles do not lower the degrees of lines.
* `CurveField.exists_functional`: a functional with the orders of finitely many vectors.
-/

open AlgebraicSet Module

namespace CurveField

variable {k K V V' : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V] [AddCommGroup V'] [Module k V'] [Module K V']
  [IsScalarTower k K V'] [IsAlgClosed k] [IsCurveField k K] {L : Place k K → Submodule k V}

omit [IsAlgClosed k] [IsCurveField k K] in
/-- A larger divisor has a larger degree. -/
theorem degree_mono {D E : Place k K →₀ ℤ} (h : ∀ x, D x ≤ E x) : degree D ≤ degree E := by
  rw [← sub_nonneg, ← degree_sub]
  exact Descent.degree_nonneg fun x => sub_nonneg.2 (h x)

/-- The line bundle of a divisor has its degree. -/
theorem bundleDegree_divisorLattice (D : Place k K →₀ ℤ) :
    bundleDegree (divisorLattice D) = degree D := by
  rw [bundleDegree, chi_divisorLattice, finrank_self]
  ring

/-- **The line of a vector** is given by a divisor. -/
theorem exists_divisor_restrict (hL : IsLatticeFamily L) [FiniteDimensional K V] {v : V}
    (hv : v ≠ 0) : ∃ D : Place k K →₀ ℤ, bundleDegree (restrict L (K ∙ v)) = degree D ∧
      ∀ x (f : K), f • v ∈ L x ↔ f ∈ ordGE x (-D x) := by
  have h1 : finrank K (K ∙ v) = 1 := finrank_span_singleton hv
  obtain ⟨D, hD⟩ := exists_divisor_of_isLatticeFamily h1 (hL.restrict (K ∙ v))
    (v := ⟨v, Submodule.mem_span_singleton_self v⟩) fun h => hv (congrArg Subtype.val h)
  refine ⟨D, ?_, hD⟩
  rw [bundleDegree, chi_congr (isLatticeFamily_divisorLattice D).isFiniteFamily
    ((LinearEquiv.toSpanNonzeroSingleton K V v hv).restrictScalars k) fun x f => hD x f,
    chi_divisorLattice, h1]
  ring

/-- **A bundle has a line** of at least its slope minus the genus. -/
theorem exists_bundleDegree_le (hL : IsLatticeFamily L) [FiniteDimensional K V] [Nontrivial V] :
    ∃ v : V, v ≠ 0 ∧
      bundleDegree L ≤ finrank K V * (bundleDegree (restrict L (K ∙ v)) + genus k K) := by
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  obtain ⟨x₀, -⟩ := exists_notMem_ring ht
  have hr : (0 : ℤ) < finrank K V := by exact_mod_cast finrank_pos
  set r : ℤ := (finrank K V : ℤ)
  set d : ℤ := (bundleDegree L + r - 1) / r
  have h1 : r * d + (bundleDegree L + r - 1) % r = bundleDegree L + r - 1 :=
    Int.mul_ediv_add_emod _ _
  have h2 := Int.emod_nonneg (bundleDegree L + r - 1) hr.ne'
  have h3 := Int.emod_lt_of_pos (bundleDegree L + r - 1) hr
  -- a twist of degree `genus - d` has a section
  set E : Place k K →₀ ℤ := Finsupp.single x₀ (genus k K - d)
  have hE : degree E = genus k K - d := Finsupp.sum_single_index rfl
  have h4 : 0 < chi (twist L E) := by
    have h5 : chi L = bundleDegree L + r * (1 - genus k K : ℤ) := by rw [bundleDegree]; ring
    rw [chi_twist_eq hL, hE, h5]
    nlinarith
  have : Nontrivial (H0 (twist L E)) :=
    nontrivial_of_finrank_pos (R := k) (by rw [chi] at h4; omega)
  obtain ⟨v, hv0⟩ := exists_ne (0 : H0 (twist L E))
  obtain ⟨D, hD, h5⟩ := exists_divisor_restrict hL (v := (v : V)) fun h => hv0 (Subtype.ext h)
  refine ⟨v, fun h => hv0 (Subtype.ext h), ?_⟩
  have h6 : degree (0 - E) ≤ degree D := degree_mono fun x => by
    obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
    have h7 := (h5 x (π ^ E x)).1 (mem_H0.1 v.2 x _ (mem_ordGE.2 (Or.inr (by
      rw [ord_zpow, hπ, mul_one]))))
    have h8 := (mem_ordGE.1 h7).resolve_left (zpow_ne_zero _ hπ0)
    rw [ord_zpow, hπ, mul_one] at h8
    rw [Finsupp.sub_apply, Finsupp.zero_apply]
    omega
  rw [degree_sub, hE, show degree (0 : Place k K →₀ ℤ) = 0 from Finsupp.sum_zero_index] at h6
  rw [hD]
  nlinarith

/-- **A map of bundles does not lower the degree of a line** that it does not kill. -/
theorem bundleDegree_restrict_span_le [FiniteDimensional K V] [FiniteDimensional K V']
    {L' : Place k K → Submodule k V'} (hL : IsLatticeFamily L) (hL' : IsLatticeFamily L')
    (φ : V →ₗ[K] V') (hφ : ∀ x, ∀ v ∈ L x, φ v ∈ L' x) {v : V} (hv : φ v ≠ 0) :
    bundleDegree (restrict L (K ∙ v)) ≤ bundleDegree (restrict L' (K ∙ φ v)) := by
  obtain ⟨D, hD, h⟩ := exists_divisor_restrict hL (v := v) fun h0 => hv (h0 ▸ map_zero φ)
  obtain ⟨D', hD', h'⟩ := exists_divisor_restrict hL' hv
  rw [hD, hD']
  refine degree_mono fun x => ?_
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have h2 := hφ x _ ((h x (π ^ (-D x))).2 (Or.inr (by rw [ord_zpow, hπ, mul_one])))
  rw [map_smul, h', mem_ordGE, or_iff_right (zpow_ne_zero _ hπ0), ord_zpow, hπ, mul_one] at h2
  omega

/-- The degrees of a subbundle, of one of the quotient, and of its inverse image. -/
theorem bundleDegree_restrict_quotient [FiniteDimensional K V] (hL : IsLatticeFamily L)
    (W : Submodule K V) (U : Submodule K (V ⧸ W)) : bundleDegree (restrict L W) +
      bundleDegree (restrict (quotient L W) U) = bundleDegree (restrict L (U.comap W.mkQ)) := by
  simp only [bundleDegree, ← chi_restrict_quotient hL, finrank_comap_mkQ]
  push_cast
  ring

/-- The degrees of a subbundle and of the quotient. -/
theorem bundleDegree_restrict_add_quotient [FiniteDimensional K V] (hL : IsLatticeFamily L)
    (W : Submodule K V) : bundleDegree (restrict L W) + bundleDegree (quotient L W) =
      bundleDegree L := by
  simp only [bundleDegree, ← chi_restrict_add_chi_quotient hL W, ← W.finrank_quotient_add_finrank]
  push_cast
  ring

/-- **A functional with the orders of finitely many vectors** in the lattice of a basis. -/
theorem exists_functional {ι σ : Type*} [Finite ι] [Finite σ] (b : Basis ι K V) (x : Place k K)
    {v : σ → V} (hv : ∀ i, v i ≠ 0) : ∃ l : V →ₗ[K] K, (∀ w ∈ basisLattice b x, l w ∈ x.ring) ∧
      ∀ i, l (v i) ≠ 0 ∧ ∀ c : K, c • v i ∈ basisLattice b x ↔ c * l (v i) ∈ x.ring := by
  classical
  have := Fintype.ofFinite ι
  -- each vector has a multiple with regular coordinates, one of which is one
  have h1 : ∀ i, ∃ j, b.repr (v i) j ≠ 0 ∧ ∀ j', (b.repr (v i) j)⁻¹ * b.repr (v i) j' ∈ x.ring :=
    fun i => by
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (b.repr (v i)).support
      (fun j => ord x (b.repr (v i) j)) (Finsupp.support_nonempty_iff.2
        fun h => hv i (b.repr.map_eq_zero_iff.1 h))
    have hj0 := Finsupp.mem_support_iff.1 hj
    refine ⟨j, hj0, fun j' => ?_⟩
    rcases eq_or_ne (b.repr (v i) j') 0 with h0 | h0
    · rw [h0, mul_zero]
      exact zero_mem _
    · have := hmin j' (Finsupp.mem_support_iff.2 h0)
      rw [mem_ring_iff x (mul_ne_zero (inv_ne_zero hj0) h0), ord_mul x (inv_ne_zero hj0) h0,
        ord_inv]
      omega
  choose j hj hreg using h1
  -- a functional over the constants that kills no value of these multiples
  have h2 : ∀ i j', ∃ c : k, (b.repr (v i) (j i))⁻¹ * b.repr (v i) j' - algebraMap k K c ∈
      ordGE x 1 := fun i j' => by
    obtain ⟨c, hc⟩ := exists_sub_algebraMap_ord_pos x (hreg i j')
    exact ⟨c, mem_ordGE.2 (hc.imp sub_eq_zero.2 id)⟩
  choose ρ hρ using h2
  obtain ⟨ζ, hζ⟩ := exists_dual_forall_apply_ne_zero (K := k) ρ fun i h => by
    have h3 := hρ i (j i)
    rw [h, Pi.zero_apply, map_zero, sub_zero, inv_mul_cancel₀ (hj i)] at h3
    have := (mem_ordGE.1 h3).resolve_left one_ne_zero
    rw [ord_one] at this
    omega
  let z : ι → k := fun j' => ζ (Pi.single j' 1)
  let l : V →ₗ[K] K := ∑ j', algebraMap k K (z j') • b.coord j'
  have hl : ∀ w, l w = ∑ j', algebraMap k K (z j') * b.repr w j' := fun w => by
    simp [l, Algebra.smul_def]
  have h4 : ∀ i, ∃ u : K, u ≠ 0 ∧ ord x u = 0 ∧ l (v i) = b.repr (v i) (j i) * u := fun i => by
    set u : K := ∑ j', algebraMap k K (z j') * ((b.repr (v i) (j i))⁻¹ * b.repr (v i) j') with hu
    have h5 : u - algebraMap k K (ζ (ρ i)) ∈ ordGE x 1 := by
      have h6 : ζ (ρ i) = ∑ j', z j' * ρ i j' := by
        conv_lhs => rw [← Finset.univ_sum_single (ρ i), map_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [show Pi.single j' (ρ i j') = ρ i j' • (Pi.single j' 1 : ι → k) by
          rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
      rw [hu, h6, map_sum, ← Finset.sum_sub_distrib]
      refine sum_mem fun j' _ => ?_
      rw [map_mul, ← mul_sub, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (hρ i j')
    have h6 := (_root_.map_ne_zero (algebraMap k K)).2 (hζ i)
    have h7 : u ≠ 0 ∧ ord x u = 0 := by
      rcases eq_or_ne (u - algebraMap k K (ζ (ρ i))) 0 with h8 | h8
      · rw [sub_eq_zero.1 h8]
        exact ⟨h6, ord_algebraMap x _⟩
      have h9 := (mem_ordGE.1 h5).resolve_left h8
      have h10 := ord_add_eq_of_lt x h6 h8 (by rw [ord_algebraMap]; omega)
      rwa [add_sub_cancel, ord_algebraMap] at h10
    refine ⟨u, h7.1, h7.2, ?_⟩
    rw [hl, hu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [mul_left_comm, mul_inv_cancel_left₀ (hj i)]
  refine ⟨l, fun w hw => ?_, fun i => ?_⟩
  · rw [hl]
    exact sum_mem fun j' _ => mul_mem (x.algebraMap_mem _) (hw j')
  · obtain ⟨u, hu0, hu, h5⟩ := h4 i
    rw [h5]
    refine ⟨mul_ne_zero (hj i) hu0, fun c => ⟨fun hc => ?_, fun hc j' => ?_⟩⟩
    · have h6 := hc (j i)
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at h6
      rw [← mul_assoc]
      exact mul_mem h6 (mem_ring_of_ord_nonneg x hu.ge)
    · have h6 : c * b.repr (v i) (j i) ∈ x.ring := by
        have h7 := mul_mem hc (mem_ring_of_ord_nonneg x (f := u⁻¹) (by rw [ord_inv, hu]; rfl))
        rwa [← mul_assoc, mul_assoc, mul_inv_cancel₀ hu0, mul_one] at h7
      have h7 := mul_mem h6 (hreg i j')
      rwa [mul_assoc, mul_inv_cancel_left₀ (hj i), ← smul_eq_mul, ← Finsupp.smul_apply,
        ← map_smul] at h7

end CurveField
