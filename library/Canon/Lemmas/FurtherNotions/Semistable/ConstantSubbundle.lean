/-
Subbundles of degree zero of a free bundle on a curve.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Comparison

/-!
# Subbundles of degree zero of a free bundle

A bundle on a curve is equal to a larger one with the same generic fibre if the degrees agree. So a
subbundle of degree zero of a free bundle is spanned by constant sections, and it is stable under
the linear maps of the field of functions over the constants, applied to the coordinates.

## Main results

* `CurveField.le_of_chi_le`: bundles of equal degree.
* `CurveField.map_coord_mem_of_chi_le`: subbundles of degree zero.
-/

open AlgebraicSet Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]

/-- A larger bundle with the same generic fibre and the same Euler characteristic is equal. -/
theorem le_of_chi_le [FiniteDimensional K V] {L L' : Place k K → Submodule k V}
    (hL : IsLatticeFamily L) (hL' : IsLatticeFamily L') (h : ∀ x, L x ≤ L' x)
    (hchi : chi L' ≤ chi L) (x : Place k K) : L' x ≤ L x := by
  have hfin := (hL.finite_setOf_ne (finBasis K V)).union (hL'.finite_setOf_ne (finBasis K V))
  have hc (x : Place k K) : IsCommensurable (L' x) (L x) := by
    obtain ⟨b, hb⟩ := hL.exists_basis x
    obtain ⟨b', hb'⟩ := hL'.exists_basis x
    rw [hb, hb']
    exact (relIndex_basisLattice b b' x).1
  have hne (x : Place k K) (hx : x ∉ hfin.toFinset) : L x = L' x := by
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hx
    rw [hx.1, hx.2]
  have hr (x : Place k K) : relIndex (L' x) (L x) = quotDim (L' x) (L x) := by
    rw [relIndex, (isFiniteOver_of_le (h x)).2, Nat.cast_zero, sub_zero]
  obtain ⟨-, h1⟩ := chi_eq_add_sum _ hne (fun x _ ↦ hc x) hL.isFiniteFamily
  by_cases hx : x ∈ hfin.toFinset
  · have h2 : relIndex (L' x) (L x) ≤ 0 :=
      (Finset.single_le_sum (f := fun x ↦ relIndex (L' x) (L x))
        (fun x _ ↦ (hr x).ge.trans' (Nat.cast_nonneg _)) hx).trans (by omega)
    have h3 : quotDim (L' x) (L x) = 0 := by
      have := hr x
      omega
    have : FiniteDimensional k (L' x ⧸ (L x).comap (L' x).subtype) := (hc x).1
    have h4 := Submodule.Quotient.subsingleton_iff.1 (finrank_zero_iff.1 h3)
    exact fun v hv ↦ (h4 ▸ Submodule.mem_top : (⟨v, hv⟩ : L' x) ∈ (L x).comap (L' x).subtype)
  · exact (hne x hx).ge

omit [IsAlgClosed k] [IsCurveField k K] in
/-- Some of the coordinates of a space are those of a basis of a subspace. -/
theorem exists_basis_repr_eq {ι : Type*} [Finite ι] (b : Basis ι K V) (W : Submodule K V) :
    ∃ (t : Set (Dual K W)) (_ : Finite t) (b' : Basis t K W),
      ∀ j, ∃ i, ∀ w : W, b'.repr w j = b.repr w i := by
  classical
  have : FiniteDimensional K V := .of_basis b
  have h : ⊤ ≤ Submodule.span K (Set.range fun i ↦ W.subtype.dualMap (b.dualBasis i)) := by
    rw [Set.range_comp' W.subtype.dualMap, ← Submodule.map_span, b.dualBasis.span_eq,
      Submodule.map_top, LinearMap.range_eq_top.2
        (LinearMap.dualMap_surjective_of_injective W.injective_subtype)]
  let d := Basis.ofSpan h
  have := Module.Finite.finite_basis d
  refine ⟨_, this, d.dualBasis.map (evalEquiv K W).symm, fun j ↦ ?_⟩
  obtain ⟨i, hi⟩ := Basis.ofSpan_subset h ⟨j, rfl⟩
  refine ⟨i, fun w ↦ (d.dualBasis_repr _ _).trans ?_⟩
  rw [← hi, b.coe_dualBasis, LinearEquiv.symm_symm]
  rfl

/-- **Subbundles of degree zero of a free bundle** are stable under the linear maps of the field of
functions over the constants, applied to the coordinates. -/
theorem map_coord_mem_of_chi_le {ι : Type*} [Fintype ι] (b : Basis ι K V) {W : Submodule K V}
    (hW : finrank K W * (1 - genus k K : ℤ) ≤
      chi (restrict (fun x : Place k K ↦ basisLattice b x) W)) (f : K →ₗ[k] K) {w : V}
    (hw : w ∈ W) : ∑ i, f (b.repr w i) • b i ∈ W := by
  have : FiniteDimensional K V := .of_basis b
  obtain ⟨t, _, b', hb⟩ := exists_basis_repr_eq b W
  have := Fintype.ofFinite t
  have h1 := le_of_chi_le ((isLatticeFamily_basisLattice b).restrict W)
    (isLatticeFamily_basisLattice (k := k) b') (fun x v hv j ↦ by
      obtain ⟨i, hi⟩ := hb j
      exact hi v ▸ hv i) (by
      rwa [(chi_basisLattice b').2, ← finrank_eq_card_basis b'])
  have h2 (j : t) (i : ι) : ∃ c, b.repr (b' j : V) i = algebraMap k K c :=
    exists_eq_algebraMap_of_forall_mem fun x ↦ h1 x (fun l ↦ by
      classical
      rw [b'.repr_self, Finsupp.single_apply]
      split_ifs
      exacts [one_mem _, zero_mem _]) i
  choose c hc using h2
  have h3 : ∑ i, f (b.repr w i) • b i = ∑ j, f (b'.repr ⟨w, hw⟩ j) • (b' j : V) := by
    have h4 (i : ι) : b.repr w i = ∑ j, c j i • b'.repr ⟨w, hw⟩ j := by
      have h5 := congrArg (fun v : W ↦ b.repr (v : V) i) (b'.sum_repr ⟨w, hw⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finsupp.coe_finsetSum,
        Finset.sum_apply, Finsupp.smul_apply, hc, smul_eq_mul] at h5
      rw [← h5]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def, mul_comm]
    simp only [h4, map_sum, map_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_rhs => rw [← b.sum_repr (b' j : V), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc, smul_smul, Algebra.smul_def, mul_comm]
  rw [h3]
  exact sum_mem fun j _ ↦ W.smul_mem _ (b' j).2

omit [IsAlgClosed k] in
variable (k K) in
/-- Some non-zero linear map of the field of functions over the constants vanishes on the
constants. -/
theorem exists_apply_one_eq_zero : ∃ f : K →ₗ[k] K, f 1 = 0 ∧ ∃ t, f t ≠ 0 := by
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  have h1 : t ∉ Submodule.span k {1} := fun h ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact ht (Algebra.algebraMap_eq_smul_one (A := K) c ▸ isAlgebraic_algebraMap c)
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h1 inferInstance
  have h2 : f 1 = 0 := (Submodule.mem_bot k).1
    (hf' ▸ Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self 1))
  exact ⟨Algebra.linearMap k K ∘ₗ f, by simp [h2], t, by simpa using hf⟩

end CurveField
