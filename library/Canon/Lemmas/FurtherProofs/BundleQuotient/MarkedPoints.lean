import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Divisor
import Canon.Lemmas.FurtherProofs.BundleQuotient.Setting

/-!
# Twists and marked points

A curve has twists without first cohomology and with as many sections as one likes. So every
representation in blocks belongs to a setting for frames with an invertible determinant, with marked
points in any given infinite set.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.exists_surjective_twistedDifference`
* `BundleQuotient.exists_setting`
-/

noncomputable section

universe u

open scoped TensorProduct

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] (C : TwoChartCurve k)

/-- Finitely many functions on the overlap and those on the charts give all. -/
theorem exists_eq_add_sum : ∃ (n : ℕ) (a : Fin n → C.A), ∀ x : C.A,
    ∃ (p : C.A₀) (q : C.A₁) (c : Fin n → k), C.i₀ p + C.i₁ q + ∑ j, c j • a j = x := by
  obtain ⟨n, ψ, h⟩ := (Bundle.trivial C k).exists_surjective_coprod
  let f : (Fin n → k) →ₗ[k] C.A := (TensorProduct.lid k C.A).toLinearMap ∘ₗ
    (show (Fin n → k) →ₗ[k] k ⊗[k] C.A from ψ)
  have h₀ (p : k ⊗[k] C.A₀) :
      TensorProduct.lid k C.A (C.res₀ k p) = C.i₀ (TensorProduct.lid k C.A₀ p) := by
    induction p using TensorProduct.induction_on <;> simp_all
  have h₁ (p : k ⊗[k] C.A₁) :
      TensorProduct.lid k C.A (C.res₁ k p) = C.i₁ (TensorProduct.lid k C.A₁ p) := by
    induction p using TensorProduct.induction_on <;> simp_all
  refine ⟨n, fun j ↦ f (Pi.single j 1), fun x ↦ ?_⟩
  obtain ⟨⟨⟨p, q⟩, c⟩, hx⟩ := h ((TensorProduct.lid k C.A).symm x)
  refine ⟨TensorProduct.lid k C.A₀ p, TensorProduct.lid k C.A₁ q, c, ?_⟩
  have hc : ∑ j, c j • f (Pi.single j 1) = f c := by
    simp_rw [← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h₀ p) (h₁ q)).symm hc).trans ?_
  refine (congrArg (· + f c) (map_add (TensorProduct.lid k C.A) _ _).symm).trans ?_
  refine (map_add (TensorProduct.lid k C.A) _ _).symm.trans ?_
  exact (congrArg (TensorProduct.lid k C.A) hx).trans (LinearEquiv.apply_symm_apply _ x)

/-- The coordinates of the two charts are inverse to each other. -/
theorem overlapUnit_zpow_mul (m : ℕ) : (↑(C.overlapUnit ^ (m : ℤ)) : C.A) * C.i₁ C.s ^ m = 1 := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, ← mul_pow]
  exact (congrArg (· ^ m) C.mul_eq_one).trans (one_pow m)

/-- Large twists of the structure sheaf have no first cohomology. -/
theorem exists_surjective_twistedDifference :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → Function.Surjective (C.twistedDifference m) := by
  obtain ⟨n, a, h⟩ := C.exists_eq_add_sum
  choose N b hb using fun j ↦ C.exists_pow₁ (a j)
  refine ⟨Finset.univ.sup N, fun m hm x ↦ ?_⟩
  obtain ⟨p, q, c, rfl⟩ := h x
  refine ⟨(p, -(C.s ^ m * q + ∑ j, c j • (C.s ^ (m - N j) * b j))), ?_⟩
  rw [twistedDifference_apply, map_neg, mul_neg, sub_neg_eq_add, map_add, mul_add, map_mul, map_pow,
    ← mul_assoc, C.overlapUnit_zpow_mul, one_mul, map_sum, Finset.mul_sum, add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, mul_smul_comm, map_mul, map_pow, show C.i₁ (b j) = _ from hb j,
    ← mul_assoc (C.i₁ C.s ^ _), ← pow_add, Nat.sub_add_cancel
      ((Finset.le_sup (Finset.mem_univ j)).trans hm), ← mul_assoc, C.overlapUnit_zpow_mul, one_mul]

/-- The twist by `m` has more than `m` sections. -/
theorem lt_finrank_ker_twistedDifference (m : ℕ) :
    m < Module.finrank k (LinearMap.ker (C.twistedDifference m)) := by
  have := C.finite_twistedPairs m
  have hmem (i : Fin (m + 1)) :
      (C.t ^ (i : ℕ), C.s ^ (m - i)) ∈ LinearMap.ker (C.twistedDifference m) := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 i.2)
    have h : C.i₀ C.t ^ (i : ℕ) * (C.i₀ C.t ^ j * C.i₁ C.s ^ j) = C.i₀ C.t ^ (i : ℕ) := by
      rw [← mul_pow, C.mul_eq_one, one_pow, mul_one]
    rw [LinearMap.mem_ker, twistedDifference_apply, map_pow, map_pow, zpow_natCast,
      Units.val_pow_eq_pow_val, sub_eq_zero, show m - i = j by omega]
    refine h.symm.trans ?_
    rw [← mul_assoc, ← pow_add, ← hj]
    rfl
  have hv : LinearIndependent k fun i : Fin (m + 1) ↦
      (⟨_, hmem i⟩ : LinearMap.ker (C.twistedDifference m)) := by
    refine .of_comp (LinearMap.fst k C.A₀ C.A₁ ∘ₗ Submodule.subtype _) ?_
    have h := ((Polynomial.basisMonomials k).linearIndependent.map' (Polynomial.aeval C.t).toLinearMap
      (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 C.transcendental₀))).comp _
        (Fin.val_injective (n := m + 1))
    simpa [Function.comp_def, Polynomial.coe_basisMonomials, Polynomial.aeval_monomial] using h
  simpa using hv.fintype_card_le_finrank

end ClassicalLanglands.Picard.TwoChartCurve

namespace BundleQuotient

open ClassicalLanglands.Picard (TwoChartCurve)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Every representation in blocks belongs to a setting with a large twist, many sections, long
covectors and marked points in a given infinite set. -/
theorem exists_setting (C : TwoChartCurve k) (V : BlockRepresentation k H)
    {P : Set (C.A₀ →ₐ[k] k)} (hP : P.Infinite) (N : ℕ) (r : ℤ → ℕ → ℕ) :
    ∃ D : Setting C H, D.toBlockRepresentation = V ∧ (∀ i, D.x i ∈ P) ∧ N < D.m ∧ N < D.e ∧
      r D.m D.e < D.r := by
  obtain ⟨m₀, h⟩ := C.exists_surjective_twistedDifference
  let M := max m₀ (max N (Module.finrank k (C.A ⧸ LinearMap.range (C.twistedDifference (-1)))))
  let e := Module.finrank k (LinearMap.ker (C.twistedDifference (M + 1 : ℕ)))
  have he : M < e := Nat.lt_of_succ_lt (C.lt_finrank_ker_twistedDifference (M + 1))
  have hN : N ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have := hP.to_subtype
  let x : Fin ((r (M + 1 : ℕ) e + 1) * e) ↪ P := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  refine ⟨{ V with
    m := (M + 1 : ℕ)
    e := e
    a := V.n * e
    frameBlock j := V.block (finProdFinEquiv.symm j).1
    r := r (M + 1 : ℕ) e + 1
    x := fun i ↦ x i
    surjective_twistedDifference := by simpa using h M (le_max_left _ _)
    finrank_ker := rfl
    finrank_quotient_lt := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt he
    card_frameBlock b := by
      have h : {j : Fin (V.n * e) // V.block (finProdFinEquiv.symm j).1 = b} ≃
          {l // V.block l = b} × Fin e :=
        (finProdFinEquiv.symm.subtypeEquiv fun _ ↦ Iff.rfl).trans
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun l ↦ V.block l = b))
      rw [Fintype.card_congr h, Fintype.card_prod, Fintype.card_fin]
    injective_x := Subtype.val_injective.comp x.injective
    r_pos := Nat.succ_pos _ }, rfl, fun i ↦ (x i).2, Int.ofNat_lt.2 (Nat.lt_succ_of_le hN),
    hN.trans_lt he, Nat.lt_succ_self _⟩

end BundleQuotient
