/-
The line without its origin as an affine curve.
-/
import Canon.Lemmas.AlgebraicSet.Basic
import Canon.Lemmas.AlgebraicSet.Line
import Canon.Lemmas.AlgebraicSet.RatFuncPlaces
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The punctured line

The nonzero complex numbers `u`, with the polynomials in `u` and `u⁻¹` as regular functions, are an
irreducible affine curve. The representations of the infinite cyclic group in `SL₂(ℂ)` by diagonal
matrices form such a curve: `u` is an eigenvalue of the generator.

* `Published3.PuncturedLine.curve`: this curve.
* `Published3.PuncturedLine.exists_isIdealPoint_ne`: it has two ideal points, at which `u` and `u⁻¹`
  have their poles.
-/

namespace Published3.PuncturedLine

open AlgebraicSet Polynomial Topology

/-- The regular functions on the punctured line: the polynomials in `u` and `u⁻¹`. -/
noncomputable def ring : Subalgebra ℂ (ℂˣ → ℂ) :=
  Algebra.adjoin ℂ {fun u : ℂˣ => (u : ℂ), fun u : ℂˣ => ((u⁻¹ : ℂˣ) : ℂ)}

/-- The coordinate. -/
noncomputable def coordinate : ring :=
  ⟨fun u => u, Algebra.subset_adjoin (.inl rfl)⟩

/-- The inverse of the coordinate. -/
noncomputable def inverse : ring :=
  ⟨fun u => (u⁻¹ : ℂˣ), Algebra.subset_adjoin (.inr rfl)⟩

/-- Every regular function is a polynomial in `u` over a power of `u`. -/
theorem exists_pow_mul_eq (f : ring) : ∃ (n : ℕ) (p : ℂ[X]), ∀ u : ℂˣ,
    (u : ℂ) ^ n * f.1 u = p.eval (u : ℂ) := by
  obtain ⟨f, hf⟩ := f
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | rfl
    · exact ⟨0, X, fun u => by simp⟩
    · exact ⟨1, 1, fun u => by simp⟩
  | algebraMap r => exact ⟨0, C r, fun u => by simp⟩
  | add f g hf hg hf' hg' =>
    obtain ⟨n, p, hp⟩ := hf'
    obtain ⟨m, q, hq⟩ := hg'
    refine ⟨n + m, X ^ m * p + X ^ n * q, fun u => ?_⟩
    simp only [eval_add, eval_mul, eval_pow, eval_X, ← hp, ← hq, Pi.add_apply]
    ring
  | mul f g hf hg hf' hg' =>
    obtain ⟨n, p, hp⟩ := hf'
    obtain ⟨m, q, hq⟩ := hg'
    refine ⟨n + m, p * q, fun u => ?_⟩
    simp only [eval_mul, ← hp, ← hq, Pi.mul_apply]
    ring

/-- A regular function other than zero has finitely many zeros. -/
theorem finite_zeroLocus (f : ring) (hf : f ≠ 0) : (zeroLocus ring {f}).Finite := by
  obtain ⟨n, p, hp⟩ := exists_pow_mul_eq f
  have hp0 : p ≠ 0 := by
    rintro rfl
    refine hf (Subtype.ext (funext fun u => ?_))
    simpa using hp u
  refine Set.Finite.of_finite_image ((p.rootSet_finite ℂ).subset ?_) Units.val_injective.injOn
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_rootSet, coe_aeval_eq_eval, ← hp, show f.1 u = 0 from hu _ rfl, mul_zero]
  exact ⟨hp0, rfl⟩

/-- The points are closed. -/
theorem isClosed_singleton (u : ℂˣ) : IsClosed[zariskiTopology ring] ({u} : Set ℂˣ) := by
  refine (isClosed_iff _ _).2 ⟨{coordinate - algebraMap ℂ _ (u : ℂ)}, ?_⟩
  ext v
  rw [Set.mem_singleton_iff, ← Units.val_inj, ← sub_eq_zero, mem_zeroLocus]
  simp only [Set.mem_singleton_iff, forall_eq]
  rfl

/-- Every homomorphism from the regular functions to `ℂ` is evaluation at a single point. -/
theorem existsUnique_eval (φ : ring →ₐ[ℂ] ℂ) : ∃! u, u ∈ Set.univ ∧ ∀ f, φ f = f.1 u := by
  have h1 : φ coordinate * φ inverse = 1 := by
    rw [← map_mul, ← map_one φ]
    exact congrArg φ (Subtype.ext (funext fun u => by simp [coordinate, inverse]))
  have h2 : φ inverse * φ coordinate = 1 := by rw [mul_comm, h1]
  refine ⟨⟨φ coordinate, φ inverse, h1, h2⟩, ⟨trivial, ?_⟩, fun v hv =>
    Units.ext (hv.2 coordinate).symm⟩
  refine algHom_eq_eval_of_adjoin φ _ ?_
  rintro f (rfl | rfl) <;> rfl

/-- There are infinitely many points. -/
theorem infinite_univ : (Set.univ : Set ℂˣ).Infinite :=
  Set.infinite_univ_iff.2 (.of_injective (fun n : ℕ => Units.mk0 (n + 1 : ℂ) n.cast_add_one_ne_zero)
    fun n m h => by simpa using congrArg Units.val h)

/-- The **punctured line**, the nonzero complex numbers, as an irreducible affine curve. -/
noncomputable def curve : Curve ring where
  carrier := Set.univ
  isClosed := @isClosed_univ _ (zariskiTopology _)
  dim_eq_one := dim_eq_one_of_infinite _ infinite_univ
    (inter_zeroLocus_finite_of_ne_zero _ finite_zeroLocus) fun u _ => isClosed_singleton u
  isIrreducible := isIrreducible_of_infinite _ infinite_univ
    (inter_zeroLocus_finite_of_ne_zero _ finite_zeroLocus)
  finiteType := by
    have : Algebra.FiniteType ℂ ring := finiteType_adjoin (by simp)
    exact finiteType_quotient _ _
  existsUnique_eval φ _ := existsUnique_eval φ

/-- The value of a polynomial in the coordinate. -/
theorem aeval_coordinate_apply (p : ℂ[X]) (u : ℂˣ) :
    (aeval coordinate p : ring).1 u = p.eval (u : ℂ) := by
  have h : ((Pi.evalAlgHom ℂ (fun _ : ℂˣ => ℂ) u).comp ring.val) (aeval coordinate p) =
      p.eval (u : ℂ) := by
    rw [← aeval_algHom_apply, ← coe_aeval_eq_eval]
    rfl
  exact h

/-- The punctured line has two ideal points. -/
theorem exists_isIdealPoint_ne : ∃ x y : Place ℂ curve.functionField,
    curve.IsIdealPoint x ∧ curve.IsIdealPoint y ∧ x ≠ y := by
  have hφ : ∀ p : ℂ[X], (∀ u ∈ curve.carrier, (aeval coordinate p : ring).1 u = 0) → p = 0 :=
    fun p h => by
      refine eq_zero_of_infinite_isRoot p ((infinite_univ.image Units.val_injective.injOn).mono ?_)
      rintro _ ⟨u, -, rfl⟩
      exact (aeval_coordinate_apply p u).symm.trans (h u trivial)
  have hsurj : ∀ f : ring, ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ u ∈ curve.carrier,
      (aeval coordinate q : ring).1 u * f.1 u = (aeval coordinate p : ring).1 u := fun f => by
    obtain ⟨n, p, hp⟩ := exists_pow_mul_eq f
    refine ⟨p, X ^ n, pow_ne_zero _ X_ne_zero, fun u _ => ?_⟩
    rw [aeval_coordinate_apply, aeval_coordinate_apply, eval_pow, eval_X, hp]
  let P := curve.placeOfRatFunc (aeval coordinate) hφ hsurj
  have hX : ∀ y, algebraMap ring curve.functionField coordinate ∈ (P y).ring ↔
      algebraMap ℂ[X] (RatFunc ℂ) X ∈ y.ring := fun y => by
    rw [← curve.algebraMap_mem_placeOfRatFunc_iff (aeval coordinate) hφ hsurj y X, aeval_X]
  have h1 : algebraMap ring curve.functionField coordinate ∉ (P (placeInfty ℂ)).ring := by
    rw [hX, RatFunc.algebraMap_X]
    exact X_notMem_ring_placeInfty
  refine ⟨P (placeInfty ℂ), P (placeAt 0), ⟨coordinate, h1⟩, ⟨inverse, ?_⟩, fun h => h1 ?_⟩
  · have h2 : algebraMap ring curve.functionField inverse =
        curve.ratFuncEquiv (aeval coordinate) hφ hsurj (algebraMap ℂ[X] (RatFunc ℂ) X)⁻¹ := by
      rw [map_inv₀, curve.ratFuncEquiv_algebraMap, aeval_X]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, ← map_one (algebraMap ring curve.functionField)]
      exact congrArg _ (Subtype.ext (funext fun u => u.inv_mul))
    rw [Curve.restrict, h2, curve.ratFuncEquiv_mem_placeOfRatFunc_iff]
    have h3 := RatFunc.inv_X_sub_C_notMem_ringAt (0 : ℂ)
    rwa [map_zero, sub_zero] at h3
  · rw [h, hX]
    exact RatFunc.algebraMap_mem_ringAt 0 X

end Published3.PuncturedLine
