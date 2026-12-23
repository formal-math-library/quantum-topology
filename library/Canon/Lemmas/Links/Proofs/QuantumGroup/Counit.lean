import Canon.Lemmas.Hopf.FRT.DualPairingHopf
import Canon.Lemmas.Links.Proofs.QuantumGroup.Hopf
import Canon.RingTheory.HopfAlgebra.QuantumSLTwo

/-!
# The counits of the quantum group of `sl₂` and of the quantum function algebra of `SL₂`

`Canon.QuantumGroup.counitHom` is the counit of a quantum group `U_q(𝔤)`, and it agrees with the
counit of `QuantumGroup.Uq` (`Published.Links.QuantumGroup.counit_equiv`).
`QuantumSLTwo.counitAlgHom` is the counit of another Hopf algebra, the quantum function algebra
`O_q(SL₂)` with generators `a`, `b`, `c`, `d`.

For `𝔤 = sl₂` and `q² ≠ 1` the two Hopf algebras are in duality, and each counit is the pairing with
the unit of the other algebra.  The algebras themselves are not isomorphic, so the two counits are
different maps.  A quantum group of `sl₂` is that of a Cartan datum `D` with one index, of
symmetriser `1`, and of its root lattice.

## Main results

* `Published.Links.Counit.counitHom_counitAlgHom`: the duality of the two counits.
* `Published.Links.Counit.isEmpty_algEquiv`: the two algebras are not isomorphic.
-/

noncomputable section

open Coalgebra Bialgebra.FRT WithConv
open scoped TensorProduct

namespace Published.Links.Counit

variable {I : Type*} [Unique I] {D : Canon.CartanDatum I} (hD : D.d default = 1)
  {k : Type*} [Field k] {q : kˣ} (hq : (q : k) ^ 2 ≠ 1)

/-- The coordinate of the simple root. -/
@[simp]
theorem root_default (i : I) : D.rootLattice.root i default = 1 := by
  rw [Unique.eq_default i]
  simp [Canon.CartanDatum.rootLattice]

/-- The two-dimensional representation of the quantum group of `sl₂`. -/
def vectorRep : Canon.QuantumGroup D.rootLattice q →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  Canon.QuantumGroup.lift (fun _ => !![0, 1; 0, 0]) (fun _ => !![0, 0; 1, 0])
    (fun γ => !![((q ^ γ default : kˣ) : k), 0; 0, ((q ^ (-γ default) : kˣ) : k)]) fun a b h => by
    have hc (i : I) (γ : I →₀ ℤ) : (D.d i : ℤ) * D.rootLattice.coroot i γ = 2 * γ default := by
      obtain rfl := Unique.eq_default i
      rw [hD, Finsupp.unique_ext (f := γ) (g := Finsupp.single default (γ default)) (by simp)]
      simp [Canon.CartanDatum.rootLattice, Finsupp.linearCombination_single, D.a_self, mul_comm]
    cases h with
    | K_zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | K_add γ δ =>
      ext i j; fin_cases i <;> fin_cases j <;> simp [_root_.zpow_add, mul_comm]
    | K_mul_E γ i =>
      rw [hc, two_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [_root_.zpow_add₀]
    | K_mul_F γ i =>
      rw [hc, two_mul]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [_root_.zpow_add₀, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ q.ne_zero)]
    | E_mul_F_self i =>
      have hi : D.d i = 1 := by rw [Unique.eq_default i, hD]
      have h : (q : k) - (q : k)⁻¹ ≠ 0 := fun h => hq (by
        rw [pow_two]; nth_rw 2 [sub_eq_zero.1 h]; exact mul_inv_cancel₀ q.ne_zero)
      have h' : ((q : k) - (q : k)⁻¹)⁻¹ * ((q : k)⁻¹ - q) = -1 := by
        rw [← neg_sub (q : k), mul_neg, inv_mul_cancel₀ h]
      rw [hi, pow_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [h, h']
    | E_mul_F_ne i j h => exact absurd (Subsingleton.elim i j) h
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h

/-- The action of `E`. -/
@[simp]
theorem vectorRep_E (i : I) :
    vectorRep hD hq (Canon.QuantumGroup.E i) = !![0, 1; 0, 0] :=
  Canon.QuantumGroup.lift_E _ _ _ _ i

/-- The action of `F`. -/
@[simp]
theorem vectorRep_F (i : I) :
    vectorRep hD hq (Canon.QuantumGroup.F i) = !![0, 0; 1, 0] :=
  Canon.QuantumGroup.lift_F _ _ _ _ i

/-- The action of `K_γ`. -/
@[simp]
theorem vectorRep_K (γ : I →₀ ℤ) :
    vectorRep hD hq (Canon.QuantumGroup.K γ) =
      !![((q ^ γ default : kˣ) : k), 0; 0, ((q ^ (-γ default) : kˣ) : k)] :=
  Canon.QuantumGroup.lift_K _ _ _ _ γ

/-- The vector `e₁ ⊗ e₀ - q e₀ ⊗ e₁` of the tensor square of the representation. -/
def invariant (q : kˣ) : Fin 2 × Fin 2 → k :=
  Pi.single (1, 0) 1 - (q : k) • Pi.single (0, 1) 1

/-- The vector `e₁ ⊗ e₀ - q e₀ ⊗ e₁` is invariant. -/
theorem kronHom_vectorRep_mulVec (x : Canon.QuantumGroup D.rootLattice q) :
    (Bialgebra.kronHom (vectorRep hD hq) (vectorRep hD hq) x).mulVec (invariant q) =
      counit (R := k) x • invariant q := by
  have hz (n : ℤ) : (q : k) ^ n * ((q : k) ^ n)⁻¹ = 1 :=
    mul_inv_cancel₀ (zpow_ne_zero n q.ne_zero)
  have hz' (n : ℤ) : ((q : k) ^ n)⁻¹ * (q : k) ^ n = 1 :=
    inv_mul_cancel₀ (zpow_ne_zero n q.ne_zero)
  have hx : x ∈ (⊤ : Subalgebra k (Canon.QuantumGroup D.rootLattice q)) := Algebra.mem_top
  rw [← Canon.QuantumGroup.adjoin_generators] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [invariant]
    obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨γ, rfl⟩ := hx <;> ext ⟨a, b⟩ <;>
      fin_cases a <;> fin_cases b <;>
      simp [Bialgebra.kronHom_apply, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Canon.QuantumGroup.Ki_eq, hz, hz']
  | algebraMap c =>
    rw [AlgHom.commutes, Bialgebra.counit_algebraMap, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  | add x y _ _ hx hy => rw [map_add, map_add, Matrix.add_mulVec, hx, hy, add_smul]
  | mul x y _ _ hx hy =>
    rw [map_mul, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul, hx, smul_smul,
      Bialgebra.counit_mul, mul_comm]

/-- The covector `e₁ ⊗ e₀ - q e₀ ⊗ e₁` is invariant. -/
theorem vecMul_kronHom_vectorRep (x : Canon.QuantumGroup D.rootLattice q) :
    Matrix.vecMul (invariant q) (Bialgebra.kronHom (vectorRep hD hq) (vectorRep hD hq) x) =
      counit (R := k) x • invariant q := by
  have hz (n : ℤ) : (q : k) ^ n * ((q : k) ^ n)⁻¹ = 1 :=
    mul_inv_cancel₀ (zpow_ne_zero n q.ne_zero)
  have hz' (n : ℤ) : ((q : k) ^ n)⁻¹ * (q : k) ^ n = 1 :=
    inv_mul_cancel₀ (zpow_ne_zero n q.ne_zero)
  have hx : x ∈ (⊤ : Subalgebra k (Canon.QuantumGroup D.rootLattice q)) := Algebra.mem_top
  rw [← Canon.QuantumGroup.adjoin_generators] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [invariant]
    obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨γ, rfl⟩ := hx <;> ext ⟨a, b⟩ <;>
      fin_cases a <;> fin_cases b <;>
      simp [Bialgebra.kronHom_apply, Matrix.sub_vecMul, Matrix.smul_vecMul,
        Canon.QuantumGroup.Ki_eq, hz, hz']
  | algebraMap c =>
    rw [AlgHom.commutes, Bialgebra.counit_algebraMap, Algebra.algebraMap_eq_smul_one,
      Matrix.vecMul_smul, Matrix.vecMul_one]
  | add x y _ _ hx hy => rw [map_add, map_add, Matrix.vecMul_add, hx, hy, add_smul]
  | mul x y _ _ hx hy =>
    rw [map_mul, ← Matrix.vecMul_vecMul, hx, Matrix.smul_vecMul, hy, smul_smul,
      Bialgebra.counit_mul]

/-- A coefficient of the tensor square is a product of two coefficients. -/
theorem kronHom_vectorRep_apply (a b : Fin 2 × Fin 2) (x : Canon.QuantumGroup D.rootLattice q) :
    Bialgebra.kronHom (vectorRep hD hq) (vectorRep hD hq) x a b =
      LinearMap.mul' k k (TensorProduct.map (coordFun (vectorRep hD hq) a.1 b.1).ofConv
        (coordFun (vectorRep hD hq) a.2 b.2).ofConv (comul x)) :=
  Bialgebra.kronHom_apply _ _ x a b

/-- The relations that come from the invariant vector. -/
theorem coordFun_col (a b : Fin 2) :
    coordFun (vectorRep hD hq) a 1 * coordFun (vectorRep hD hq) b 0 -
        (q : k) • (coordFun (vectorRep hD hq) a 0 * coordFun (vectorRep hD hq) b 1) =
      invariant q (a, b) • 1 := by
  ext x
  have h := congrFun (kronHom_vectorRep_mulVec hD hq x) (a, b)
  simp only [invariant, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_single_one] at h
  simpa [kronHom_vectorRep_apply, mul_comm, invariant] using h

/-- The relations that come from the invariant covector. -/
theorem coordFun_row (a b : Fin 2) :
    coordFun (vectorRep hD hq) 1 a * coordFun (vectorRep hD hq) 0 b -
        (q : k) • (coordFun (vectorRep hD hq) 0 a * coordFun (vectorRep hD hq) 1 b) =
      invariant q (a, b) • 1 := by
  ext x
  have h := congrFun (vecMul_kronHom_vectorRep hD hq x) (a, b)
  simp only [invariant, Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.single_one_vecMul] at h
  simpa [kronHom_vectorRep_apply, mul_comm, invariant] using h

/-- The quantum function algebra of `SL₂` as functionals on the quantum group of `sl₂`: the
generators go to the coefficients of the two-dimensional representation. -/
def toFunctional : QuantumSLTwo k q →ₐ[k]
    WithConv (Canon.QuantumGroup D.rootLattice q →ₗ[k] k) :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun ij => coordFun (vectorRep hD hq) ij.1 ij.2, by
    have c00 := coordFun_col hD hq 0 0
    have c01 := coordFun_col hD hq 0 1
    have c10 := coordFun_col hD hq 1 0
    have c11 := coordFun_col hD hq 1 1
    have r00 := coordFun_row hD hq 0 0
    have r10 := coordFun_row hD hq 1 0
    have r11 := coordFun_row hD hq 1 1
    simp only [Fin.isValue, invariant, Pi.sub_apply, ne_eq, Prod.mk.injEq, zero_ne_one, and_true,
      not_false_eq_true, Pi.single_eq_of_ne, Pi.smul_apply, and_false, smul_eq_mul, mul_zero,
      sub_self, zero_smul, one_ne_zero, and_self, Pi.single_eq_same, mul_one, zero_sub, neg_smul,
      sub_zero, one_smul] at c00 c01 c10 c11 r00 r10 r11
    rintro _ _ ⟨⟩ <;> simp only [map_mul, map_smul, map_add, map_one, FreeAlgebra.lift_ι_apply]
    · exact sub_eq_zero.1 c00
    · exact sub_eq_zero.1 r00
    · exact sub_eq_zero.1 r11
    · exact sub_eq_zero.1 c11
    · exact smul_right_injective _ q.ne_zero (sub_right_injective (c10.trans r10.symm))
    · refine smul_right_injective _ q.ne_zero ?_
      simp only [smul_add, smul_smul, Units.mul_inv, one_smul]
      rw [← sub_eq_zero] at c01 ⊢
      rw [← neg_eq_zero, ← c01]
      abel
    · exact sub_eq_iff_eq_add.1 r10⟩

/-- The generators of the quantum function algebra form a comatrix. -/
theorem isComatrix_gen :
    Bialgebra.IsComatrix (k := k)
      (Matrix.of fun i j => (QuantumSLTwo.gen i j : QuantumSLTwo k q)) where
  comul_apply i j := by
    rw [Fin.sum_univ_two]
    exact (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (by simp)
  counit_apply i j := (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (by simp)

/-- The generators of the quantum function algebra generate it. -/
theorem adjoin_gen : Algebra.adjoin k (Set.range fun p : Fin 2 × Fin 2 =>
    (Matrix.of fun i j => (QuantumSLTwo.gen i j : QuantumSLTwo k q)) p.1 p.2) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | grade1 ij => exact Algebra.subset_adjoin ⟨ij, rfl⟩
  | mul a b ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ (ha trivial) (hb trivial)
  | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ (ha trivial) (hb trivial)

/-- **The two counits are dual to each other.**  `Canon.QuantumGroup.counitHom` is the counit of
the quantum group of `sl₂` and `QuantumSLTwo.counitAlgHom` is the counit of the quantum function
algebra of `SL₂`.  There is exactly one Hopf pairing `P` of these two Hopf algebras with the
coefficients of the two-dimensional representation as values on the generators, and the counits are
the maps `x ↦ P x 1` and `a ↦ P 1 a`. -/
theorem counitHom_counitAlgHom :
    ∃ P : Canon.QuantumGroup D.rootLattice q →ₗ[k] QuantumSLTwo k q →ₗ[k] k,
      HopfAlgebra.IsHopfPairing P ∧
      (∀ x i j, P x (QuantumSLTwo.gen i j) = vectorRep hD hq x i j) ∧
      (∀ P' : Canon.QuantumGroup D.rootLattice q →ₗ[k] QuantumSLTwo k q →ₗ[k] k,
        HopfAlgebra.IsHopfPairing P' →
          (∀ x i j, P' x (QuantumSLTwo.gen i j) = vectorRep hD hq x i j) → P' = P) ∧
      (∀ x, Canon.QuantumGroup.counitHom D.rootLattice q x = P x 1) ∧
      ∀ a, QuantumSLTwo.counitAlgHom a = P 1 a := by
  obtain ⟨P, hP⟩ := exists_isDualPairing (ρ := vectorRep hD hq)
    (T := Matrix.of fun i j => (QuantumSLTwo.gen i j : QuantumSLTwo k q)) (toFunctional hD hq)
    fun i j => (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (by simp)
  have h := hP.isHopfPairing isComatrix_gen adjoin_gen
  exact ⟨P, h, hP.apply_gen, fun P' => hP.hopfPairing_unique adjoin_gen,
    fun x => (h.one_right x).symm, fun a => (h.one_left a).symm⟩

/-- The characters of the quantum function algebra of `SL₂` given by the diagonal matrices. -/
def diagonalCharacter (t : kˣ) : QuantumSLTwo k q →ₐ[k] k :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k fun ij => !![(t : k), 0; 0, ((t⁻¹ : kˣ) : k)] ij.1 ij.2, by
      rintro _ _ ⟨⟩ <;> simp⟩

/-- The value of a diagonal character at the first generator. -/
theorem diagonalCharacter_gen (t : kˣ) :
    diagonalCharacter t (QuantumSLTwo.gen 0 0 : QuantumSLTwo k q) = t :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (by simp)

include hD hq in
/-- A character of the quantum group of `sl₂` kills `E` and `F`, and its value at `K` is `±1`. -/
theorem character_values (χ : Canon.QuantumGroup D.rootLattice q →ₐ[k] k) (i : I) :
    χ (Canon.QuantumGroup.E i) = 0 ∧ χ (Canon.QuantumGroup.F i) = 0 ∧
      χ (Canon.QuantumGroup.Ki i) ^ 2 = 1 := by
  have hi : D.d i = 1 := by rw [Unique.eq_default i, hD]
  have hinv : χ (Canon.QuantumGroup.Ki i) *
      χ (Canon.QuantumGroup.K (-D.rootLattice.root i)) = 1 := by
    rw [← map_mul, Canon.QuantumGroup.Ki_eq, Canon.QuantumGroup.K_mul_K_neg, map_one]
  have hK : χ (Canon.QuantumGroup.Ki i) ≠ 0 := left_ne_zero_of_mul_eq_one hinv
  have hE := congrArg χ (Canon.QuantumGroup.Ki_mul_E (R := D.rootLattice) (q := q) i i)
  have hF := congrArg χ (Canon.QuantumGroup.Ki_mul_F (R := D.rootLattice) (q := q) i i)
  have hEF := congrArg χ (Canon.QuantumGroup.E_mul_F_self (R := D.rootLattice) (q := q) i)
  simp only [map_mul, map_smul, map_sub, hi, D.a_self, pow_one, smul_eq_mul, zpow_neg,
    Units.val_inv_eq_inv_val, zpow_ofNat, Units.val_pow_eq_pow_val] at hE hF hEF
  have hne : (q : k) - (q : k)⁻¹ ≠ 0 := fun h => hq (by
    rw [pow_two]; nth_rw 2 [sub_eq_zero.1 h]; exact mul_inv_cancel₀ q.ne_zero)
  have hE0 : χ (Canon.QuantumGroup.E i) = 0 := by
    by_contra h
    refine hq (mul_right_cancel₀ (mul_ne_zero hK h) ?_)
    rw [one_mul, mul_comm (χ (Canon.QuantumGroup.Ki i)), ← hE, mul_comm]
  have hF0 : χ (Canon.QuantumGroup.F i) = 0 := by
    by_contra h
    refine hq (inv_eq_one.1 (mul_right_cancel₀ (mul_ne_zero hK h) ?_))
    rw [one_mul, mul_comm (χ (Canon.QuantumGroup.Ki i)), ← hF, mul_comm]
  refine ⟨hE0, hF0, ?_⟩
  rw [hE0, hF0, mul_zero, sub_self, eq_comm, mul_eq_zero, or_iff_right (inv_ne_zero hne),
    sub_eq_zero] at hEF
  rw [pow_two]
  nth_rw 2 [hEF]
  exact hinv

include hD hq in
/-- **The quantum group of `sl₂` and the quantum function algebra of `SL₂` are different
algebras**: they are not isomorphic. -/
theorem isEmpty_algEquiv :
    IsEmpty (QuantumSLTwo k q ≃ₐ[k] Canon.QuantumGroup D.rootLattice q) := by
  refine ⟨fun e => ?_⟩
  let χ (t : kˣ) : Canon.QuantumGroup D.rootLattice q →ₐ[k] k :=
    (diagonalCharacter t).comp e.symm.toAlgHom
  have hinj {s t : kˣ} (h : χ s (Canon.QuantumGroup.Ki default) =
      χ t (Canon.QuantumGroup.Ki default)) : s = t := by
    let f (u : kˣ) : (I →₀ ℤ) →+ Additive k :=
      { toFun := fun γ => .ofMul (χ u (Canon.QuantumGroup.K γ))
        map_zero' := by rw [Canon.QuantumGroup.K_zero, map_one, ofMul_one]
        map_add' := fun γ δ => by rw [← Canon.QuantumGroup.K_mul_K, map_mul, ofMul_mul] }
    have hf : f s = f t := Finsupp.addHom_ext' fun i => AddMonoidHom.ext_int (by
      have : Finsupp.single i 1 = D.rootLattice.root default := by
        rw [Unique.eq_default i]; rfl
      simpa [f, this, Canon.QuantumGroup.Ki_eq] using h)
    have hχ : χ s = χ t := Canon.QuantumGroup.algHom_ext
      (fun i => by rw [(character_values hD hq _ i).1, (character_values hD hq _ i).1])
      (fun i => by rw [(character_values hD hq _ i).2.1, (character_values hD hq _ i).2.1])
      fun γ => DFunLike.congr_fun hf γ
    have := DFunLike.congr_fun hχ (e (QuantumSLTwo.gen 0 0))
    exact Units.ext (by simpa [χ, diagonalCharacter_gen] using this)
  have hval (s t : kˣ) := sq_eq_sq_iff_eq_or_eq_neg.1
    ((character_values hD hq (χ s) default).2.2.trans
      (character_values hD hq (χ t) default).2.2.symm)
  have hq1 : q ≠ 1 := fun h => hq (by rw [h, Units.val_one, one_pow])
  have h1 := (hval q 1).resolve_left fun h => hq1 (hinj h)
  have h2 := (hval q⁻¹ 1).resolve_left fun h => hq1 (inv_eq_one.1 (hinj h))
  have h3 : q = q⁻¹ := hinj (h1.trans h2.symm)
  exact hq (by rw [pow_two]; nth_rw 2 [h3]; exact q.mul_inv)

end Published.Links.Counit
