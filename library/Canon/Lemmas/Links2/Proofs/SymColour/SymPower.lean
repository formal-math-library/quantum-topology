import Canon.Lemmas.Homfly.SymmetricColoured.ModelBraiding
import Canon.Lemmas.QuantumGroup.HighestWeight.SimplePointed
import Canon.Lemmas.QuantumGroup.IntegrableWeightLattice
import Canon.Lemmas.QuantumGroup.Reducibility.Semisimple
import Canon.Lemmas.Tilting.Ribbon.WeylIntegralForm

/-!
# Symmetric powers in monomials and the official modules of highest weight `n ω₁`

The proofs on invariants coloured by symmetric powers let the quantum group of type `A_m` act on the
monomials of degree `n` in the colours `0, …, m`. This file proves that over `ℚ(q)` this is the
official integrable module `V(n ω₁)`, for every weight lattice: there is an isomorphism of modules
that carries the highest weight vector to the highest monomial. So `V(n ω₁)` has a basis of
monomials.

## Main definitions

* `Published2.Links.SymColour.SymPower m n`: the module of monomials over `ℚ(q)`.
* `Published2.Links.SymColour.symPowerEquiv`: the isomorphism.
* `Published2.Links.SymColour.monomialBasis`: the basis of the official module.

## Main results

* `Published2.Links.SymColour.isSimpleModule_symPower`: the module of monomials is simple.
* `Published2.Links.SymColour.F_smul_monomialBasis`, `K_neg_smul_monomialBasis`: the generators on
  the basis.
-/

noncomputable section

open QuantumGroup hiding qInt qInt_zero qInt_ne_zero
open Homfly.SymColour QuantumGroup.CartanDatum
open Finsupp (single)

namespace Published2.Links.SymColour

/-! ### The entries of the monomial module -/

section Entries

variable {K : Type*} [Field K] (v : Kˣ) {m n : ℕ}

/-- An entry of `E_i` on the monomials. -/
theorem monoRep_E_apply (i : Fin m) (r c : Mono m n) :
    monoRep v m n (Uq.E K _ _ i) r c =
      if r.1 = raiseMono i c.1 then qInt v (c.1 ((i : ℕ) + 1)) else 0 := by
  classical
  rw [monoRep, Uq.liftRootLattice_E, monoE, Matrix.shiftMatrix, Matrix.of_apply]
  by_cases h : c.1 ((i : ℕ) + 1) = 0
  · simp only [Mono.vec, occ, h, Nat.cast_zero, qInt_zero, ite_self]
  · rw [Mono.vec, Mono.vec, ← occ_raiseMono h]
    exact if_congr occ_injective.eq_iff rfl rfl

/-- An entry of `F_i` on the monomials. -/
theorem monoRep_F_apply (i : Fin m) (r c : Mono m n) :
    monoRep v m n (Uq.F K _ _ i) r c =
      if r.1 = lowerMono i c.1 then qInt v (c.1 (i : ℕ)) else 0 := by
  classical
  rw [monoRep, Uq.liftRootLattice_F, monoF, Matrix.shiftMatrix, Matrix.of_apply]
  by_cases h : c.1 (i : ℕ) = 0
  · simp only [Mono.vec, occ, h, Nat.cast_zero, qInt_zero, ite_self]
  · have h1 : occ c.1 + -stepVec (i : ℕ) = occ (lowerMono i c.1) := by
      rw [occ_lowerMono h, sub_eq_add_neg]
    rw [Mono.vec, Mono.vec, h1]
    exact if_congr occ_injective.eq_iff rfl rfl

/-- An entry of `K_i` on the monomials. -/
theorem monoRep_K_apply (i : Fin m) (r c : Mono m n) :
    monoRep v m n (Uq.K K _ _ (single i 1)) r c =
      if r = c then ((v ^ rootDegree i c.1 : Kˣ) : K) else 0 := by
  classical
  rw [monoRep, Uq.liftRootLattice_K_single]
  show monoK v (i : ℕ) 1 r c = _
  rw [monoK, Matrix.shiftMatrix, Matrix.of_apply]
  refine if_congr (by rw [add_zero, Mono.vec_injective.eq_iff]) ?_ rfl
  rw [rootDegree, one_mul]
  rfl

end Entries

/-! ### The module -/

section Module

variable (m n : ℕ)

/-- The quantum group of type `A_m` over `ℚ(q)`, with the torus of the root lattice. -/
abbrev QuantumSL : Type :=
  Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (typeA m))

/-- The functions on the monomials of degree `n` in the colours `0, …, m`, with coefficients in
`ℚ(q)`: the `n`-th symmetric power of the vector module. -/
def SymPower : Type := Mono m n → RatFunc ℚ

instance : AddCommGroup (SymPower m n) := inferInstanceAs (AddCommGroup (Mono m n → RatFunc ℚ))

instance : Module (RatFunc ℚ) (SymPower m n) :=
  inferInstanceAs (Module (RatFunc ℚ) (Mono m n → RatFunc ℚ))

instance : FiniteDimensional (RatFunc ℚ) (SymPower m n) :=
  inferInstanceAs (FiniteDimensional (RatFunc ℚ) (Mono m n → RatFunc ℚ))

/-- The operators of the quantum group on the monomials. -/
def symPowerRep : QuantumSL m →ₐ[RatFunc ℚ]
    Module.End (RatFunc ℚ) (SymPower m n) :=
  Matrix.toLinAlgEquiv'.toAlgHom.comp (monoRep (genericParameter ℚ) m n)

instance : Module (QuantumSL m)
    (SymPower m n) :=
  Module.compHom _ (symPowerRep m n).toRingHom

instance : IsScalarTower (RatFunc ℚ)
    (QuantumSL m) (SymPower m n) :=
  IntegrableModule.isScalarTower_compHom (symPowerRep m n)

variable {m n}

/-- A monomial as a vector of the module. -/
def SymPower.single (a : Mono m n) : SymPower m n := Pi.single a 1

/-- The monomials form a basis. -/
def SymPower.basis : Module.Basis (Mono m n) (RatFunc ℚ) (SymPower m n) :=
  Pi.basisFun (RatFunc ℚ) (Mono m n)

/-- The basis vectors are the monomials. -/
theorem SymPower.basis_apply (a : Mono m n) : SymPower.basis a = SymPower.single a :=
  Pi.basisFun_apply _ _ a

/-- The value of an element of the quantum group on a monomial. -/
theorem smul_single_apply
    (u : QuantumSL m) (a r : Mono m n) :
    (u • SymPower.single a : SymPower m n) r = monoRep (genericParameter ℚ) m n u r a :=
  congrFun (Matrix.mulVec_single_one _ a) r

/-- The indeterminate is not a root of unity. -/
theorem not_isOfFinOrder_genericParameter : ¬ IsOfFinOrder (genericParameter ℚ) := fun h => by
  obtain ⟨j, hj, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact IntegrableModule.mk0_X_pow_ne_one j hj.ne' h1

/-- The highest monomial generates the module. -/
theorem span_single_top : Submodule.span
    (QuantumSL m)
      {SymPower.single (Mono.top m n)} = ⊤ := by
  have h (a : Mono m n) : SymPower.single a ∈ Submodule.span
      (QuantumSL m)
        {SymPower.single (Mono.top m n)} := by
    induction hk : pathWeight a.1 using Nat.strong_induction_on generalizing a with
    | _ k ih =>
      by_cases htop : a = Mono.top m n
      · exact Submodule.subset_span (by rw [htop]; rfl)
      obtain ⟨i, hi⟩ := exists_apply_succ_ne_zero htop
      have hb := ih _ (hk ▸ pathWeight_raiseMono_lt hi) ⟨_, raiseMono_mem a hi⟩ rfl
      have hne : qInt (genericParameter ℚ) (raiseMono i a.1 (i : ℕ)) ≠ 0 :=
        qInt_ne_zero not_isOfFinOrder_genericParameter (by rw [raiseMono_apply_self]; omega)
      have hF : SymPower.single a =
          ((qInt (genericParameter ℚ) (raiseMono i a.1 (i : ℕ)))⁻¹ •
              (Uq.F _ _ _ i : QuantumSL m)) •
            SymPower.single (⟨_, raiseMono_mem a hi⟩ : Mono m n) := by
        funext r
        rw [smul_single_apply, map_smul, Matrix.smul_apply, monoRep_F_apply, lowerMono_raiseMono hi]
        simp only [SymPower.single, Pi.single_apply, Subtype.ext_iff]
        split_ifs
        · exact (inv_mul_cancel₀ hne).symm
        · exact (mul_zero _).symm
      rw [hF]
      exact Submodule.smul_mem _ _ hb
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ a, x a • SymPower.single a := pi_eq_sum_univ' (R := RatFunc ℚ) x
  rw [hx]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [← algebraMap_smul
    (QuantumSL m) (x a)]
  exact Submodule.smul_mem _ _ (h a)

/-- The torus multiplies a monomial by a power of `q`. -/
theorem K_smul_single (a : Mono m n) (i : Fin m) :
    (Uq.K _ _ _ (single i 1) : QuantumSL m) • SymPower.single a =
      ((genericParameter ℚ ^ rootDegree i a.1 : (RatFunc ℚ)ˣ) : RatFunc ℚ) • SymPower.single a := by
  funext r
  rw [smul_single_apply, monoRep_K_apply]
  show _ = ((genericParameter ℚ ^ rootDegree i a.1 : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
    (Pi.single a 1 : Mono m n → RatFunc ℚ) r
  rw [Pi.single_apply, mul_ite, mul_one, mul_zero]

/-- The inverse of the torus element on a monomial. -/
theorem K_neg_smul_single (a : Mono m n) (i : Fin m) :
    (Uq.K _ _ _ (-single i 1) : QuantumSL m) • SymPower.single a =
      ((genericParameter ℚ ^ (-rootDegree i a.1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        SymPower.single a := by
  have h := congrArg ((Uq.K _ _ _ (-single i 1) : QuantumSL m) • ·) (K_smul_single a i)
  simp only [smul_smul, Uq.K_neg_mul_K, one_smul] at h
  rw [smul_comm] at h
  nth_rewrite 2 [h]
  rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- The highest monomial is killed by the raising operators. -/
theorem E_smul_single_top (i : Fin m) :
    (Uq.E _ _ _ i : QuantumSL m) • SymPower.single (Mono.top m n) = 0 := by
  funext r
  rw [smul_single_apply, monoRep_E_apply]
  have h : (Mono.top m n).1 ((i : ℕ) + 1) = 0 := by simp [Mono.top]
  rw [h, Nat.cast_zero, qInt_zero, ite_self]
  rfl

variable {N : Fin m → ℕ} (hN : ∀ i, N i = if (i : ℕ) = 0 then n else 0)
include hN

/-- The exponent by which the torus acts on the highest monomial. -/
theorem rootDegree_top (i : Fin m) : rootDegree i (Mono.top m n).1 = N i := by
  rw [hN, rootDegree]
  have h : (Mono.top m n).1 ((i : ℕ) + 1) = 0 := by simp [Mono.top]
  rw [h, Nat.cast_zero, sub_zero, Mono.top, Finsupp.single_apply]
  exact congrArg _ (if_congr eq_comm rfl rfl)

/-- The highest monomial is a highest weight vector of weight `n ω₁`. -/
theorem isHighestWeightVector_single_top :
    IsHighestWeightVector (genericParameter ℚ) (RootDatum.rootLattice (typeA m)) (SymPower m n)
      ((typeA m).weight fun i => (N i : ℤ)) (SymPower.single (Mono.top m n)) := by
  refine ⟨fun h => one_ne_zero (α := RatFunc ℚ) ?_,
    mem_weightSpace_rootLattice_iff.2 fun i => ?_, E_smul_single_top⟩
  · have := congrFun h (Mono.top m n)
    rwa [SymPower.single, Pi.single_eq_same] at this
  · rw [K_smul_single, rootDegree_top hN, weight_single]
    have hd : ((typeA m).d i : ℤ) = 1 := rfl
    rw [hd, one_mul, one_mul]

/-- The symmetric power is a simple module. -/
theorem isSimpleModule_symPower : IsSimpleModule (QuantumSL m) (SymPower m n) := by
  have hv := isHighestWeightVector_single_top (n := n) hN
  have hprim : Uq.IsPrimitive (genericParameter ℚ) (RootDatum.rootLattice (typeA m))
      (SymPower.single (Mono.top m n))
      (fun i => ((genericParameter ℚ ^ (N i : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) N :=
    { E_smul := hv.2.2
      K_smul := fun i => by rw [LatticeDatum.rootLattice_root, K_smul_single, rootDegree_top hN]
      sq := fun i => by
        have hd : ((typeA m).d i : ℤ) = 1 := rfl
        rw [hd, one_mul, two_mul, zpow_add, Units.val_mul, sq] }
  have hR : AddSubgroup.closure (Set.range (RootDatum.rootLattice (typeA m)).root) = ⊤ := by
    rw [← closure_range_single_one]
    exact congrArg _ (congrArg _ (funext (LatticeDatum.rootLattice_root (typeA m))))
  have h := Uq.isSimpleModule_span_singleton (isFiniteType_typeA m)
    IntegrableModule.mk0_X_pow_ne_one hR hprim hv.1
  rw [span_single_top] at h
  exact (Submodule.topEquiv (R := QuantumSL m) (M := SymPower m n)).isSimpleModule_iff.mp h

/-- The official module of highest weight `n ω₁` is the symmetric power, by an isomorphism that
carries the highest weight vector to the highest monomial. -/
theorem exists_rootForm_equiv_symPower :
    ∃ e : IntegrableModule.RootForm (typeA m) N ≃ₗ[QuantumSL m] SymPower m n,
      e (IntegrableModule.RootForm.vector (typeA m) N) = SymPower.single (Mono.top m n) := by
  obtain ⟨e, he⟩ := Tilting.exists_equiv_simpleModule_vector (typeA m) N
    (isFiniteType_typeA m)
  have := isSimpleModule_symPower (n := n) hN
  obtain ⟨e', he'⟩ := exists_equiv_simpleModule_apply_eq (V := SymPower m n)
    (Uq.serreDatum_wt_ne_one IntegrableModule.mk0_X_pow_ne_one
      (LatticeDatum.separates_rootLattice (typeA m) (isFiniteType_typeA m)))
    (isHighestWeightVector_single_top (n := n) hN)
  refine ⟨e.trans e'.symm, ?_⟩
  rw [LinearEquiv.trans_apply, he, LinearEquiv.symm_apply_eq, he']
  rfl

end Module

/-! ### The monomial basis of the official module -/

section Basis

variable {P : Type*} [AddCommGroup P] {m : ℕ} (W : WeightLattice (typeA m) P) {lam : P}
  (hlam : W.IsDominant lam) {n : ℕ}
  (hn : ∀ i, W.coroot i lam = if (i : ℕ) = 0 then (n : ℤ) else 0)

include hn in
/-- The numbers of a multiple of the first fundamental weight. -/
theorem labels_eq (i : Fin m) :
    IntegrableModule.labels W lam i = if (i : ℕ) = 0 then n else 0 := by
  rw [IntegrableModule.labels, hn]
  split_ifs <;> rfl

/-- The isomorphism of the official module of highest weight `n ω₁` with the symmetric power that
carries the highest weight vector to the highest monomial. -/
def symPowerEquiv : IntegrableModule W lam hlam ≃ₗ[QuantumSL m] SymPower m n :=
  (exists_rootForm_equiv_symPower (labels_eq W hn)).choose

/-- The highest weight vector is the highest monomial. -/
theorem symPowerEquiv_vector :
    symPowerEquiv W hlam hn (IntegrableModule.vector W lam hlam) = SymPower.single (Mono.top m n) :=
  (exists_rootForm_equiv_symPower (labels_eq W hn)).choose_spec

/-- The monomials as a basis of the official module of highest weight `n ω₁`. -/
def monomialBasis : Module.Basis (Mono m n) (RatFunc ℚ) (IntegrableModule W lam hlam) :=
  SymPower.basis.map ((symPowerEquiv W hlam hn).restrictScalars (RatFunc ℚ)).symm

/-- A basis vector is the monomial that it belongs to. -/
theorem symPowerEquiv_monomialBasis (a : Mono m n) :
    symPowerEquiv W hlam hn (monomialBasis W hlam hn a) = SymPower.single a := by
  rw [monomialBasis, Module.Basis.map_apply, SymPower.basis_apply]
  exact (symPowerEquiv W hlam hn).apply_symm_apply _

/-- The highest weight vector is the basis vector of the highest monomial. -/
theorem monomialBasis_top :
    monomialBasis W hlam hn (Mono.top m n) = IntegrableModule.vector W lam hlam :=
  (symPowerEquiv W hlam hn).injective
    ((symPowerEquiv_monomialBasis W hlam hn _).trans (symPowerEquiv_vector W hlam hn).symm)

/-- Two vectors are proportional in the official module when they are in the symmetric power. -/
theorem eq_smul_monomialBasis {x : IntegrableModule W lam hlam} {c : RatFunc ℚ} {a : Mono m n}
    (h : symPowerEquiv W hlam hn x = c • SymPower.single a) :
    x = c • monomialBasis W hlam hn a := by
  refine ((symPowerEquiv W hlam hn).restrictScalars (RatFunc ℚ)).injective ?_
  rw [map_smul]
  exact h.trans (congrArg (c • ·) (symPowerEquiv_monomialBasis W hlam hn a).symm)

/-- The lowering operator `F_i` on a basis vector whose monomial has a box of the colour `i`. -/
theorem F_smul_monomialBasis (i : Fin m) {a : Mono m n} (h : a.1 (i : ℕ) ≠ 0) :
    Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i • monomialBasis W hlam hn a =
      qInt (genericParameter ℚ) (a.1 (i : ℕ)) •
        monomialBasis W hlam hn ⟨lowerMono i a.1, lowerMono_mem i.isLt a h⟩ := by
  rw [← IntegrableModule.rootLattice_F_smul]
  refine eq_smul_monomialBasis W hlam hn ?_
  rw [map_smul, symPowerEquiv_monomialBasis]
  funext r
  rw [smul_single_apply, monoRep_F_apply]
  show _ = _ * (Pi.single _ 1 : Mono m n → RatFunc ℚ) r
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Subtype.ext_iff]

/-- The lowering operator `F_i` kills a basis vector whose monomial has no box of the colour
`i`. -/
theorem F_smul_monomialBasis_eq_zero (i : Fin m) {a : Mono m n} (h : a.1 (i : ℕ) = 0) :
    Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i • monomialBasis W hlam hn a = 0 := by
  rw [← IntegrableModule.rootLattice_F_smul]
  refine (symPowerEquiv W hlam hn).injective ?_
  rw [map_smul, symPowerEquiv_monomialBasis, map_zero]
  funext r
  rw [smul_single_apply, monoRep_F_apply, h, Nat.cast_zero, qInt_zero, ite_self]
  rfl

/-- The element `K_i⁻¹ = q ^ (-h_i)` of the torus on a basis vector. -/
theorem K_neg_smul_monomialBasis (i : Fin m) (a : Mono m n) :
    Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum (-W.torusDatum.root i) •
        monomialBasis W hlam hn a =
      ((genericParameter ℚ ^ (-rootDegree i a.1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        monomialBasis W hlam hn a := by
  have h : (-single i 1 : Fin m →₀ ℤ).sum (fun j k => k • (typeA m).d j • W.coroot j) =
      -W.torusDatum.root i := by
    rw [← Finsupp.single_neg, Finsupp.sum_single_index
      (h := fun j k => k • (typeA m).d j • W.coroot j) (zero_smul _ _), neg_one_smul]
    rfl
  rw [← h, ← IntegrableModule.rootLattice_K_smul]
  refine eq_smul_monomialBasis W hlam hn ?_
  rw [map_smul, symPowerEquiv_monomialBasis, K_neg_smul_single]

end Basis

end Published2.Links.SymColour
