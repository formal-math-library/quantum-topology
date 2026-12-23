import Canon.Lemmas.QuantumAffine.QCharacter
import Canon.QuantumGroup.QuantumAffineBorel

/-!
# The series at zero of a type 1 module

On a finite-dimensional type 1 module over the quantum affine algebra the joint generalised
eigenspaces of the modes `φ^+_{i,n}` alone are the ℓ-weight spaces of the monomials: the series at
zero of a monomial determines it. This is how the q-character of such a module becomes the
q-character of its restriction to the Borel algebra.

## Main statements

* `GarsideBaxter.Baxter.plusSpace_monomialLWeight`
* `GarsideBaxter.Baxter.exists_monomial_of_plusSpace_ne_bot`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter.Baxter

open _root_.QuantumAffine (monomialEigen monomialSeries)

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- The ℓ-weight of a monomial: at each node the expansion at zero of its rational function, the
product of the series `q_i (1 - a q_i⁻¹ z) / (1 - a q_i z)` of its variables. -/
noncomputable def monomialLWeight (m : I × ℂˣ →₀ ℤ) : I → PowerSeries ℂ :=
  fun i => ((monomialSeries (qPow C q) i m).toMul : (PowerSeries ℂ)ˣ)

variable {C q}

/-- The coefficients of the ℓ-weight of a monomial are its eigenvalues at zero. -/
theorem coeff_monomialLWeight (m : I × ℂˣ →₀ ℤ) (i : I) (n : ℕ) :
    PowerSeries.coeff n (monomialLWeight C q m i) = monomialEigen C.d q m (.inl (i, n)) :=
  rfl

/-- The ℓ-weight of a monomial determines it. -/
theorem monomialLWeight_injective (hq : ¬ IsOfFinOrder q) :
    Function.Injective (monomialLWeight C q) := fun m m' h => by
  refine _root_.QuantumAffine.monomialSeries_injective
    (fun i hf => hq (hf.of_pow (C.d_pos i).ne')) fun j => ?_
  exact congrArg Additive.ofMul (Units.ext (congrFun h j))

variable (C q) (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]

/-- The joint generalised eigenspace of the modes `φ^+_{i,n}` for the eigenvalues `Ψ`. -/
noncomputable def plusSpace (Ψ : I → PowerSeries ℂ) : Submodule ℂ V :=
  ⨅ (x : I × ℕ), (phiMode C q V 1 x.1 x.2).maxGenEigenspace (PowerSeries.coeff x.2 (Ψ x.1))

variable {C q V}

/-- The joint generalised eigenspaces of the modes at zero are independent. -/
theorem iSupIndep_plusSpace (hc : ∀ v : V, cHalf C q 1 • v = v) :
    iSupIndep (plusSpace C q V) := by
  have hinj : Function.Injective fun (Ψ : I → PowerSeries ℂ) (x : I × ℕ) =>
      PowerSeries.coeff x.2 (Ψ x.1) := fun Ψ Ψ' h =>
    funext fun i => PowerSeries.ext fun n => congrFun h (i, n)
  exact (End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun x : I × ℕ => phiMode C q V 1 x.1 x.2) fun x y _ =>
      End.mapsTo_maxGenEigenspace_of_comm (commute_phiMode hc _ _ _ _ _ _) _).comp hinj

variable [Fintype I] [DecidableEq I] [FiniteDimensional ℂ V]

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ V] in
/-- An eigenspace of all the Cartan modes lies in that of the modes at zero. -/
theorem lSpace_le_plusSpace (h1 : IsTypeOne C q V) (hq : ¬ IsOfFinOrder q) (m : I × ℂˣ →₀ ℤ) :
    (loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)).lSpace (monomialEigen C.d q m) ≤
      plusSpace C q V (monomialLWeight C q m) :=
  le_iInf fun x => (iInf_le _ (.inl x)).trans_eq (by rw [coeff_monomialLWeight]; rfl)

/-- The sums of the eigenspaces of the monomials other than those of a given series at zero. -/
theorem iSup_lSpace_le_iSup_plusSpace (hC : C.IsFiniteType) (h1 : IsTypeOne C q V)
    (hq : ¬ IsOfFinOrder q) (p : _root_.QuantumAffine.CartanIndex I → ℂ)
    (Ψ : I → PowerSeries ℂ) (h : ∀ m, p = monomialEigen C.d q m → monomialLWeight C q m ≠ Ψ) :
    (loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)).lSpace p ≤
      ⨆ Φ ∈ {Φ : I → PowerSeries ℂ | Φ ≠ Ψ}, plusSpace C q V Φ := by
  rcases eq_or_ne ((loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)).lSpace p) ⊥ with h0 | h0
  · rw [h0]
    exact bot_le
  obtain ⟨m, rfl⟩ := exists_monomial hC hC.shortStrings h1 hq h0
  exact (lSpace_le_plusSpace h1 hq m).trans (le_biSup (plusSpace C q V) (h m rfl))

/-- **The series at zero suffice.** The eigenspace of the modes at zero for the series of a
monomial is the eigenspace of that monomial. -/
theorem plusSpace_monomialLWeight (hC : C.IsFiniteType) (h1 : IsTypeOne C q V)
    (hq : ¬ IsOfFinOrder q) (m : I × ℂˣ →₀ ℤ) :
    plusSpace C q V (monomialLWeight C q m) =
      (loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)).lSpace (monomialEigen C.d q m) := by
  set A := loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)
  refine le_antisymm (fun v hv => ?_) (lSpace_le_plusSpace h1 hq m)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
    ((A.lSpace_sup_otherSpaces (monomialEigen C.d q m)).symm ▸ Submodule.mem_top :
      v ∈ A.lSpace _ ⊔ A.otherSpaces _)
  have hb' : b ∈ ⨆ Φ ∈ {Φ : I → PowerSeries ℂ | Φ ≠ monomialLWeight C q m}, plusSpace C q V Φ := by
    refine (iSup₂_le fun p hp => iSup_lSpace_le_iSup_plusSpace hC h1 hq p _ ?_ :
      A.otherSpaces (monomialEigen C.d q m) ≤ _) hb
    rintro m' rfl he
    exact hp (congrArg _ (monomialLWeight_injective hq he))
  rw [Submodule.disjoint_def.mp (iSupIndep_plusSpace h1.1 (monomialLWeight C q m)) b
    ((Submodule.add_mem_iff_right _ (lSpace_le_plusSpace h1 hq m ha)).mp hv) hb', add_zero]
  exact ha

/-- Every eigenvalue of the modes at zero is the series of a monomial. -/
theorem exists_monomial_of_plusSpace_ne_bot (hC : C.IsFiniteType) (h1 : IsTypeOne C q V)
    (hq : ¬ IsOfFinOrder q) {Ψ : I → PowerSeries ℂ} (hΨ : plusSpace C q V Ψ ≠ ⊥) :
    ∃ m, Ψ = monomialLWeight C q m := by
  by_contra hne
  push Not at hne
  set A := loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)
  refine hΨ (eq_bot_iff.mpr fun v hv => ?_)
  refine Submodule.disjoint_def.mp (iSupIndep_plusSpace h1.1 Ψ) v hv ?_
  refine (?_ : (⊤ : Submodule ℂ V) ≤ _) Submodule.mem_top
  rw [← A.iSup_lSpace]
  exact iSup_le fun p =>
    iSup_lSpace_le_iSup_plusSpace hC h1 hq p Ψ fun m _ he => hne m he.symm

/-- The dimension of the eigenspace of the modes at zero for a monomial is its coefficient in the
q-character. -/
theorem finrank_plusSpace_monomialLWeight (hC : C.IsFiniteType) (h1 : IsTypeOne C q V)
    (hq : ¬ IsOfFinOrder q) (m : I × ℂˣ →₀ ℤ) :
    (finrank ℂ (plusSpace C q V (monomialLWeight C q m)) : ℤ) = (qCharacter C q V).coeff m := by
  rw [coeff_qCharacter h1 hq, plusSpace_monomialLWeight hC h1 hq]

end GarsideBaxter.Baxter
