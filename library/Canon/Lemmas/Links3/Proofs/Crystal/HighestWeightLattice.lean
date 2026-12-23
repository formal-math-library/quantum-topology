/-
The crystal lattice of an integrable highest weight module in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.HighestWeight
import Canon.Crystal.HighestWeight
import Canon.Lemmas.Crystal.IntegrableUq
import Canon.Lemmas.Crystal.TorusKashiwara
import Canon.Lemmas.Links3.Proofs.Crystal.KashiwaraModule

/-!
# The crystal lattice of a highest weight module in the two parts of the library

For a dominant weight `lam` of a weight lattice, the module `V(lam)` is isomorphic to the highest
weight module of the other part of the library with the numbers `⟨h_i, lam⟩`. The isomorphism takes the
Kashiwara operators and the lattice `L(lam)` of the one library to those of the other. The lattice
is the lattice of words in the Kashiwara operators, applied to the highest weight vector.

## Main definitions

* `Published3.Links.HighestWeightLattice.ofOther`: the isomorphism.

## Main statements

* `Published3.Links.HighestWeightLattice.ofOther_kashiwaraF`,
  `Published3.Links.HighestWeightLattice.ofOther_kashiwaraE`: the Kashiwara operators.
* `Published3.Links.HighestWeightLattice.crystalLattice_eq_wordLattice`,
  `Published3.Links.HighestWeightLattice.ofOther_mem_crystalLattice_iff`: the lattices.
-/

noncomputable section

namespace Published3.Links.HighestWeightLattice

open QuantumGroup

section WordLattice

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M] {ι : Type*}

/-- A word in the operators `f i`, applied to a vector one letter after the other, is the product
of the operators applied to the vector. -/
theorem foldr_eq_prod (f : ι → Module.End (RatFunc ℚ) M) (x : M) (w : List ι) :
    w.foldr (fun i => f i) x = (w.map f).prod x := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.foldr_cons, ih, List.map_cons, List.prod_cons, Module.End.mul_apply]

end WordLattice

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- The lattice `L(lam)` of the integrable highest weight module `V(lam)` is the lattice spanned by
the words in Kashiwara's operators `f̃_i` of `V(lam)`, applied to the highest weight vector. -/
theorem crystalLattice_eq_wordLattice :
    IntegrableModule.crystalLattice W lam hlam =
      Canon.CrystalLattice.wordLattice
        (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
          (IntegrableModule W lam hlam)) (IntegrableModule.vector W lam hlam) := by
  rw [IntegrableModule.crystalLattice, Canon.CrystalLattice.wordLattice]
  exact congrArg (fun f => Submodule.span Crystal.regularAtZero (Set.range f))
    (funext fun w => (foldr_eq_prod _ _ w).symm)

/-- The integrable highest weight module `V(lam)` of the other part of the library, for the numbers
`⟨h_i, lam⟩`, is that of this library. -/
def ofOther : Canon.QuantumGroup.HighestWeightModule C.toOther (IntegrableModule.labels W lam)
    ≃ₗ[RatFunc ℚ] IntegrableModule W lam hlam :=
  IntegrableModule.RootForm.ofOther C (IntegrableModule.labels W lam)

/-- The highest weight vectors correspond. -/
theorem ofOther_vector :
    ofOther W lam hlam (Canon.QuantumGroup.highestWeightVector C.toOther
      (IntegrableModule.labels W lam)) = IntegrableModule.vector W lam hlam :=
  IntegrableModule.RootForm.ofOther_vector C (IntegrableModule.labels W lam)

/-- The Kashiwara operators `f̃_i` correspond, for the root lattice form of the module. -/
theorem rootForm_kashiwaraF (n : I → ℕ) (i : I)
    (v : Canon.QuantumGroup.HighestWeightModule C.toOther n) :
    IntegrableModule.RootForm.ofOther C n
        ((Canon.QuantumGroup.highestWeightModule_isIntegrable C.toOther n).kashiwaraF i v) =
      IntegrableModule.RootForm.kashiwaraF C n i (IntegrableModule.RootForm.ofOther C n v) :=
  KashiwaraModule.map_kashiwaraF (IntegrableModule.RootForm.ofOther C n)
    (fun i v => (IntegrableModule.RootForm.ofOther_E_smul C n i v).trans
      (LinearMap.congr_fun (IntegrableModule.RootForm.toEnd_E C n i).symm _))
    (fun i v => (IntegrableModule.RootForm.ofOther_F_smul C n i v).trans
      (LinearMap.congr_fun (IntegrableModule.RootForm.toEnd_F C n i).symm _))
    (fun i v => (IntegrableModule.RootForm.ofOther_K_smul C n i v).trans
      (LinearMap.congr_fun (IntegrableModule.RootForm.toEnd_K_root C n i).symm _)) _ i v

/-- The Kashiwara operators `ẽ_i` correspond, for the root lattice form of the module. -/
theorem rootForm_kashiwaraE (n : I → ℕ) (i : I)
    (v : Canon.QuantumGroup.HighestWeightModule C.toOther n) :
    IntegrableModule.RootForm.ofOther C n
        ((Canon.QuantumGroup.highestWeightModule_isIntegrable C.toOther n).kashiwaraE i v) =
      IntegrableModule.RootForm.kashiwaraE C n i (IntegrableModule.RootForm.ofOther C n v) :=
  KashiwaraModule.map_kashiwaraE (IntegrableModule.RootForm.ofOther C n)
    (fun i v => (IntegrableModule.RootForm.ofOther_E_smul C n i v).trans
      (LinearMap.congr_fun (IntegrableModule.RootForm.toEnd_E C n i).symm _))
    (fun i v => (IntegrableModule.RootForm.ofOther_F_smul C n i v).trans
      (LinearMap.congr_fun (IntegrableModule.RootForm.toEnd_F C n i).symm _))
    (fun i v => (IntegrableModule.RootForm.ofOther_K_smul C n i v).trans
      (LinearMap.congr_fun (IntegrableModule.RootForm.toEnd_K_root C n i).symm _)) _ i v

/-- The isomorphism takes the Kashiwara operator `f̃_i` of the other part of the library to Kashiwara's
operator `f̃_i` of `V(lam)`. -/
theorem ofOther_kashiwaraF (i : I)
    (v : Canon.QuantumGroup.HighestWeightModule C.toOther (IntegrableModule.labels W lam)) :
    ofOther W lam hlam ((Canon.QuantumGroup.highestWeightModule_isIntegrable C.toOther
        (IntegrableModule.labels W lam)).kashiwaraF i v) =
      Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i (ofOther W lam hlam v) :=
  (rootForm_kashiwaraF (IntegrableModule.labels W lam) i v).trans
    (LinearMap.congr_fun (congrFun (IntegrableModule.kashiwaraF_eq W lam hlam) i) _).symm

/-- The isomorphism takes the Kashiwara operator `ẽ_i` of the other part of the library to Kashiwara's
operator `ẽ_i` of `V(lam)`. -/
theorem ofOther_kashiwaraE (i : I)
    (v : Canon.QuantumGroup.HighestWeightModule C.toOther (IntegrableModule.labels W lam)) :
    ofOther W lam hlam ((Canon.QuantumGroup.highestWeightModule_isIntegrable C.toOther
        (IntegrableModule.labels W lam)).kashiwaraE i v) =
      Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i (ofOther W lam hlam v) :=
  (rootForm_kashiwaraE (IntegrableModule.labels W lam) i v).trans
    (LinearMap.congr_fun (congrFun (IntegrableModule.kashiwaraE_eq W lam hlam) i) _).symm

/-- The isomorphism takes the lattice `L(lam)` of the other part of the library, for the numbers
`⟨h_i, lam⟩`, onto the lattice `L(lam)` of this library. -/
theorem ofOther_mem_crystalLattice_iff
    (v : Canon.QuantumGroup.HighestWeightModule C.toOther (IntegrableModule.labels W lam)) :
    ofOther W lam hlam v ∈ IntegrableModule.crystalLattice W lam hlam ↔
      v ∈ Canon.QuantumGroup.highestWeightCrystalLattice C.toOther
        (IntegrableModule.labels W lam) := by
  have h : IntegrableModule.crystalLattice W lam hlam =
      (Canon.QuantumGroup.highestWeightCrystalLattice C.toOther
        (IntegrableModule.labels W lam)).map
        ((ofOther W lam hlam).toLinearMap.restrictScalars Canon.regularAtZero) := by
    rw [crystalLattice_eq_wordLattice, Canon.QuantumGroup.highestWeightCrystalLattice,
      Canon.CrystalLattice.wordLattice, Canon.CrystalLattice.wordLattice, Submodule.map_span,
      ← Set.range_comp]
    refine congrArg (fun f => Submodule.span Canon.regularAtZero (Set.range f)) (funext fun w => ?_)
    induction w with
    | nil => exact (ofOther_vector W lam hlam).symm
    | cons i w ih =>
      rw [List.foldr_cons, ih]
      exact (ofOther_kashiwaraF W lam hlam i _).symm
  rw [h]
  exact (ofOther W lam hlam).injective.mem_set_image

end Published3.Links.HighestWeightLattice
