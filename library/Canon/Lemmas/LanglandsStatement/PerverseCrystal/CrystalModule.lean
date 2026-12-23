import Canon.Lemmas.DerivedGeometry.SheafSuspensions
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.LineCharts
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.StableModules
import Mathlib.Algebra.MvPolynomial.PDeriv
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Derivations

/-!
# The module of a crystal on affine space

The value at the identity of affine space is an exact functor from crystals to modules over the
polynomials.  On the line the coconnective crystals are those whose module has no homology in
degrees at least zero, and if a power of the coordinate kills the homology of a crystal, so does the
one below.

## Main definitions and results

* `LanglandsStatement.crystalModule`: the functor.
* `LanglandsStatement.coconnectiveAt_line_iff`: coconnective crystals on the line.
* `LanglandsStatement.smul_eq_zero_of_derivation`: the annihilator of the homology.
-/

universe u

open CategoryTheory Limits Pretriangulated Simplicial Opposite SSet InfinityCat SatakeTheory

noncomputable section

namespace LanglandsStatement

open DerivedGeometry Prestack

variable (k : Type u) [Field k] [CharZero k] (n : ℕ)

/-- The value of crystals at the identity of affine space. -/
abbrev affineSpaceValue : (QCoh (affineSpacePrestack k n).deRham : SSet.{u + 1}) ⟶
    moduleCategory (polynomialDGAlgebra k n) :=
  underlyingEvaluation _ (affineSpaceChart k n)

/-- It keeps small colimits. -/
theorem preservesSmallColimits_affineSpaceValue :
    SSet.PreservesSmallColimits.{u} (affineSpaceValue k n) := by
  obtain ⟨hY, hcol⟩ := SheafSuspensions.qcoh_stable_colimits (affineSpacePrestack k n).deRham
  have := hY.quasicategory
  have := quasicategory_moduleCategory (polynomialDGAlgebra k n)
  exact (preservesSmallColimits_iff _).2 fun K hK d z hd => (hcol K hK d z hd.1).1 hd _

/-- The triangulated homotopy category of crystals on affine space. -/
abbrev StableCrystals :=
  StableHomotopy (SheafSuspensions.qcoh_stable_colimits (affineSpacePrestack k n).deRham).1

/-- The module of a crystal. -/
abbrev crystalModule : StableCrystals k n ⥤ StableModules (polynomialDGAlgebra k n) :=
  StableHomotopy.map _ _ (affineSpaceValue k n)

/-- The modules over the polynomials are linear over them. -/
instance : Linear (polynomialDGAlgebra k n).1.zeroHomology
    (StableModules (polynomialDGAlgebra k n)) :=
  stableModulesLinear (R := polynomialDGAlgebra k n)

variable {k n}

/-- The module of a crystal is its value. -/
theorem exists_crystalModule_eq
    (F : (QCoh (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ M : SemifreeModule (polynomialDGAlgebra k n).1.obj,
      (crystalModule k n).obj (stableObj _ F) = stableModule M ∧
        valueTuple _ F (affineSpaceChart k n) = oneTuple (polynomialDGAlgebra k n) M := by
  obtain ⟨M, hM⟩ := exists_eq_moduleObject ((affineSpaceValue k n).app _ F)
  exact ⟨M, congrArg (stableObj _) hM, (tupleOf_moduleCategoryIncl _ _).trans (congrArg (oneTuple _)
    ((congrArg (moduleOf _) hM).trans (moduleOf_moduleObject M)))⟩

/-- **The annihilator of the homology of a crystal is closed under derivations.** -/
theorem smul_eq_zero_of_derivation (F : StableCrystals k n) {m : ℤ}
    (D : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k))
    {f : MvPolynomial (Fin n) k}
    (hf : ∀ g : (stableUnit (polynomialDGAlgebra k n))⟦m⟧ ⟶ (crystalModule k n).obj F,
      (polynomialHomologyEquiv k n).symm f • g = 0)
    (g : (stableUnit (polynomialDGAlgebra k n))⟦m⟧ ⟶ (crystalModule k n).obj F) :
    (polynomialHomologyEquiv k n).symm (D f) • g = 0 := by
  obtain ⟨F, rfl⟩ := exists_stableObj_eq F
  obtain ⟨M, hF, hM⟩ := exists_crystalModule_eq F
  revert hf g
  rw [hF]
  intro hf g
  obtain ⟨L⟩ := nonempty_homology_linearEquiv M m
  refine L.injective ?_
  rw [map_smul, map_zero]
  refine smul_homology_eq_zero F hM D (fun x => ?_) _
  obtain ⟨g, rfl⟩ := L.surjective x
  rw [← map_smul, hf, map_zero]

/-- If a power of the coordinate kills the homology of a crystal on the line, so does the one
below. -/
theorem pow_smul_eq_zero_of_succ (F : StableCrystals k 1) {m : ℤ} {j : ℕ}
    (h : ∀ g : (stableUnit (polynomialDGAlgebra k 1))⟦m⟧ ⟶ (crystalModule k 1).obj F,
      (polynomialHomologyEquiv k 1).symm (MvPolynomial.X 0) ^ (j + 1) • g = 0)
    (g : (stableUnit (polynomialDGAlgebra k 1))⟦m⟧ ⟶ (crystalModule k 1).obj F) :
    (polynomialHomologyEquiv k 1).symm (MvPolynomial.X 0) ^ j • g = 0 := by
  let D : Derivation k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k) :=
    (j + 1 : k)⁻¹ • MvPolynomial.pderiv 0
  have hD : D (MvPolynomial.X 0 ^ (j + 1)) = MvPolynomial.X 0 ^ j := by
    rw [Derivation.smul_apply, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self,
      Nat.add_sub_cancel, smul_eq_mul, mul_one, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      Nat.cast_succ, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero j), one_smul]
  rw [← map_pow, ← hD]
  exact smul_eq_zero_of_derivation F D (fun g => by rw [map_pow]; exact h g) g

/-- The module of a crystal has no homology in a degree if there are only zero maps to it from the
shifted unit. -/
theorem valueVanishes_affineSpaceChart_iff
    (F : (QCoh (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌) (m : ℤ) :
    ValueVanishes _ F (affineSpaceChart k n) m ↔ ∀ g : (stableUnit (polynomialDGAlgebra k n))⟦m⟧ ⟶
      (crystalModule k n).obj (stableObj _ F), g = 0 := by
  obtain ⟨M, hF, hM⟩ := exists_crystalModule_eq F
  rw [hF]
  refine Iff.trans ?_ (forall_stableUnit_shift_eq_zero_iff M m).symm
  unfold ValueVanishes
  rw [tupleOf_sectionValue_eq, hM]
  exact ⟨fun h => h (⟨0, Nat.one_pos⟩ : Fin 1), fun h _ => h⟩

/-- On the line the coconnective crystals are those whose module has no homology in degrees at least
zero. -/
theorem coconnectiveAt_line_iff [IsAlgClosed k]
    (F : (QCoh (affineSpacePrestack k 1).deRham : SSet.{u + 1}) _⦋0⦌) :
    coconnectiveAt (crystalModule k 1) (stableUnit (polynomialDGAlgebra k 1)) (stableObj _ F) ↔
      F ∈ perverseCoconnective (affineSpacePrestack k 1) := by
  rw [mem_perverseCoconnective_line_iff]
  exact forall₂_congr fun m _ => (valueVanishes_affineSpaceChart_iff F m).symm

end LanglandsStatement
