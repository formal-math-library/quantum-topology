/-
Diagonal braidings with values in a field against diagonal braidings with unit values.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Basic
import Canon.LinearAlgebra.RootSystem.GeneralizedCartan
import Canon.Published3.Hopf.DiagonalBraiding
import Canon.Published3.Hopf.WeylReflection

/-!
# Diagonal braidings and their reflections

The proofs on pointed Hopf algebras take the matrix of a diagonal braiding with values in the field.
For a matrix of units their strings, bicharacters and reflections are those of
`Published3.DiagonalBraiding`, and their data are the data of `Published3.DiagonalDatum`.

## Main results

* `Published3.Links.DiagonalBraiding.datumEquiv`: the two kinds of data agree.
* `Published3.Links.DiagonalBraiding.cartanMatrix_eq_neg_stringLength`: the entries of the Cartan
  matrix off the diagonal are the negatives of the lengths of the strings.
* `Published3.Links.DiagonalBraiding.reflect_eq`: the reflected braidings agree.
* `Published3.Links.DiagonalBraiding.isCartanBraiding_iff`: a braiding is of Cartan type exactly if
  the matrix is a generalised Cartan matrix and the Cartan condition holds.
-/

namespace Published3.Links.DiagonalBraiding

open GarsideBaxter.FiniteGeneration Published3.DiagonalBraiding

section Datum

variable {k Γ I : Type*} [Field k] [CommGroup Γ]

/-- **The data of a diagonal braiding** are the same degrees and the same characters. -/
def datumEquiv : Pointed.Datum k Γ I ≃ DiagonalDatum k Γ I where
  toFun D := ⟨D.g, D.χ⟩
  invFun D := ⟨D.g, D.χ⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The braidings of the data** agree. -/
theorem braiding_eq (D : Pointed.Datum k Γ I) (i j : I) :
    D.braiding i j = ((datumEquiv D).braiding i j : k) :=
  rfl

end Datum

variable {I k : Type*} [Field k] (q : I → I → kˣ)

/-- **A braiding of Cartan type** is one that satisfies the Cartan condition for a generalised
Cartan matrix. -/
theorem isCartanBraiding_iff (a : Matrix I I ℤ) :
    Pointed.IsCartanBraiding (fun i j => (q i j : k)) a ↔
      a.IsGeneralizedCartan ∧ CartanCondition q a := by
  have hq : ∀ i j, (q i j * q j i : k) = q i i ^ a i j ↔ q i j * q j i = q i i ^ a i j :=
    fun i j => by rw [← Units.val_inj, Units.val_mul, Units.val_zpow_eq_zpow_val]
  exact ⟨fun h => ⟨⟨h.diag, h.off_diag, fun i j => ⟨h.eq_zero i j, h.eq_zero j i⟩⟩,
      fun i j => (hq i j).1 (h.edge i j)⟩,
    fun h => ⟨h.1.diag, h.1.nonpos, fun i j => (h.1.eq_zero_iff i j).1,
      fun i j => (hq i j).2 (h.2 i j)⟩⟩

variable [DecidableEq I]

/-- **The Cartan matrix** has the negatives of the lengths of the strings off the diagonal. -/
theorem cartanMatrix_eq_neg_stringLength {i j : I} (hij : i ≠ j) :
    cartanMatrix q i j = -(Pointed.stringLength (fun i j => (q i j : k)) i j : ℤ) := by
  have h : ∀ m, (Matrix.of q).IsCartanRoot i j m ↔
      ∑ r ∈ Finset.range (m + 1), (q i i : k) ^ r = 0 ∨
        (q i i : k) ^ m * (q i j * q j i) = 1 := fun m => by
    simp [Matrix.IsCartanRoot, sub_eq_zero, mul_assoc]
  simp [cartanMatrix, Pointed.stringLength, hij, h]

variable [Fintype I]

/-- **The bases of the reflections** agree. -/
theorem reflectBasis_eq (i j : I) :
    Pointed.reflectBasis (fun i j => (q i j : k)) i j = reflection q i (Pi.single j 1) := by
  have h : reflection q i (Pi.single j 1) =
      Pi.single j 1 - cartanMatrix q i j • Pi.single i 1 := by
    simp [reflection, Module.reflection_apply]
  obtain rfl | hij := eq_or_ne j i
  · simp [h, Pointed.reflectBasis, cartanMatrix, two_smul]
  · rw [h, cartanMatrix_eq_neg_stringLength q hij.symm, Pointed.reflectBasis, if_neg hij, neg_smul,
      sub_neg_eq_add]

omit [DecidableEq I] in
/-- **The bicharacters** agree. -/
theorem bichar_eq (v w : I → ℤ) :
    Pointed.bichar (fun i j => (q i j : k)) v w = (bicharacter q v w : k) := by
  simp [Pointed.bichar, bicharacter, Matrix.bicharacter, Units.coe_prod]

/-- **The reflected braidings** agree. -/
theorem reflect_eq (i a b : I) :
    Pointed.reflect (fun i j => (q i j : k)) i a b = (reflect q i a b : k) := by
  rw [Pointed.reflect, reflectBasis_eq, reflectBasis_eq, bichar_eq, reflect]

end Published3.Links.DiagonalBraiding
