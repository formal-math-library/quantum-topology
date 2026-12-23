import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ShiftedUnits
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ExternalProducts

/-!
# Tensor products of constant sheaves

Tensor products of sheaves distribute over finite direct sums, and the product of two shifts of the
structure sheaf is the shift by the sum of the degrees.  So the tensor product of two constant
sheaves is constant, and its rank is the product of the ranks.

## Main results

* `SatakeTheory.nonempty_iso_biproduct_of_isTensorOf`: tensor products of finite direct sums.
* `SatakeTheory.nonempty_iso_of_isTensorOf_shifts`: tensor products of constant sheaves.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
open SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- The class of a tensor product of two sheaves is the product of their classes. -/
theorem isTensorOf_pair_iff_sheafClass {F G T : (QCoh Y : SSet.{u + 1}) _⦋0⦌} :
    IsTensorOf (qcohProj Y) ![F.1, G.1] T.1 ↔ sheafClass T = sheafClass F * sheafClass G := by
  have h := isTensorOf_iff_sheafClass (x := ![F, G]) (t := T)
  have e : (fun i => (![F, G] i).1) = ![F.1, G.1] := by
    funext i
    fin_cases i <;> rfl
  rw [e, Fin.prod_univ_two] at h
  exact h

variable {M N R : StableHomotopy (isStableCategory_qcoh Y)}

/-- **Tensor products of finite direct sums** are direct sums of tensor products. -/
theorem nonempty_iso_biproduct_of_isTensorOf {ι κ : Type} [Finite ι] [Finite κ]
    {A : ι → StableHomotopy (isStableCategory_qcoh Y)}
    {B : κ → StableHomotopy (isStableCategory_qcoh Y)}
    {P : ι × κ → StableHomotopy (isStableCategory_qcoh Y)} (hM : Nonempty (M ≅ ⨁ A))
    (hN : Nonempty (N ≅ ⨁ B))
    (hP : ∀ i j, IsTensorOf (qcohProj Y) ![(A i).as.as.1, (B j).as.as.1] (P (i, j)).as.as.1)
    (hR : IsTensorOf (qcohProj Y) ![M.as.as.1, N.as.as.1] R.as.as.1) : Nonempty (R ≅ ⨁ P) := by
  have key {S T : StableHomotopy (isStableCategory_qcoh Y)}
      (h : sheafClass S.as.as = sheafClass T.as.as) : Nonempty (S ≅ T) := sheafClass_eq_iff.1 h
  obtain ⟨a⟩ := hM
  obtain ⟨b⟩ := hN
  have e (i : ι) : (hoTensor (sheafClass N.as.as)).obj (A i) ≅ ⨁ fun j => P (i, j) :=
    (key (by rw [sheafClass_hoTensor, sheafClass_hoTensor, mul_comm])).some ≪≫
      (hoTensor (sheafClass (A i).as.as)).mapIso b ≪≫ Functor.mapBiproduct _ _ ≪≫
        biproduct.mapIso fun j => (key ((sheafClass_hoTensor _ (B j)).trans
          ((mul_comm _ _).trans (isTensorOf_pair_iff_sheafClass.1 (hP i j)).symm))).some
  obtain ⟨r⟩ := key (S := R) (T := (hoTensor (sheafClass N.as.as)).obj M) (by
    rw [sheafClass_hoTensor, isTensorOf_pair_iff_sheafClass.1 hR])
  exact ⟨r ≪≫ (hoTensor (sheafClass N.as.as)).mapIso a ≪≫ Functor.mapBiproduct _ _ ≪≫
    biproduct.mapIso e ≪≫ biproductBiproductIso (fun _ : ι => κ) (fun i j => P (i, j)) ≪≫
    biproduct.reindex (Equiv.sigmaEquivProd ι κ) P⟩

/-- The tensor product of two shifts of the structure sheaf. -/
theorem isTensorOf_shifts (m n : ℤ) : IsTensorOf (qcohProj Y) ![((unitObject Y)⟦m⟧).as.as.1,
    ((unitObject Y)⟦n⟧).as.as.1] ((unitObject Y)⟦m + n⟧).as.as.1 := by
  refine isTensorOf_pair_iff_sheafClass.2 ?_
  rw [sheafClass_shift, sheafClass_shift, sheafClass_shift, shiftClass_add, map_mul,
    sheafClass_unitObject, one_mul, one_mul, one_mul]

/-- **Tensor products of constant sheaves** are constant: the product of finite direct sums of
copies of the shifts of the structure sheaf by `m` and by `n` is a direct sum of copies of the shift
by `m + n`, one for each pair of copies. -/
theorem nonempty_iso_of_isTensorOf_shifts {ι κ : Type} [Finite ι] [Finite κ] {m n : ℤ}
    (hM : Nonempty (M ≅ ⨁ fun _ : ι => (unitObject Y)⟦m⟧))
    (hN : Nonempty (N ≅ ⨁ fun _ : κ => (unitObject Y)⟦n⟧))
    (hR : IsTensorOf (qcohProj Y) ![M.as.as.1, N.as.as.1] R.as.as.1) :
    Nonempty (R ≅ ⨁ fun _ : ι × κ => (unitObject Y)⟦m + n⟧) :=
  nonempty_iso_biproduct_of_isTensorOf hM hN (fun _ _ => isTensorOf_shifts m n) hR

end SatakeTheory

end
