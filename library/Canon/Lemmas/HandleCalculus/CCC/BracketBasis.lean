/-
The contraction of trisection data does not depend on the bases.
-/
import Canon.Lemmas.HandleCalculus.TripletBracket.Contraction
import Canon.Lemmas.Kuperberg.BasisContraction
import Canon.Lemmas.Trisection.StateSum
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# The contraction in any three bases

`Trisection.Code.stateSum` is written with `Module.finBasis`.  The same sum for any three
finite bases has the same value: in each of the three groups of indices it is the contraction of
a multilinear form on the dual with a multilinear form, which does not see the basis.

## Main results

* `HandleCalculus.contraction_eq_sum_basis`.
* `HandleCalculus.bracket_eq_sum_basis`: the same for the trisection bracket.
-/

open Coalgebra WithConv Trisection Module

noncomputable section

namespace HandleCalculus

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
  (ΛA : A) (ΛB : B) (ΛC : C)

open Trisection.Code (signMap)

/-- Two sums that are equal stay equal when both are multiplied by `t` term by term. -/
private theorem sum_eq_sum_of_mul {α β : Type*} [Fintype α] [Fintype β] {f : α → k}
    {f' : β → k} (t : k) (h : ∑ x, f x = ∑ y, f' y) {G : α → k} {G' : β → k}
    (hG : ∀ x, G x = t * f x) (hG' : ∀ y, G' y = t * f' y) : ∑ x, G x = ∑ y, G' y := by
  rw [Fintype.sum_congr _ _ hG, Fintype.sum_congr _ _ hG', ← Finset.mul_sum, h, Finset.mul_sum]

/-- The contraction is the same sum in any bases of the three algebras. -/
theorem contraction_eq_sum_basis {g : ℕ} (D : Code g) {ιA ιB ιC : Type*} [Fintype ιA]
    [Fintype ιB] [Fintype ιC] (bA : Basis ιA k A) (bB : Basis ιB k B) (bC : Basis ιC k C) :
    D.stateSum P Q R ΛA ΛB ΛC =
      ∑ a : Fin D.numAB → ιA, ∑ b : Fin D.numBC → ιB, ∑ c : Fin D.numCA → ιC,
        (∏ i, ((D.curveA i).map (Sum.elim (fun x => toConv (bA.coord (a x)))
            (fun z => toConv (R (signMap k (D.signCA z) (bC (c z))))))).prod ΛA) *
        (∏ i, ((D.curveB i).map (Sum.elim
            (fun x => toConv (P (signMap k (D.signAB x) (bA (a x)))))
            (fun y => toConv (bB.coord (b y))))).prod ΛB) *
        ∏ i, ((D.curveC i).map (Sum.elim
            (fun y => toConv (Q (signMap k (D.signBC y) (bB (b y)))))
            (fun z => toConv (bC.coord (c z))))).prod ΛC := by
  classical
  let FA := curvesForm (k := k) D.curveA D.curveA_once ΛA
  let FB := curvesForm (k := k) D.curveB D.curveB_once ΛB
  let FC := curvesForm (k := k) D.curveC D.curveC_once ΛC
  have hA : ∀ u v, FA (Sum.elim u v) = ∏ i, ((D.curveA i).map (Sum.elim
      (fun x => toConv (u x)) (fun z => toConv (v z)))).prod ΛA := fun u v => by
    rw [curvesForm_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [List.map_congr_left (f := fun x => toConv (Sum.elim u v x))]
    rintro (x | x) _ <;> rfl
  have hB : ∀ u v, FB (Sum.elim u v) = ∏ i, ((D.curveB i).map (Sum.elim
      (fun x => toConv (u x)) (fun y => toConv (v y)))).prod ΛB := fun u v => by
    rw [curvesForm_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [List.map_congr_left (f := fun x => toConv (Sum.elim u v x))]
    rintro (x | x) _ <;> rfl
  have hC : ∀ u v, FC (Sum.elim u v) = ∏ i, ((D.curveC i).map (Sum.elim
      (fun y => toConv (u y)) (fun z => toConv (v z)))).prod ΛC := fun u v => by
    rw [curvesForm_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [List.map_congr_left (f := fun x => toConv (Sum.elim u v x))]
    rintro (x | x) _ <;> rfl
  simp only [Code.stateSum, ← hA, ← hB, ← hC]
  let eA := finBasis k A
  let eB := finBasis k B
  let eC := finBasis k C
  -- the first group of indices
  have stepA : ∀ (v : Fin D.numBC → Dual k B) (w : Fin D.numCA → Dual k A),
      ∑ a : Fin D.numAB → Fin (finrank k A), FA (Sum.elim (fun x => eA.coord (a x)) w) *
          FB (Sum.elim (fun x => P (signMap k (D.signAB x) (eA (a x)))) v) =
        ∑ a : Fin D.numAB → ιA, FA (Sum.elim (fun x => bA.coord (a x)) w) *
          FB (Sum.elim (fun x => P (signMap k (D.signAB x) (bA (a x)))) v) := fun v w => by
    have h := Kuperberg.basisContraction_eq_of_basis eA bA
      ((FA.domDomCongr (Equiv.sumComm _ _)).currySum w)
      (((FB.domDomCongr (Equiv.sumComm _ _)).currySum v).compLinearMap
        fun x => P ∘ₗ signMap k (D.signAB x))
    simp only [Kuperberg.basisContraction, MultilinearMap.compLinearMap_apply,
      MultilinearMap.currySum_apply', MultilinearMap.domDomCongr_apply, Equiv.sumComm_apply,
      LinearMap.comp_apply] at h
    convert h using 4 <;> (funext x; cases x <;> rfl)
  -- the second group
  have stepB : ∀ (u : Fin D.numAB → Dual k B) (w : Fin D.numCA → Dual k C),
      ∑ b : Fin D.numBC → Fin (finrank k B), FB (Sum.elim u fun y => eB.coord (b y)) *
          FC (Sum.elim (fun y => Q (signMap k (D.signBC y) (eB (b y)))) w) =
        ∑ b : Fin D.numBC → ιB, FB (Sum.elim u fun y => bB.coord (b y)) *
          FC (Sum.elim (fun y => Q (signMap k (D.signBC y) (bB (b y)))) w) := fun u w => by
    have h := Kuperberg.basisContraction_eq_of_basis eB bB (FB.currySum u)
      (((FC.domDomCongr (Equiv.sumComm _ _)).currySum w).compLinearMap
        fun y => Q ∘ₗ signMap k (D.signBC y))
    simp only [Kuperberg.basisContraction, MultilinearMap.compLinearMap_apply,
      MultilinearMap.currySum_apply', MultilinearMap.domDomCongr_apply, Equiv.sumComm_apply,
      LinearMap.comp_apply] at h
    convert h using 4 <;> (funext x; cases x <;> rfl)
  -- the third group
  have stepC : ∀ (v : Fin D.numBC → Dual k C) (u : Fin D.numAB → Dual k A),
      ∑ c : Fin D.numCA → Fin (finrank k C),
          FC (Sum.elim v fun z => eC.coord (c z)) *
          FA (Sum.elim u fun z => R (signMap k (D.signCA z) (eC (c z)))) =
        ∑ c : Fin D.numCA → ιC, FC (Sum.elim v fun z => bC.coord (c z)) *
          FA (Sum.elim u fun z => R (signMap k (D.signCA z) (bC (c z)))) := fun v u => by
    have h := Kuperberg.basisContraction_eq_of_basis eC bC (FC.currySum v)
      ((FA.currySum u).compLinearMap fun z => R ∘ₗ signMap k (D.signCA z))
    simpa only [Kuperberg.basisContraction, MultilinearMap.compLinearMap_apply,
      MultilinearMap.currySum_apply', LinearMap.comp_apply] using h
  -- one group after another, the other two fixed
  calc _ = ∑ a : Fin D.numAB → Fin (finrank k A), ∑ b : Fin D.numBC → Fin (finrank k B),
        ∑ c : Fin D.numCA → ιC, FA (Sum.elim (fun x => eA.coord (a x))
            fun z => R (signMap k (D.signCA z) (bC (c z)))) *
          FB (Sum.elim (fun x => P (signMap k (D.signAB x) (eA (a x))))
            fun y => eB.coord (b y)) *
          FC (Sum.elim (fun y => Q (signMap k (D.signBC y) (eB (b y))))
            fun z => bC.coord (c z)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          sum_eq_sum_of_mul (FB (Sum.elim (fun x => P (signMap k (D.signAB x) (eA (a x))))
              fun y => eB.coord (b y)))
            (stepC (fun y => Q (signMap k (D.signBC y) (eB (b y)))) fun x => eA.coord (a x))
            (fun c => by ring) (fun c => by ring)
    _ = ∑ a : Fin D.numAB → Fin (finrank k A), ∑ c : Fin D.numCA → ιC,
        ∑ b : Fin D.numBC → ιB, FA (Sum.elim (fun x => eA.coord (a x))
            fun z => R (signMap k (D.signCA z) (bC (c z)))) *
          FB (Sum.elim (fun x => P (signMap k (D.signAB x) (eA (a x))))
            fun y => bB.coord (b y)) *
          FC (Sum.elim (fun y => Q (signMap k (D.signBC y) (bB (b y))))
            fun z => bC.coord (c z)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ =>
          sum_eq_sum_of_mul (FA (Sum.elim (fun x => eA.coord (a x))
              fun z => R (signMap k (D.signCA z) (bC (c z)))))
            (stepB (fun x => P (signMap k (D.signAB x) (eA (a x)))) fun z => bC.coord (c z))
            (fun b => by ring) (fun b => by ring)
    _ = _ := by
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm_cycle]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ =>
          sum_eq_sum_of_mul (FC (Sum.elim (fun y => Q (signMap k (D.signBC y) (bB (b y))))
              fun z => bC.coord (c z)))
            (stepA (fun y => bB.coord (b y)) fun z => R (signMap k (D.signCA z) (bC (c z))))
            (fun a => by ring) (fun a => by ring)

/-- **The trisection bracket does not depend on the bases**: it is the same sum in any bases of the
three algebras. -/
theorem bracket_eq_sum_basis {g : ℕ} (D : Code g) {ιA ιB ιC : Type*} [Fintype ιA] [Fintype ιB]
    [Fintype ιC] (bA : Basis ιA k A) (bB : Basis ιB k B) (bC : Basis ιC k C) :
    D.bracket P Q R =
      ∑ a : Fin D.numAB → ιA, ∑ b : Fin D.numBC → ιB, ∑ c : Fin D.numCA → ιC,
        (∏ i, ((D.curveA i).map (Sum.elim (fun x => toConv (bA.coord (a x)))
            (fun z => toConv (R (signMap k (D.signCA z) (bC (c z))))))).prod
          (Hopf.regularElement k A)) *
        (∏ i, ((D.curveB i).map (Sum.elim
            (fun x => toConv (P (signMap k (D.signAB x) (bA (a x)))))
            (fun y => toConv (bB.coord (b y))))).prod (Hopf.regularElement k B)) *
        ∏ i, ((D.curveC i).map (Sum.elim
            (fun y => toConv (Q (signMap k (D.signBC y) (bB (b y)))))
            (fun z => toConv (bC.coord (c z))))).prod (Hopf.regularElement k C) := by
  rw [D.bracket_eq_stateSum, contraction_eq_sum_basis P Q R _ _ _ D bA bB bC]

end HandleCalculus

end
