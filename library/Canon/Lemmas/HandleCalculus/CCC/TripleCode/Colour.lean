/-
The value of a code of three systems of curves seen from the curves of the first colour.
-/
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Basic
import Canon.Lemmas.HandleCalculus.TripletBracket.Contraction
import Canon.Lemmas.Kuperberg.BasisContraction
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.Multilinear.TensorProduct

/-!
# The first colour against the other two

The value of a code is the contraction of the coordinates on the curves of the first colour
with a multilinear form in the elements there: the value of the curves of the other two colours.

## Main definitions and results

* `HandleCalculus.TripleCode.otherForm`, `HandleCalculus.TripleCode.otherForm_apply`.
* `HandleCalculus.TripleCode.value_eq_sum_otherForm`.
-/

open Coalgebra WithConv Module

noncomputable section

namespace HandleCalculus

namespace TripleCode

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  {gA gB gC : ℕ} {XAB XBC XCA : Type*} [Fintype XAB] [DecidableEq XAB]
  [Fintype XBC] [DecidableEq XBC] [Fintype XCA] [DecidableEq XCA]

open Trisection.Code (signMap)

variable (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)

/-- The curves of the last two colours as a multilinear form in the elements at the crossings
of the first colour. -/
def otherForm (L : TripleCode gA gB gC XAB XBC XCA) (hL : L.IsSimple) (ΛB : B) (ΛC : C) :
    MultilinearMap k (fun _ : XAB ⊕ XCA => A) k :=
  ∑ b : XBC → Fin (finrank k B), (LinearMap.mul' k k).compMultilinearMap
    (MultilinearMap.domCoprod
      (((curvesForm L.rotate.curveA hL.rotate.curveA_once ΛB).currySum
          fun y => (finBasis k B).coord (b y)).compLinearMap
        fun x => P ∘ₗ signMap k (L.signAB x))
      (((curvesForm L.curveC hL.curveC_once ΛC).currySum
          fun y => Q (signMap k (L.signBC y) (finBasis k B (b y)))).compLinearMap
        fun z => (signMap k (L.signCA z)).lcomp k k ∘ₗ R.flip))

omit [FiniteDimensional k A] [FiniteDimensional k C] in
omit [Fintype XAB] [Fintype XCA] in
/-- The value of `otherForm`. -/
theorem otherForm_apply (L : TripleCode gA gB gC XAB XBC XCA) (hL : L.IsSimple) (ΛB : B) (ΛC : C)
    (u : XAB ⊕ XCA → A) :
    otherForm P Q R L hL ΛB ΛC u = ∑ b : XBC → Fin (finrank k B),
      curvesValue L.curveB ΛB (Sum.elim
          (fun x => toConv (P (signMap k (L.signAB x) (u (Sum.inl x)))))
          (fun y => toConv ((finBasis k B).coord (b y)))) *
        curvesValue L.curveC ΛC (Sum.elim
          (fun y => toConv (Q (signMap k (L.signBC y) (finBasis k B (b y)))))
          (fun z => toConv (R.flip (u (Sum.inr z)) ∘ₗ signMap k (L.signCA z)))) := by
  rw [otherForm, sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.domCoprod_apply,
    LinearMap.mul'_apply, MultilinearMap.compLinearMap_apply, MultilinearMap.currySum_apply',
    curvesForm_apply, curvesValue]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
    (Finset.prod_congr rfl fun i _ => ?_)
  · simp only [rotate, List.map_map]
    refine congrArg (fun l : List (WithConv (B →ₗ[k] k)) => l.prod.ofConv ΛB)
      (List.map_congr_left fun x _ => ?_)
    cases x <;> rfl
  · refine congrArg (fun l : List (WithConv (C →ₗ[k] k)) => l.prod.ofConv ΛC)
      (List.map_congr_left fun x _ => ?_)
    cases x <;> rfl

/-- The value as a contraction of the curves of the first colour with `otherForm`. -/
theorem value_eq_sum_otherForm (L : TripleCode gA gB gC XAB XBC XCA) (hL : L.IsSimple) (ΛA : A)
    (ΛB : B) (ΛC : C) :
    L.value P Q R ΛA ΛB ΛC = ∑ a : XAB ⊕ XCA → Fin (finrank k A),
      curvesValue L.curveA ΛA (fun x => toConv ((finBasis k A).coord (a x))) *
        otherForm P Q R L hL ΛB ΛC fun x => finBasis k A (a x) := by
  classical
  rw [← (Equiv.sumArrowEquivProdArrow XAB XCA (Fin (finrank k A))).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [otherForm_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  let FA := (curvesForm L.curveA hL.curveA_once ΛA).currySum
    fun x => (finBasis k A).coord (a x)
  let FC := (curvesForm L.curveC hL.curveC_once ΛC).currySum
    fun y => Q (signMap k (L.signBC y) (finBasis k B (b y)))
  have hA : ∀ v : XCA → Dual k A, FA v = curvesValue L.curveA ΛA (Sum.elim
      (fun x => toConv ((finBasis k A).coord (a x))) (fun z => toConv (v z))) := fun v => by
    rw [MultilinearMap.currySum_apply', curvesForm_apply]
    refine Finset.prod_congr rfl fun i _ => congrArg
      (fun l : List (WithConv (A →ₗ[k] k)) => l.prod.ofConv ΛA)
      (List.map_congr_left fun x _ => ?_)
    cases x <;> rfl
  have hC : ∀ v : XCA → Dual k C, FC v = curvesValue L.curveC ΛC (Sum.elim
      (fun y => toConv (Q (signMap k (L.signBC y) (finBasis k B (b y)))))
      (fun z => toConv (v z))) := fun v => by
    rw [MultilinearMap.currySum_apply', curvesForm_apply]
    refine Finset.prod_congr rfl fun i _ => congrArg
      (fun l : List (WithConv (C →ₗ[k] k)) => l.prod.ofConv ΛC)
      (List.map_congr_left fun x _ => ?_)
    cases x <;> rfl
  have key : ∑ c : XCA → Fin (finrank k C),
      FA (fun z => R (signMap k (L.signCA z) (finBasis k C (c z)))) *
        FC (fun z => (finBasis k C).coord (c z)) =
      ∑ a' : XCA → Fin (finrank k A), FA (fun z => (finBasis k A).coord (a' z)) *
        FC (fun z => R.flip (finBasis k A (a' z)) ∘ₗ signMap k (L.signCA z)) := by
    simp only [Kuperberg.multilinear_dual_eq_sum_apply (finBasis k A) FA
      (fun z => R (signMap k (L.signCA z) _)), Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Kuperberg.multilinear_dual_eq_sum_apply (finBasis k C) FC
      (fun z => R.flip (finBasis k A (a' z)) ∘ₗ signMap k (L.signCA z)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [LinearMap.comp_apply, LinearMap.flip_apply]
    ring
  simp only [hA, hC] at key
  refine Eq.trans ?_ ((congrArg (fun t : k => curvesValue L.curveB ΛB (Sum.elim
      (fun x => toConv (P (signMap k (L.signAB x) (finBasis k A (a x)))))
      (fun y => toConv ((finBasis k B).coord (b y)))) * t) key).trans ?_)
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [show (fun x => toConv ((finBasis k A).coord
        ((Equiv.sumArrowEquivProdArrow XAB XCA _).symm (a, a') x))) =
      Sum.elim (fun x => toConv ((finBasis k A).coord (a x)))
        (fun z => toConv ((finBasis k A).coord (a' z))) from
      funext fun x => by cases x <;> rfl]
    simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl,
      Equiv.sumArrowEquivProdArrow_symm_apply_inr]
    ring

end TripleCode

end HandleCalculus

end
