import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Structure.Components
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# A finite extension splitting the dual algebra

For a finite-dimensional cocommutative Hopf algebra `H` over `k` there is a finite extension
`L/k` such that all residue fields of the dual algebra of `L ⊗[k] H` are `L`.
-/

noncomputable section

universe u

open Coalgebra TensorProduct Polynomial

namespace GarsideBaxter.FiniteGeneration

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] (L : Type u) [Field L] [Algebra k L]

/-- The base change of a linear form, as an element of the dual of the base change. -/
def dualBaseChange (f : Hopf.Dual k H) : Hopf.Dual L (L ⊗[k] H) :=
  (Hopf.Dual.linearEquiv L _).symm
    ((AlgebraTensorModule.rid k L L).toLinearMap ∘ₗ (Hopf.Dual.linearEquiv k H f).baseChange L)

/-- The values of the base change of a form on pure tensors. -/
theorem dualBaseChange_tmul (f : Hopf.Dual k H) (c : L) (x : H) :
    dualBaseChange L f (c ⊗ₜ[k] x) = f x • c := rfl

/-- Base change of forms is a ring homomorphism. -/
def dualBaseChangeHom : Hopf.Dual k H →+* Hopf.Dual L (L ⊗[k] H) :=
  RingHom.mk'
    { toFun := fun f => dualBaseChange L f
      map_one' := Hopf.Dual.ext fun t => by
        induction t using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero]
        | add s t hs ht => rw [map_add, map_add, hs, ht]
        | tmul c x =>
          rw [dualBaseChange_tmul, Hopf.Dual.one_apply, Hopf.Dual.one_apply,
            TensorProduct.counit_tmul]
          simp
      map_mul' := fun f g => Hopf.Dual.ext fun t => by
        induction t using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero]
        | add s t hs ht => rw [map_add, map_add, hs, ht]
        | tmul c x =>
          have hcx : comul (R := L) (c ⊗ₜ[k] x) = ∑ i ∈ (ℛ k x).index,
              ((1 : L) ⊗ₜ[k] (ℛ k x).left i) ⊗ₜ[L] (c ⊗ₜ[k] (ℛ k x).right i) := by
            rw [TensorProduct.comul_tmul, CommSemiring.comul_apply, ← (ℛ k x).eq, tmul_sum,
              map_sum]
            exact Finset.sum_congr rfl fun i _ => rfl
          rw [dualBaseChange_tmul, Hopf.Dual.mul_apply f g _ _ _ (ℛ k x).eq.symm,
            Hopf.Dual.mul_apply _ _ _ _ _ hcx, Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dualBaseChange_tmul, dualBaseChange_tmul]
          simp [Algebra.smul_def]
          ring }
    fun f g => Hopf.Dual.ext fun t => by
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | add s t hs ht =>
        simp only [MonoidHom.coe_mk, OneHom.coe_mk] at hs ht ⊢
        rw [map_add, map_add, hs, ht]
      | tmul c x =>
        rw [MonoidHom.coe_mk, OneHom.coe_mk, dualBaseChange_tmul]
        exact add_smul (f x) (g x) c

variable [FiniteDimensional k H] [Coalgebra.IsCocomm k H]

omit [FiniteDimensional k H] [Coalgebra.IsCocomm k H] in
/-- The forms of a basis: their base changes span the dual of the base change. -/
theorem eq_sum_dualBaseChange {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)
    (F : Hopf.Dual L (L ⊗[k] H)) :
    F = ∑ i, F (1 ⊗ₜ[k] b i) •
      dualBaseChange L ((Hopf.Dual.linearEquiv k H).symm (b.coord i)) := by
  classical
  refine Hopf.Dual.ext fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add s t hs ht => rw [map_add, map_add, hs, ht]
  | tmul a x =>
    have hsum : ∀ (G : ι → Hopf.Dual L (L ⊗[k] H)) (s : Finset ι) (v : L ⊗[k] H),
        (∑ i ∈ s, F (1 ⊗ₜ[k] b i) • G i) v = ∑ i ∈ s, F (1 ⊗ₜ[k] b i) * G i v :=
        fun G s v => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert j s hj ih => simp [Finset.sum_insert hj, ih]
    rw [hsum]
    conv_lhs => rw [← b.sum_repr x, tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dualBaseChange_tmul, tmul_smul, smul_tmul',
      show (b.repr x i • a) ⊗ₜ[k] b i = (b.repr x i • a) • ((1 : L) ⊗ₜ[k] b i) by
        rw [smul_tmul', smul_eq_mul, mul_one],
      map_smul, smul_eq_mul, mul_comm]
    rfl

/-- Over an extension in which the minimal polynomials of the forms of a basis split, all residue
fields of the dual algebra of the base change are the extension. -/
theorem surjective_algebraMap_of_splits {n : ℕ} (b : Module.Basis (Fin n) k H)
    (hL : ∀ i, ((minpoly k ((Hopf.Dual.linearEquiv k H).symm (b.coord i))).map
      (algebraMap k L)).Splits)
    (m : Ideal (Hopf.Dual L (L ⊗[k] H))) (hm : m.IsMaximal) :
    Function.Surjective (algebraMap L (Hopf.Dual L (L ⊗[k] H) ⧸ m) : L →+* _) := by
  classical
  let f : Fin n → Hopf.Dual k H := fun i => (Hopf.Dual.linearEquiv k H).symm (b.coord i)
  have : m.IsPrime := hm.isPrime
  let π : Hopf.Dual L (L ⊗[k] H) →+* (Hopf.Dual L (L ⊗[k] H) ⧸ m) := Ideal.Quotient.mk m
  let ι : L →+* (Hopf.Dual L (L ⊗[k] H) ⧸ m) :=
    π.comp (algebraMap L (Hopf.Dual L (L ⊗[k] H)))
  have hroot : ∀ i, π (dualBaseChangeHom L (f i)) ∈ ι.range := by
    intro i
    let g := π.comp (dualBaseChangeHom L)
    have hg : g.comp (algebraMap k (Hopf.Dual k H)) = ι.comp (algebraMap k L) := by
      refine RingHom.ext fun c => ?_
      change π (dualBaseChange L (algebraMap k _ c)) = π (algebraMap L _ (algebraMap k L c))
      congr 1
      refine Hopf.Dual.ext fun t => ?_
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | add s t hs ht => rw [map_add, map_add, hs, ht]
      | tmul a x =>
        rw [dualBaseChange_tmul, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one (R := L) (A := Hopf.Dual L (L ⊗[k] H)),
          Hopf.Dual.smul_apply, Hopf.Dual.smul_apply, Hopf.Dual.one_apply, Hopf.Dual.one_apply,
          TensorProduct.counit_tmul]
        simp [Algebra.smul_def]
        ring
    refine (hL i).mem_range_of_isRoot (S := Hopf.Dual L (L ⊗[k] H) ⧸ m) (i := ι)
      (Polynomial.map_ne_zero (minpoly.ne_zero (IsIntegral.of_finite k (f i)))) ?_
    rw [IsRoot.def, eval_map, eval₂_map, ← hg]
    exact ((hom_eval₂ _ _ g (f i)).symm.trans (congrArg g (minpoly.aeval k (f i)))).trans
      (map_zero g)
  intro y
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective y
  choose c hc using hroot
  refine ⟨∑ i, F (1 ⊗ₜ[k] b i) * c i, ?_⟩
  conv_rhs => rw [eq_sum_dualBaseChange L b F, map_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, show algebraMap L (Hopf.Dual L (L ⊗[k] H) ⧸ m) (c i) = ι (c i) from rfl, hc,
    Algebra.smul_def, map_mul]
  rfl

omit [Coalgebra.IsCocomm k H] in
/-- **A finite extension splits the dual algebra**: over it all residue fields are the field. -/
theorem exists_finiteDimensional_split :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L), FiniteDimensional k L ∧
      ∃ b : Module.Basis (Fin (Module.finrank k H)) k H, ∀ i,
        ((minpoly k ((Hopf.Dual.linearEquiv k H).symm (b.coord i))).map
          (algebraMap k L)).Splits := by
  classical
  let b := Module.finBasis k H
  let q : k[X] := ∏ i, minpoly k ((Hopf.Dual.linearEquiv k H).symm (b.coord i))
  have hdvd : ∀ i, minpoly k ((Hopf.Dual.linearEquiv k H).symm (b.coord i)) ∣ q := fun i =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ =>
    minpoly.ne_zero (IsIntegral.of_finite k _)
  exact ⟨q.SplittingField, inferInstance, inferInstance, inferInstance, b, fun i =>
    (IsSplittingField.splits q.SplittingField q).of_dvd (Polynomial.map_ne_zero hq)
      (Polynomial.map_dvd _ (hdvd i))⟩

end GarsideBaxter.FiniteGeneration

end
