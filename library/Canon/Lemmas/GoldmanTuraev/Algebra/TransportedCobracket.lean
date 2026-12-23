/-
The cobracket of gap formulas under a transported exponential expansion.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.CentralPairs
import Canon.Lemmas.GoldmanTuraev.Algebra.Density
import Canon.Lemmas.GoldmanTuraev.Algebra.DivergenceTransform
import Canon.Lemmas.GoldmanTuraev.Bridge.Cobracket
import Canon.Lemmas.GoldmanTuraev.Centre.GradientDivergence
import Canon.Lemmas.GoldmanTuraev.Gap.CobracketFormula

/-!
# The cobracket under a transported exponential expansion

For a tuple `u` of Lie series whose automorphism `F` sends the sum of the letters to the logarithm
of the product, `F⁻¹` carries the framed cobracket to the divergence cobracket plus the value of
the cyclic gradient on the action of the transported Jacobian.  So the cobracket goes to the
divergence cobracket exactly when the transported Jacobian is central.

## Main results

* `GoldmanTuraev.linearCombination_classCobracket`: the transported cobracket.
* `GoldmanTuraev.forall_linearCombination_classCobracket_iff`: the criterion.
-/

noncomputable section

namespace GoldmanTuraev

open KV

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {u : Fin n → Ass K (Fin n)}

/-- The pair of transported classes of a pair of classes. -/
abbrev transPair (u : Fin n → Ass K (Fin n))
    (z : ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n))) :
    Cycle (Fin n) × Cycle (Fin n) → K :=
  fun cd => transClass u z.1 cd.1 * transClass u z.2 cd.2

/-- The leftJacobian is the class of its series. -/
theorem leftJacobian_eq_cyclicClass_jacobianSeries (u : Fin n → Ass K (Fin n)) :
    leftJacobian u = Ass.cyclicClass (jacobianSeries u) :=
  rfl

/-- **The transported cobracket.** -/
theorem linearCombination_classCobracket (hu : ∀ k, u k ∈ lie K (Fin n))
    (hX : tanExp u (∑ i, Ass.gen i) = bchList n) (x : ConjClasses (FreeGroup (Fin n))) :
    Finsupp.linearCombination K (transPair u) (Gap.classCobracket K x) =
      divCobracket (transClass u x) + pairClass (tupleDer
        (extendTuple (cyclicGradient (transClass u x)))
        (adjointExtra (tanExp (-u) (jacobianSeries u)))) := by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep x
  obtain ⟨w, rfl⟩ := Quot.exists_rep g
  change Finsupp.linearCombination K (transPair u) (Gap.classCobracket K (Gap.wordClass w)) =
    divCobracket (transClass u (Gap.wordClass w)) + pairClass (tupleDer
      (extendTuple (cyclicGradient (transClass u (Gap.wordClass w))))
      (adjointExtra (tanExp (-u) (jacobianSeries u))))
  rw [Gap.classCobracket_wordClass]
  set G := Gap.cobracket K w
  have hu0 : ∀ k, Ass.coeff [] (u k) = 0 := fun k => coeff_nil_of_mem_lie (hu k)
  let lift : ConjClasses (FreeGroup (Fin n)) → Ass K (Fin n) := fun c => thetaExp (Quotient.out c)
  let L : ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) →
      Ass K (Fin (n + 1)) := fun z => extend (lift z.1) * extra * extend (lift z.2)
  set S := Finsupp.linearCombination K L G with hS
  have hc : ∀ c, expClass (K := K) c = Ass.cyclicClass (lift c) := fun c => by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  have ht : ∀ c, transClass u c = Ass.cyclicClass (tanExp (-u) (lift c)) := fun c => by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  have hSlin : IsLinearExtra S := by
    rw [hS, Finsupp.linearCombination_apply]
    exact isLinearExtra_sum _ fun z _ => (isLinearExtra_extend_extra_extend _ _).smul _
  have e1 : Finsupp.linearCombination K (pairExp (K := K)) G = pairClass S := by
    simp only [hS, Finsupp.linearCombination_apply, map_finsuppSum, map_smul]
    refine Finsupp.sum_congr fun z _ => congrArg _ (funext fun cd => ?_)
    simp only [pairExp, hc, L, pairClass_split]
  have e2 : Finsupp.linearCombination K (transPair u) G =
      pairClass (tanExp (extendTuple (-u)) S) := by
    simp only [hS, Finsupp.linearCombination_apply, map_finsuppSum, map_smul]
    refine Finsupp.sum_congr fun z _ => congrArg _ (funext fun cd => ?_)
    simp only [transPair, L, tanExp_mul, tanExp_extendTuple_extend, tanExp_extendTuple_extra,
      pairClass_split, ht]
  set b := tanExp (-u) (thetaExp (K := K) (FreeGroup.mk w))
  have hb : tanExp u b = thetaExp (FreeGroup.mk w) := by
    rw [← Module.End.mul_apply, tanExp_mul_tanExp_neg]
    rfl
  have hv : pairClass S = pairClass (-tdivLift (fieldTuple (thetaExp (FreeGroup.mk w)))) := by
    rw [← e1, linearCombination_cobracket, map_neg]
    rfl
  have hneg : IsLinearExtra (-tdivLift (fieldTuple (thetaExp (K := K) (FreeGroup.mk w)))) :=
    (isLinearExtra_tdivLift _).hasExtraDegree.neg.isLinearExtra
  rw [e2, pairClass_tanExp_congr (-u) hSlin hneg hv, map_neg, map_neg,
    pairClass_tanExp_tdivLift_of_mem_lie hu, ← hb, adTuple_fieldTuple hu0 hX,
    show Ass.cyclicClass b = transClass u (Gap.wordClass w) from rfl, map_neg,
    extendTuple_neg, tupleDer_neg, LinearMap.neg_apply, map_add, map_neg, map_neg,
    pairClass_tdivLift_cyclicGradient]
  abel

/-- **The criterion**: the cobracket goes to the divergence cobracket exactly when the transported
Jacobian is central. -/
theorem forall_linearCombination_classCobracket_iff (hu : ∀ k, u k ∈ lie K (Fin n))
    (hX : tanExp u (∑ i, Ass.gen i) = bchList n) {r : Ass K (Fin n)}
    (hr : leftJacobian u = Ass.cyclicClass r) :
    (∀ x, Finsupp.linearCombination K (transPair u) (Gap.classCobracket K x) =
        divCobracket (transClass u x)) ↔
      ∀ a, necklaceBracket a (Ass.cyclicClass (tanExp (-u) r)) = 0 := by
  have hc : Ass.cyclicClass (tanExp (-u) r) =
      Ass.cyclicClass (tanExp (-u) (jacobianSeries u)) :=
    cyclicClass_tanExp_congr _ (hr.symm.trans (leftJacobian_eq_cyclicClass_jacobianSeries u))
  rw [hc]
  constructor
  · intro h
    refine necklaceBracket_eq_zero_of_forall_transClass (u := u) fun x => ?_
    have e := h x
    rw [linearCombination_classCobracket hu hX x, add_eq_left] at e
    obtain ⟨g, rfl⟩ := Quotient.exists_rep x
    funext d
    have ed := congrFun e ((↑([] : List (Fin n)) : Cycle (Fin n)), d)
    rw [pairClass_tupleDer_adjointExtra_nil] at ed
    change necklaceBracket (Ass.cyclicClass (tanExp (-u) (thetaExp g))) _ d = 0
    rw [necklaceBracket_cyclicClass]
    exact (congrArg Neg.neg ed).trans neg_zero
  · intro h x
    rw [linearCombination_classCobracket hu hX x, pairClass_tupleDer_adjointExtra_eq_zero h,
      add_zero]

end GoldmanTuraev

end
