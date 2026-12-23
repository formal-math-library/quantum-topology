/-
The change of the component of degree `|J|` under the twist.
-/
import Canon.Lemmas.Lescop.Components

/-!
# The twist on the component of degree `|J|`

Surgery on the unknot `U` of framing `ε` changes the component `Q_J` of degree `|J|` of the
potential function by the positive powers of the variable of `U` in `Q` of `J ∪ U`, evaluated at
`-ε s`, less `s / 24` times the change of `s P_J`.  Where the linking form `s` of `U` with `J` is
zero this is read off from `J` with an auxiliary knot added that links `U` and `J` once.

## Main results

* `Lescop.TwistData.qPoly_sub_qPoly`
-/

noncomputable section

namespace Lescop

open MvPolynomial

variable {κ : Type*} [Fintype κ]

theorem optionEquivLeft_linForm (v : Option κ → ℚ) :
    optionEquivLeft ℚ κ (linForm v) =
      Polynomial.C (linForm (v ∘ some)) + Polynomial.C (C (v none)) * Polynomial.X := by
  simp [linForm, Fintype.sum_option, optionEquivLeft_X_none, optionEquivLeft_X_some,
    optionEquivLeft_C, add_comm]

omit [Fintype κ] in
theorem eval_optionEquivLeft (x : MvPolynomial κ ℚ) (f : MvPolynomial (Option κ) ℚ) :
    (optionEquivLeft ℚ κ f).eval x = aeval (fun o => o.elim x X) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

omit [Fintype κ] in
theorem optionEquivLeft_killVar [DecidableEq κ] (a : κ) (f : MvPolynomial (Option κ) ℚ) :
    optionEquivLeft ℚ κ (killVar (some a) f) =
      (optionEquivLeft ℚ κ f).map (killVar a : MvPolynomial κ ℚ →+* MvPolynomial κ ℚ) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [killVar, optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    have hX : optionEquivLeft ℚ κ (killVar (some a) (X o)) = (optionEquivLeft ℚ κ (X o)).map
        (killVar a : MvPolynomial κ ℚ →+* MvPolynomial κ ℚ) := by
      rcases o with _ | j
      · simp [killVar, optionEquivLeft_X_none]
      · rcases eq_or_ne j a with rfl | h <;> simp [*, killVar, optionEquivLeft_X_some]
    rw [map_mul, map_mul, map_mul, hp, hX, Polynomial.map_mul]

theorem component_mapDomain_twistExponent (l : κ → ℤ) (ε : ℤ) (d : ℕ)
    (p : AddMonoidAlgebra ℤ (Option κ → ℚ)) :
    component d (AddMonoidAlgebra.mapDomain (twistExponent l ε) p) =
      (optionEquivLeft ℚ κ (component d p)).eval
        (C (-(ε : ℚ)) * linForm fun i => (l i : ℚ)) := by
  rw [eval_optionEquivLeft]
  refine component_mapDomain _ _ (fun v => ?_) d p
  simp only [linForm, twistExponent]
  rw [Fintype.sum_option, map_add, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
  simp only [map_mul, aeval_C, aeval_X, algebraMap_eq, Option.elim_none, Option.elim_some,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [map_sub, map_mul, map_neg]; ring

namespace TwistData

variable [DecidableEq κ] {e : Matrix κ κ ℤ} {l : κ → ℤ} {ε : ℤ} (T : TwistData e l ε)

/-- The family of the link with the unknot left out. -/
def base : PotentialFamily e := T.source.restrict .some

/-- The linking numbers of the unknot with the components in `J`. -/
def weight (_T : TwistData e l ε) (J : Finset κ) : κ → ℚ :=
  fun i => if i ∈ J then (l i : ℚ) else 0

/-- The component of degree `d` of the sublink on `J ∪ U`, as a polynomial in the variable of
`U`. -/
def expansion (d : ℕ) (J : Finset κ) : Polynomial (MvPolynomial κ ℚ) :=
  optionEquivLeft ℚ κ (component d (T.source.poly J.insertNone))

omit [Fintype κ] in
theorem weight_apply_eq_zero (J : Finset κ) : ∀ i ∉ J, T.weight J i = 0 := fun _ hi => if_neg hi

omit [Fintype κ] in
theorem cast_weight (J : Finset κ) :
    (fun i => (((if i ∈ J then l i else 0) : ℤ) : ℚ)) = T.weight J := by
  ext i; simp only [weight]; split_ifs <;> simp

theorem eval_expansion {J : Finset κ} (hJ : J.Nonempty) :
    (T.expansion (J.card - 1) J).eval (C (-(ε : ℚ)) * linForm (T.weight J)) =
        T.target.torresForm (T.weight J) J ∧
      (T.expansion (J.card + 1) J).eval (C (-(ε : ℚ)) * linForm (T.weight J)) =
        linForm (T.weight J) * T.target.qPoly J +
          C (1 / 24) * linForm (T.weight J) ^ 2 * T.target.torresForm (T.weight J) J := by
  have h := T.target.components_of_mul_eq hJ (T.weight_apply_eq_zero J)
    ((mul_comm _ _).trans (T.twist J hJ).symm)
  rwa [component_mapDomain_twistExponent, component_mapDomain_twistExponent, cast_weight] at h

theorem coeff_zero_expansion {J : Finset κ} (hJ : J.Nonempty) :
    (T.expansion (J.card - 1) J).coeff 0 = T.base.torresForm (T.weight J) J ∧
      (T.expansion (J.card + 1) J).coeff 0 = linForm (T.weight J) * T.base.qPoly J +
          C (1 / 24) * linForm (T.weight J) ^ 2 * T.base.torresForm (T.weight J) J := by
  have h := congrArg
    (AddMonoidAlgebra.mapDomain (compExponent (Function.Embedding.some : κ ↪ Option κ)))
    (T.source.torres (J.map .some) none (by simp) (hJ.map))
  rw [AddMonoidAlgebra.mapDomain_mul, AddMonoidAlgebra.mapDomain_mul,
    mapDomain_compExponent_denominator, mapDomain_compExponent_bracket, setZero,
    AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff,
    ← Finsupp.mapDomain_comp,
    ← insertNone_eq_insert] at h
  have hv : linkVector (consMatrix e l ε) none (J.map .some) ∘
      (Function.Embedding.some : κ ↪ Option κ) = T.weight J := by
    ext j; simp [linkVector, weight, consMatrix]
  rw [hv] at h
  have hp : (compExponent (Function.Embedding.some : κ ↪ Option κ)) ∘
      (fun v => Function.update v none (0 : ℚ)) =
      twistExponent (fun i => if i ∈ J then l i else 0) 0 := by
    ext v j; simp [twistExponent]
  rw [hp] at h
  change AddMonoidAlgebra.mapDomain (twistExponent (fun i => if i ∈ J then l i else 0) 0)
    (T.source.poly J.insertNone) * _ = _ at h
  rw [← PotentialFamily.restrict_poly] at h
  have h2 := T.base.components_of_mul_eq hJ (T.weight_apply_eq_zero J) h
  simpa [component_mapDomain_twistExponent, Polynomial.coeff_zero_eq_eval_zero, expansion]
    using h2

/-- The positive powers of the variable of `U`, evaluated, in the two degrees. -/
theorem weight_mul_eval_divX {J : Finset κ} (hJ : J.Nonempty) :
    C (-(ε : ℚ)) * linForm (T.weight J) *
        (T.expansion (J.card - 1) J).divX.eval (C (-(ε : ℚ)) * linForm (T.weight J)) =
      T.target.torresForm (T.weight J) J - T.base.torresForm (T.weight J) J ∧
    C (-(ε : ℚ)) * linForm (T.weight J) *
        (T.expansion (J.card + 1) J).divX.eval (C (-(ε : ℚ)) * linForm (T.weight J)) =
      linForm (T.weight J) * (T.target.qPoly J - T.base.qPoly J) +
        C (1 / 24) * linForm (T.weight J) ^ 2 *
          (T.target.torresForm (T.weight J) J - T.base.torresForm (T.weight J) J) := by
  have key : ∀ (p : Polynomial (MvPolynomial κ ℚ)) (x : MvPolynomial κ ℚ),
      x * p.divX.eval x = p.eval x - p.coeff 0 := fun p x => by
    have h := congrArg (Polynomial.eval x) (Polynomial.X_mul_divX_add p)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at h
    linear_combination h
  rw [key, key, (T.eval_expansion hJ).1, (T.eval_expansion hJ).2, (T.coeff_zero_expansion hJ).1,
    (T.coeff_zero_expansion hJ).2]
  exact ⟨rfl, by ring⟩

theorem qPoly_sub_qPoly_of_weight_ne_zero {J : Finset κ} {j : κ} (hj : j ∈ J) (hl : l j ≠ 0) :
    T.target.qPoly J - T.base.qPoly J =
      C (-(ε : ℚ)) *
          (T.expansion (J.card + 1) J).divX.eval (C (-(ε : ℚ)) * linForm (T.weight J)) -
        C (1 / 24) * linForm (T.weight J) *
          (T.target.torresForm (T.weight J) J - T.base.torresForm (T.weight J) J) := by
  have hS : linForm (T.weight J) ≠ 0 := linForm_ne_zero (i := j) (by simpa [weight, hj] using hl)
  refine mul_left_cancel₀ hS ?_
  linear_combination -(T.weight_mul_eval_divX ⟨j, hj⟩).2

/-- The twist on the component of degree `|J|`. -/
theorem qPoly_sub_qPoly {J : Finset κ} (hJ : J.Nonempty) {a : κ} (ha : a ∉ J) (hla : l a = 1)
    (hea : ∀ j ∈ J, e a j = 1) :
    T.target.qPoly J - T.base.qPoly J =
      C (-(ε : ℚ)) *
          (T.expansion (J.card + 1) J).divX.eval (C (-(ε : ℚ)) * linForm (T.weight J)) -
        C (1 / 24) * linForm (T.weight J) *
          (T.target.torresForm (T.weight J) J - T.base.torresForm (T.weight J) J) := by
  by_cases hl : ∃ j ∈ J, l j ≠ 0
  · obtain ⟨j, hj, hlj⟩ := hl
    exact T.qPoly_sub_qPoly_of_weight_ne_zero hj hlj
  push Not at hl
  have hw : T.weight J = 0 := funext fun i => by
    simp only [weight, Pi.zero_apply]; split_ifs with h <;> simp [*]
  set K := insert a J with hK
  have haK : a ∈ K := Finset.mem_insert_self a J
  have hKne : K.Nonempty := ⟨a, haK⟩
  have hcard : K.card = J.card + 1 := Finset.card_insert_of_notMem ha
  have hcard' : 2 ≤ K.card := by have := hJ.card_pos; omega
  set σ := linForm (indicatorVector J) with hσ
  have hkill : killVar a (linForm (T.weight K)) = 0 := by
    rw [killVar_linForm, ← linForm_zero]
    congr 1
    ext i
    rcases eq_or_ne i a with rfl | h
    · simp
    · by_cases hi : i ∈ J <;> simp [weight, hK, h, hi, hl i]
  have hsrc : linkVector e a J = indicatorVector J := funext fun j => by
    simp only [linkVector, indicatorVector]; split_ifs with h <;> simp [hea j, h]
  have htgt : linkVector (blowDownMatrix e l ε) a J = indicatorVector J := funext fun j => by
    simp only [linkVector, indicatorVector]
    split_ifs with h <;> simp [blowDownMatrix, hea j, hl j, h]
  -- the coefficient of the variable of `U` in the sublink on `J ∪ a ∪ U`, with `a` set to zero
  have hins : K.insertNone = insert (some a) J.insertNone := by
    ext o; cases o <;> simp [hK]
  have hane : some a ∉ J.insertNone := by simpa using ha
  have hJU : J.insertNone.Nonempty := ⟨none, by simp⟩
  have hcardU : J.insertNone.card = J.card + 1 := Finset.card_insertNone J
  have hlead : optionEquivLeft ℚ κ
      (linForm (linkVector (consMatrix e l ε) (some a) J.insertNone)) =
      Polynomial.C σ + Polynomial.X := by
    rw [optionEquivLeft_linForm]
    have h1 : linkVector (consMatrix e l ε) (some a) J.insertNone none = 1 := by
      simp [linkVector, consMatrix, hla]
    have h2 : linkVector (consMatrix e l ε) (some a) J.insertNone ∘ some = indicatorVector J :=
      funext fun j => by
        simp only [Function.comp_apply, linkVector, indicatorVector, Finset.some_mem_insertNone]
        split_ifs with h <;> simp [consMatrix, hea j, h]
    simp [h1, h2, hσ]
  have c1 : ∀ G : Polynomial (MvPolynomial κ ℚ),
      ((Polynomial.C σ + Polynomial.X) * G).coeff 0 = σ * G.coeff 0 ∧
      ((Polynomial.C σ + Polynomial.X) * G).coeff 1 = σ * G.coeff 1 + G.coeff 0 := fun G => by
    simp [add_mul, Polynomial.coeff_X_mul]
  have hP0 : (T.expansion (J.card - 1) J).coeff 0 = 0 := by
    rw [(T.coeff_zero_expansion hJ).1, hw, PotentialFamily.torresForm_zero]
  have hQ0 : (T.expansion (J.card + 1) J).coeff 0 = 0 := by
    rw [(T.coeff_zero_expansion hJ).2, hw, linForm_zero]; simp
  have hP1 : killVar a ((T.expansion (K.card - 1) K).coeff 1) =
      σ * (T.expansion (J.card - 1) J).coeff 1 := by
    have h := T.source.killVar_component hane hJU
    rw [PotentialFamily.torresForm, if_neg (by omega), hcardU, ← hins] at h
    have h' := congrArg (fun f => (optionEquivLeft ℚ κ f).coeff 1) h
    simp only [map_mul, hlead, optionEquivLeft_killVar, Polynomial.coeff_map,
      RingHom.coe_coe] at h'
    rw [expansion, show K.card - 1 = J.card + 1 - 1 by omega, h', (c1 _).2,
      show J.card + 1 - 2 = J.card - 1 by omega]
    rw [expansion] at hP0
    rw [hP0, add_zero]
    rfl
  have hQ1 : killVar a ((T.expansion (K.card + 1) K).coeff 1) =
      σ * (T.expansion (J.card + 1) J).coeff 1 +
        C (1 / 24) * σ ^ 3 * (T.expansion (J.card - 1) J).coeff 1 := by
    have h := T.source.killVar_qPoly hane hJU
    rw [PotentialFamily.qPoly, Finset.card_insert_of_notMem hane, if_neg (by omega),
      PotentialFamily.qPoly, if_neg (by omega), PotentialFamily.torresForm, if_neg (by omega),
      hcardU, ← hins] at h
    have h' := congrArg (fun f => (optionEquivLeft ℚ κ f).coeff 1) h
    simp only [map_mul, map_add, hlead, optionEquivLeft_killVar, optionEquivLeft_C,
      Polynomial.coeff_map, RingHom.coe_coe, Polynomial.coeff_add, pow_two,
      mul_assoc, Polynomial.coeff_C_mul] at h'
    rw [expansion, show K.card + 1 = J.card + 1 + 1 by omega, h']
    simp only [fun G => (c1 G).1, fun G => (c1 G).2, show J.card + 1 - 2 = J.card - 1 by omega]
    rw [expansion] at hP0 hQ0
    rw [hP0, hQ0]
    simp only [expansion]
    ring
  -- the case of a linking form that is not zero, for `J ∪ a`, with `a` set to zero
  have hev : ∀ p : Polynomial (MvPolynomial κ ℚ),
      killVar a (p.divX.eval (C (-(ε : ℚ)) * linForm (T.weight K))) = killVar a (p.coeff 1) := by
    intro p
    rw [← AlgHom.coe_toRingHom, ← Polynomial.eval_map_apply]
    simp [hkill, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]
  have hTK : ∀ (e' : Matrix κ κ ℤ) (F : PotentialFamily e'),
      F.torresForm (T.weight K) K = linForm (T.weight K) * component (J.card - 1) (F.poly K) :=
    fun e' F => by rw [PotentialFamily.torresForm, if_neg (by omega)]; congr 2; omega
  have hS : linForm (T.weight K) ≠ 0 :=
    linForm_ne_zero (i := a) (by simp [weight, haK, hla])
  have hdP : component (J.card - 1) (T.target.poly K) - component (J.card - 1) (T.base.poly K) =
      C (-(ε : ℚ)) *
        (T.expansion (K.card - 1) K).divX.eval (C (-(ε : ℚ)) * linForm (T.weight K)) := by
    refine mul_left_cancel₀ hS ?_
    have h := (T.weight_mul_eval_divX hKne).1
    rw [hTK, hTK] at h
    linear_combination -h
  have kP := congrArg (killVar a) hdP
  rw [map_sub, map_mul, hev, hP1, T.target.killVar_component ha hJ,
    T.base.killVar_component ha hJ, htgt, hsrc] at kP
  have kQ := congrArg (killVar a) (T.qPoly_sub_qPoly_of_weight_ne_zero haK (by simp [hla]))
  rw [map_sub, map_sub, map_mul, map_mul, hev, hQ1, map_mul, hkill, T.target.killVar_qPoly ha hJ,
    T.base.killVar_qPoly ha hJ, htgt, hsrc, ← hσ] at kQ
  have hσ0 : σ ≠ 0 := linForm_ne_zero (i := hJ.choose)
    (by simp [indicatorVector, hJ.choose_spec])
  have hC : killVar a (C (-(ε : ℚ))) = C (-(ε : ℚ)) := by simp [killVar]
  rw [hC] at kP kQ
  rw [hw, linForm_zero, mul_zero, mul_zero, zero_mul, sub_zero,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]
  refine mul_left_cancel₀ hσ0 ?_
  linear_combination kQ - C (1 / 24) * σ ^ 2 * kP

end TwistData

end Lescop
