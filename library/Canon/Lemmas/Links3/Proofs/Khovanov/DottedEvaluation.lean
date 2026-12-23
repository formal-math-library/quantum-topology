import Canon.Lemmas.StatementNotions.Mutation.EvaluationFunctor
import Canon.Published3.Khovanov.DecoratedTheory
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Two field theories on dotted cobordisms

For a unit `u` of `R` the matrices `KhovanovB.Wehrli.dotEntry u` of dotted cobordisms are those of
the Frobenius algebra `R[X]/(X² - 2uX + u²)`, that is of `Published3.dottedEntry` for `h = 2u` and
`t = -u²`, in the basis `1`, `X - u` instead of `1`, `X`. When `2 = 0` in `R` this carries the
evaluation `KhovanovB.Wehrli.evalMatrix u` of decorated cobordisms to the field theory of
`R[X]/(X² - u²)`.

## Main results

* `Published3.Links.DottedEvaluation.labelChange`: the change of basis.
* `Published3.Links.DottedEvaluation.dotEntry_eq`: the matrices of dotted cobordisms.
* `Published3.Links.DottedEvaluation.evalMatrix_eq`: the evaluation of decorated cobordisms.
-/

open BarNatan Finset KhovanovB
open scoped QuadraticAlgebra

namespace Published3.Links.DottedEvaluation

section Expansion

variable {R A L κ : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype L] [DecidableEq L]
  [DecidableEq κ]

/-- A multilinear form at a combination of two labels in each place is the sum of its values at all
the choices of labels. -/
theorem map_two_labels (f : MultilinearMap R (fun _ : L => A) R) (c c' : L → R) (v v' : A) :
    f (fun l => c l • v + c' l • v') = ∑ T : Finset L, (∏ l, if l ∈ T then c l else c' l) *
      f fun l => if l ∈ T then v else v' := by
  refine (f.map_add_univ (fun l => c l • v) fun l => c' l • v').trans
    (sum_congr rfl fun T _ => ?_)
  rw [← smul_eq_mul, ← f.map_smul_univ]
  congr 1
  funext l
  by_cases h : l ∈ T <;> simp [piecewise, h]

/-- The product, over the fibres of a map `p`, of the values of a linear form at the products of
the labels in the fibre and of a coefficient. -/
def fibreForm (K : Finset κ) (p : L → κ) (hp : ∀ l, p l ∈ K) (ε : A →ₗ[R] R) (a : κ → A) :
    MultilinearMap R (fun _ : L => A) R :=
  have key : ∀ [DecidableEq L] (c : L → A) (x : L) (v : A),
      ∏ r ∈ K, ε (a r * ∏ l with p l = r, Function.update c x v l) =
        ε (v * (a (p x) * ∏ l ∈ univ.filter (fun l => p l = p x) \ {x}, c l)) *
          ∏ r ∈ K.erase (p x), ε (a r * ∏ l with p l = r, c l) := by
    intro _ c x v
    rw [← mul_prod_erase K _ (hp x)]
    congr 1
    · rw [prod_update_of_mem (by simp), mul_left_comm]
    · refine prod_congr rfl fun r hr => ?_
      rw [prod_update_of_notMem fun h => (mem_erase.1 hr).1 (mem_filter.1 h).2.symm]
  { toFun := fun c => ∏ r ∈ K, ε (a r * ∏ l with p l = r, c l)
    map_update_add' := fun c x v w => by rw [key, key, key, add_mul, map_add, add_mul]
    map_update_smul' := fun c x s v => by
      rw [key, key, smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc] }

end Expansion

variable {R : Type*} [CommRing R] (u : R)

/-- The change of basis from `1`, `X` to `1`, `X - u` in every place: the coefficient, in the pure
tensor of the set `S` of places with the label `X`, of the pure tensor of the set `T` of places
with the label `X - u`. It is `u ^ n`, where `n` counts the places of `S` outside `T`, when `T` is
contained in `S`, and zero otherwise. -/
def labelChange (L : Type*) [Fintype L] [DecidableEq L] : Matrix (Finset L) (Finset L) R :=
  Matrix.of fun S T => ∏ l, if l ∈ T then (if l ∈ S then 1 else 0) else if l ∈ S then u else 1

/-- The change of basis for `-u` is inverse to the one for `u`. -/
theorem labelChange_mul_neg (L : Type*) [Fintype L] [DecidableEq L] :
    labelChange u L * labelChange (-u) L = 1 := by
  ext S V
  have h := map_two_labels (MultilinearMap.mkPiAlgebra R L R)
    (fun l => (if l ∈ S then 1 else 0) * if l ∈ V then 1 else -u)
    (fun l => (if l ∈ S then u else 1) * if l ∈ V then 0 else 1) 1 1
  simp only [MultilinearMap.mkPiAlgebra_apply, ite_self, prod_const_one, mul_one, smul_eq_mul] at h
  have h' : (labelChange u L * labelChange (-u) L) S V = ∑ T : Finset L, ∏ l,
      if l ∈ T then (if l ∈ S then 1 else 0) * (if l ∈ V then 1 else -u)
        else (if l ∈ S then u else 1) * if l ∈ V then 0 else 1 := by
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun T _ => prod_mul_distrib.symm.trans (prod_congr rfl fun l _ => ?_)
    by_cases hT : l ∈ T <;> by_cases hV : l ∈ V <;> simp [hT, hV]
  rw [h', ← h, Matrix.one_apply]
  by_cases hSV : S = V
  · subst hSV
    rw [if_pos rfl]
    exact prod_eq_one fun l _ => by by_cases hl : l ∈ S <;> simp [hl]
  · rw [if_neg hSV]
    obtain ⟨l, hl⟩ : ∃ l, ¬ (l ∈ S ↔ l ∈ V) := by
      by_contra hcon
      exact hSV (Finset.ext fun l => not_not.1 fun hl => hcon ⟨l, hl⟩)
    refine prod_eq_zero (mem_univ l) ?_
    by_cases hS : l ∈ S <;> by_cases hV : l ∈ V <;> simp_all

section Entries

/-- The square of `X - u` is zero in `R[X]/(X² - 2uX + u²)`. -/
theorem sub_mul_self : (ω - algebraMap R (QuadraticAlgebra R (-u ^ 2) (2 * u)) u) *
    (ω - algebraMap R (QuadraticAlgebra R (-u ^ 2) (2 * u)) u) = 0 := by
  ext <;> simp <;> ring

/-- The counit at a multiple of `X - u`. -/
theorem counit_algebraMap_mul (r : R) :
    rankTwoCounit (2 * u) (-u ^ 2) (algebraMap R _ r * (ω - algebraMap R _ u)) = r := by
  simp [rankTwoCounit]

/-- The counit at a constant. -/
theorem counit_algebraMap (r : R) :
    rankTwoCounit (2 * u) (-u ^ 2) (algebraMap R _ r) = 0 := by
  simp [rankTwoCounit]

/-- A power of `X` in `R[X]/(X² - 2uX + u²)`, in the basis `1`, `X - u`. -/
theorem omega_pow (u : Rˣ) (d : ℕ) : (ω : QuadraticAlgebra R (-(u : R) ^ 2) (2 * u)) ^ d =
    algebraMap R _ ((u : R) ^ d) + algebraMap R _ ((u : R) ^ d * ((d : R) * ((u⁻¹ : Rˣ) : R))) *
      (ω - algebraMap R _ (u : R)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hY := sub_mul_self (u : R)
    have hu : algebraMap R (QuadraticAlgebra R (-(u : R) ^ 2) (2 * u)) u *
        algebraMap R _ ((u⁻¹ : Rˣ) : R) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    rw [pow_succ (ω : QuadraticAlgebra R (-(u : R) ^ 2) (2 * u)), ih]
    simp only [map_mul, map_pow, map_natCast, Nat.cast_succ, map_add, map_one]
    linear_combination algebraMap R (QuadraticAlgebra R (-(u : R) ^ 2) (2 * u)) u ^ d * d *
      algebraMap R _ ((u⁻¹ : Rˣ) : R) * hY -
        algebraMap R (QuadraticAlgebra R (-(u : R) ^ 2) (2 * u)) u ^ d *
          (ω - algebraMap R _ (u : R)) * hu

/-- The factor of a component in the one evaluation, as a value of the counit of the Frobenius
algebra of the other. -/
theorem dotValue_eq (u : Rˣ) (g d m : ℕ) :
    Wehrli.dotValue u g d m = rankTwoCounit (2 * (u : R)) (-(u : R) ^ 2)
      (ω ^ d * (2 * ω - algebraMap R _ (2 * (u : R))) ^ g * (ω - algebraMap R _ (u : R)) ^ m) := by
  have hY := sub_mul_self (u : R)
  have h2 : ω ^ d * (2 * ω - algebraMap R (QuadraticAlgebra R (-(u : R) ^ 2) (2 * u))
      (2 * (u : R))) ^ g * (ω - algebraMap R _ (u : R)) ^ m =
      (2 ^ g : R) • (ω ^ d * (ω - algebraMap R _ (u : R)) ^ (g + m)) := by
    rw [Algebra.smul_def, map_pow, map_mul, map_ofNat, ← mul_sub, mul_pow, pow_add]
    ring
  rw [h2, map_smul, smul_eq_mul, Wehrli.dotValue, loadValue, mul_assoc]
  congr 1
  match g + m with
  | 0 => rw [pow_zero, mul_one, omega_pow, map_add, counit_algebraMap, counit_algebraMap_mul,
      zero_add]; simp
  | 1 => rw [pow_one, omega_pow, add_mul, mul_assoc, hY, mul_zero, add_zero,
      counit_algebraMap_mul]; simp
  | k + 2 => rw [pow_add _ k 2, pow_two (ω - _), hY, mul_zero, mul_zero, map_zero]; simp

variable {O O' : Smoothing 0} (C : DottedCobordism O O')

/-- The product, over the components of a dotted cobordism that have boundary, of the values of the
counit at the product of `X` for each dot, of the handle element for each handle, and of given
labels of the circles. The closed components are not included: they contribute a further factor
(`dottedEntry_eq_labelledValue`). -/
def labelledValue (h t : R) (a : O.Loop → QuadraticAlgebra R t h)
    (b : O'.Loop → QuadraticAlgebra R t h) : R :=
  ∏ r ∈ univ.image C.toCobordism.cls, rankTwoCounit h t
    (ω ^ r.sup C.dots * (2 * ω - algebraMap R _ h) ^ r.sup C.genus *
      (∏ l with C.toCobordism.cls (Sum.inr (Sum.inl l)) = r, a l) *
        ∏ l with C.toCobordism.cls (Sum.inr (Sum.inr l)) = r, b l)

/-- The labels of the incoming circles on a component that differ from `1` multiply to a power. -/
theorem prod_in {A : Type*} [CommRing A] (x : A) (S : Finset O.Loop) {r : Finset (Port O O')}
    (hr : r ∈ univ.image C.toCobordism.cls) :
    ∏ l with C.toCobordism.cls (Sum.inr (Sum.inl l)) = r, (if l ∈ S then x else 1) =
      x ^ #{l ∈ S | Sum.inr (Sum.inl l) ∈ r} := by
  obtain ⟨p, -, rfl⟩ := mem_image.1 hr
  rw [prod_ite, prod_const, prod_const_one, mul_one, filter_filter]
  congr 2
  ext l
  simp [C.toCobordism.cls_eq_iff_mem, and_comm]

/-- The labels of the outgoing circles on a component that differ from `1` multiply to a power. -/
theorem prod_out {A : Type*} [CommRing A] (x : A) (S : Finset O'.Loop) {r : Finset (Port O O')}
    (hr : r ∈ univ.image C.toCobordism.cls) :
    ∏ l with C.toCobordism.cls (Sum.inr (Sum.inr l)) = r, (if l ∈ S then 1 else x) =
      x ^ #{l ∈ Sᶜ | Sum.inr (Sum.inr l) ∈ r} := by
  obtain ⟨p, -, rfl⟩ := mem_image.1 hr
  rw [prod_ite, prod_const_one, one_mul, prod_const, filter_filter]
  congr 2
  ext l
  simp [C.toCobordism.cls_eq_iff_mem, and_comm]

/-- The matrix entries of the one theory, with the labels `1` and `X`. -/
theorem dottedEntry_eq_labelledValue (h t : R) (S : Finset O.Loop) (S' : Finset O'.Loop) :
    dottedEntry h t C S S' = labelledValue C h t (fun l => if l ∈ S then ω else 1)
      (fun l => if l ∈ S' then 1 else ω - algebraMap R _ h) *
        (C.closed.map fun c => componentValue h t c.1 c.2 0).prod := by
  rw [dottedEntry, labelledValue]
  congr 1
  refine prod_congr rfl fun r hr => ?_
  rw [prod_in C _ S hr, prod_out C _ S' hr, componentValue, pow_add]
  congr 1
  ring

/-- The matrix entries of the other theory, with the labels `1` and `X - u`. -/
theorem dotEntry_eq_labelledValue (u : Rˣ) (S : Finset O.Loop) (S' : Finset O'.Loop) :
    Wehrli.dotEntry u C S S' = labelledValue C (2 * (u : R)) (-(u : R) ^ 2)
      (fun l => if l ∈ S then ω - algebraMap R _ (u : R) else 1)
      (fun l => if l ∈ S' then 1 else ω - algebraMap R _ (u : R)) *
        (C.closed.map fun c => componentValue (2 * (u : R)) (-(u : R) ^ 2) c.1 c.2 0).prod := by
  rw [Wehrli.dotEntry, labelledValue]
  congr 1
  · refine prod_congr rfl fun r hr => ?_
    rw [prod_in C _ S hr, prod_out C _ S' hr, dotValue_eq, Cobordism.markCount, pow_add, mul_assoc,
      mul_assoc, mul_assoc]
  · refine congrArg Multiset.prod (Multiset.map_congr rfl fun c _ => ?_)
    rw [dotValue_eq, componentValue]
    simp

/-- Changing the labels of the outgoing circles. -/
theorem labelledValue_out (a : O.Loop → QuadraticAlgebra R (-u ^ 2) (2 * u))
    (T : Finset O'.Loop) :
    labelledValue C (2 * u) (-u ^ 2) a (fun l => if l ∈ T then 1 else ω - algebraMap R _ u) =
      ∑ S : Finset O'.Loop, labelledValue C (2 * u) (-u ^ 2) a
        (fun l => if l ∈ S then 1 else ω - algebraMap R _ (2 * u)) * labelChange u O'.Loop S T := by
  have h := map_two_labels (fibreForm (univ.image C.toCobordism.cls)
    (fun l : O'.Loop => C.toCobordism.cls (Sum.inr (Sum.inr l)))
    (fun l => mem_image_of_mem _ (mem_univ _)) (rankTwoCounit (2 * u) (-u ^ 2))
    fun r => ω ^ r.sup C.dots * (2 * ω - algebraMap R _ (2 * u)) ^ r.sup C.genus *
      ∏ l with C.toCobordism.cls (Sum.inr (Sum.inl l)) = r, a l)
    (fun l => if l ∈ T then 1 else u) (fun l => if l ∈ T then 0 else 1) 1
    (ω - algebraMap R _ (2 * u))
  have e : (fun l => (if l ∈ T then 1 else ω - algebraMap R _ u :
      QuadraticAlgebra R (-u ^ 2) (2 * u))) = fun l => (if l ∈ T then 1 else u : R) •
        (1 : QuadraticAlgebra R (-u ^ 2) (2 * u)) + (if l ∈ T then 0 else 1 : R) •
          (ω - algebraMap R _ (2 * u)) := by
    funext l
    by_cases hl : l ∈ T
    · simp [hl]
    · simp only [hl, if_false, Algebra.smul_def, map_one, map_mul, map_ofNat]
      ring
  rw [e]
  refine h.trans (sum_congr rfl fun S _ => (mul_comm _ _).trans (congrArg (_ * ·) ?_))
  refine prod_congr rfl fun l _ => ?_
  by_cases hS : l ∈ S <;> by_cases hT : l ∈ T <;> simp [hS, hT]

/-- Changing the labels of the incoming circles. -/
theorem labelledValue_in (b : O'.Loop → QuadraticAlgebra R (-u ^ 2) (2 * u))
    (S : Finset O.Loop) :
    labelledValue C (2 * u) (-u ^ 2) (fun l => if l ∈ S then ω else 1) b =
      ∑ T : Finset O.Loop, labelChange u O.Loop S T * labelledValue C (2 * u) (-u ^ 2)
        (fun l => if l ∈ T then ω - algebraMap R _ u else 1) b := by
  have h := map_two_labels (fibreForm (univ.image C.toCobordism.cls)
    (fun l : O.Loop => C.toCobordism.cls (Sum.inr (Sum.inl l)))
    (fun l => mem_image_of_mem _ (mem_univ _)) (rankTwoCounit (2 * u) (-u ^ 2))
    fun r => ω ^ r.sup C.dots * (2 * ω - algebraMap R _ (2 * u)) ^ r.sup C.genus *
      ∏ l with C.toCobordism.cls (Sum.inr (Sum.inr l)) = r, b l)
    (fun l => if l ∈ S then 1 else 0) (fun l => if l ∈ S then u else 1)
    (ω - algebraMap R _ u) 1
  have e : (fun l => (if l ∈ S then ω else 1 : QuadraticAlgebra R (-u ^ 2) (2 * u))) =
      fun l => (if l ∈ S then 1 else 0 : R) • (ω - algebraMap R _ u) +
        (if l ∈ S then u else 1 : R) • (1 : QuadraticAlgebra R (-u ^ 2) (2 * u)) := by
    funext l
    by_cases hl : l ∈ S
    · simp only [hl, if_true, Algebra.smul_def, map_one, one_mul, mul_one, sub_add_cancel]
    · simp [hl]
  have key : ∀ a : O.Loop → QuadraticAlgebra R (-u ^ 2) (2 * u),
      labelledValue C (2 * u) (-u ^ 2) a b = fibreForm (univ.image C.toCobordism.cls)
        (fun l : O.Loop => C.toCobordism.cls (Sum.inr (Sum.inl l)))
        (fun l => mem_image_of_mem _ (mem_univ _)) (rankTwoCounit (2 * u) (-u ^ 2))
        (fun r => ω ^ r.sup C.dots * (2 * ω - algebraMap R _ (2 * u)) ^ r.sup C.genus *
          ∏ l with C.toCobordism.cls (Sum.inr (Sum.inr l)) = r, b l) a := fun a =>
    prod_congr rfl fun r _ => congrArg _ (mul_right_comm _ _ _)
  rw [e, key, h]
  exact sum_congr rfl fun T _ => congrArg (_ * ·) (key _).symm

end Entries

/-- The change of basis intertwines the matrices of the two theories, for `h = 2u` and
`t = -u²`. -/
theorem dottedEntry_mul_labelChange (u : Rˣ) {O O' : Smoothing 0} (C : DottedCobordism O O') :
    Matrix.of (dottedEntry (2 * (u : R)) (-(u : R) ^ 2) C) * labelChange (u : R) O'.Loop =
      labelChange (u : R) O.Loop * Matrix.of (Wehrli.dotEntry u C) := by
  ext S T
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.of_apply, dottedEntry_eq_labelledValue, dotEntry_eq_labelledValue]
  simp only [mul_right_comm _ _ (labelChange _ _ _ _), ← mul_assoc, ← sum_mul]
  rw [← labelledValue_out, ← labelledValue_in]

/-- **The matrices of dotted cobordisms**: those of the one theory are those of the other for
`h = 2u` and `t = -u²`, in the basis `1`, `X - u`. -/
theorem dotEntry_eq (u : Rˣ) {O O' : Smoothing 0} (C : DottedCobordism O O') :
    Matrix.of (Wehrli.dotEntry u C) = labelChange (-(u : R)) O.Loop *
      Matrix.of (dottedEntry (2 * (u : R)) (-(u : R) ^ 2) C) * labelChange (u : R) O'.Loop := by
  have h := labelChange_mul_neg (-(u : R)) O.Loop
  rw [neg_neg] at h
  rw [Matrix.mul_assoc, dottedEntry_mul_labelChange, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- The change of basis in the module of functions on the states of a collection of circles. -/
def labelEquiv (L : Type*) [Fintype L] [DecidableEq L] : (Finset L → R) ≃ₗ[R] (Finset L → R) :=
  LinearEquiv.ofLinearMap (Matrix.vecMulLinear (labelChange u L))
    (Matrix.vecMulLinear (labelChange (-u) L))
    (LinearMap.ext fun v => by
      have h := labelChange_mul_neg (-u) L
      rw [neg_neg] at h
      exact (Matrix.vecMul_vecMul v _ _).trans (by rw [h, Matrix.vecMul_one]; rfl))
    (LinearMap.ext fun v => (Matrix.vecMul_vecMul v _ _).trans (by
      rw [labelChange_mul_neg, Matrix.vecMul_one]
      rfl))

/-- **The evaluation of decorated cobordisms**: over an algebra over the field with two elements the
matrix of a morphism is that of its action in the field theory of `R[X]/(X² - u²)`, after the change
of basis. -/
theorem evalMatrix_eq {R : Type} [CommRing R] [Algebra (ZMod 2) R] (u : Rˣ) {O O' : Smoothing 0}
    (f : Wehrli.CobEll.of O ⟶ Wehrli.CobEll.of O') (v : Finset O.Loop → R) :
    labelEquiv (u : R) O'.Loop
        ((ModuleCat.Hom.hom ((decoratedFieldTheory ((u : R) ^ 2)).map f) :
          (Finset O.Loop → R) →ₗ[R] (Finset O'.Loop → R)) v) =
      Matrix.vecMul (labelEquiv (u : R) O.Loop v) (Wehrli.evalMatrix u O O' f) := by
  have h2 : (2 : R) = 0 := Wehrli.two_eq_zero_of_algebra
  have hneg : -(u : R) ^ 2 = (u : R) ^ 2 := by linear_combination -(u : R) ^ 2 * h2
  have hC : ∀ C : DottedCobordism O O',
      Matrix.of (dottedEntry 0 ((u : R) ^ 2) C) * labelChange (u : R) O'.Loop =
        labelChange (u : R) O.Loop * Matrix.of (Wehrli.dotEntry u C) := fun C => by
    have h := dottedEntry_mul_labelChange u C
    rwa [h2, zero_mul, hneg] at h
  obtain ⟨g, rfl⟩ := (Wehrli.CobEll.quotient 0).map_surjective f
  have key : decoratedMatrix ((u : R) ^ 2) O O' g * labelChange (u : R) O'.Loop =
      labelChange (u : R) O.Loop * Wehrli.freeEval u O O' g := by
    refine Cob3Dot.hom_induction (ZMod 2) (P := fun g => decoratedMatrix ((u : R) ^ 2) O O' g *
      labelChange (u : R) O'.Loop = labelChange (u : R) O.Loop * Wehrli.freeEval u O O' g)
      ?_ (fun C => ?_) (fun f₁ f₂ h₁ h₂ => ?_) (fun r f h => ?_) g
    · rw [map_zero, map_zero, Matrix.zero_mul, Matrix.mul_zero]
    · rw [decoratedMatrix_freeMk, Wehrli.freeEval_freeMk, hC]
    · rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, h₁, h₂]
    · rw [map_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul, h]
  rw [Wehrli.evalMatrix_map]
  refine (Matrix.vecMul_vecMul v (decoratedMatrix ((u : R) ^ 2) O O' g) _).trans ?_
  rw [key]
  exact (Matrix.vecMul_vecMul v _ _).symm

end Published3.Links.DottedEvaluation
