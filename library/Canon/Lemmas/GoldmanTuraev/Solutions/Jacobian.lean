/-
The Jacobian of first letters and the Jacobian of last letters.
-/
import Canon.GoldmanTuraev.KashiwaraVergne
import Canon.Lemmas.GoldmanTuraev.CyclicWords
import Canon.Lemmas.KashiwaraVergne.Friedrichs
import Canon.Lemmas.KashiwaraVergne.MapCoeff
import Canon.Lemmas.KashiwaraVergne.TanExp

/-!
# The two Jacobians

For a tuple of Lie series the Jacobian `GoldmanTuraev.jacobian`, built from first letters, is
minus the image under the antipode of the class of the series `KV.jacRep` of the Jacobian `KV.jac`
built from last letters.

## Main results

* `KV.Ass.antipode`: the antipode of series.
* `GoldmanTuraev.cyclicClass_eq_of_mk_eq`: series with one class in `tr` and one constant term
  have one class in `|A|`.
* `GoldmanTuraev.leftJacobian_eq_of_jac_eq`: the comparison.
-/

noncomputable section

open GradedCompletion Finset

namespace KV

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {X : Type*}

namespace Ass

/-- The antipode of the series: a word `x₁ ⋯ x_d` goes to `(-1)^d x_d ⋯ x₁`. -/
def antipode : Ass K X →ₗ[K] Ass K X :=
  mkLinear fun e =>
    ((FreeAlgebra.basisFreeMonoid K X).constr K fun w =>
      (-1 : K) ^ w.length • FreeAlgebra.basisFreeMonoid K X
        (FreeMonoid.ofList (FreeMonoid.toList w).reverse)) ∘ₗ
      component (FreeAlgebra.gradedPart K X) e

/-- The coefficients of the antipode of a series. -/
theorem coeff_antipode (f : Ass K X) (w : List X) :
    coeff w (antipode f) = (-1 : K) ^ w.length * coeff w.reverse f := by
  classical
  have hR : ((FreeAlgebra.basisFreeMonoid K X).coord (FreeMonoid.ofList w)).comp
      ((FreeAlgebra.basisFreeMonoid K X).constr K fun v =>
        (-1 : K) ^ v.length • FreeAlgebra.basisFreeMonoid K X
          (FreeMonoid.ofList (FreeMonoid.toList v).reverse)) =
      (-1 : K) ^ w.length •
        (FreeAlgebra.basisFreeMonoid K X).coord (FreeMonoid.ofList w.reverse) := by
    refine (FreeAlgebra.basisFreeMonoid K X).ext fun v => ?_
    simp only [LinearMap.comp_apply, Module.Basis.constr_basis, Module.Basis.coord_apply,
      map_smul, Module.Basis.repr_self, LinearMap.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    have hiff : FreeMonoid.ofList (FreeMonoid.toList v).reverse = FreeMonoid.ofList w ↔
        v = FreeMonoid.ofList w.reverse :=
      ⟨fun h => (List.reverse_reverse (FreeMonoid.toList v)).symm.trans
        (congrArg List.reverse (show (FreeMonoid.toList v).reverse = w from h)),
      fun h => by subst h; exact List.reverse_reverse w⟩
    by_cases h : v = FreeMonoid.ofList w.reverse
    · rw [if_pos (hiff.2 h), if_pos h, h]
      simp [FreeMonoid.length]
    · rw [if_neg (fun e => h (hiff.1 e)), if_neg h, mul_zero, mul_zero]
  rw [coeff_eq_repr_component, antipode, component_mkLinear,
    FreeAlgebra.repr_homogeneousComponent,
    if_pos (show (FreeMonoid.ofList w).length = w.length from rfl), coeff_eq_repr_component,
    List.length_reverse]
  exact LinearMap.congr_fun hR _

/-- The antipode keeps starting degrees. -/
theorem antipode_mem_degreeGE {f : Ass K X} {m : ℕ}
    (hf : f ∈ degreeGE (FreeAlgebra.gradedPart K X) m) :
    antipode f ∈ degreeGE (FreeAlgebra.gradedPart K X) m := by
  rw [mem_degreeGE_iff_coeff] at hf ⊢
  intro w hw
  rw [coeff_antipode, hf _ (by rwa [List.length_reverse]), mul_zero]

/-- The antipode reverses products. -/
theorem antipode_mul (f g : Ass K X) : antipode (f * g) = antipode g * antipode f := by
  refine ext fun w => ?_
  rw [coeff_antipode, coeff_mul, coeff_mul, List.length_reverse, mul_sum,
    ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi : i ≤ w.length := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [coeff_antipode, coeff_antipode, List.take_reverse, List.drop_reverse,
    show w.length - (w.length + 1 - 1 - i) = i by omega, List.length_take, List.length_drop,
    min_eq_left hi]
  rw [show (-1 : K) ^ w.length = (-1) ^ i * (-1) ^ (w.length - i) by
    rw [← pow_add, Nat.add_sub_cancel' hi]]
  ring

/-- The antipode fixes `1`. -/
theorem antipode_one : antipode (1 : Ass K X) = 1 := by
  refine ext fun w => ?_
  rw [coeff_antipode, coeff_one, coeff_one]
  by_cases h : w = []
  · simp [h]
  · simp [h]

/-- The antipode changes the signs of the letters. -/
theorem antipode_gen (x : X) : antipode (gen x : Ass K X) = -gen x := by
  classical
  refine ext fun w => ?_
  rw [coeff_antipode, map_neg, coeff_gen, coeff_gen]
  by_cases h : w = [x]
  · simp [h]
  · rw [if_neg h, if_neg fun e => h (by simpa using congrArg List.reverse e)]
    simp

/-- The antipode of a power. -/
theorem antipode_pow (f : Ass K X) (k : ℕ) : antipode (f ^ k) = antipode f ^ k := by
  induction k with
  | zero => exact antipode_one
  | succ k ih => rw [pow_succ, antipode_mul, ih, ← pow_succ']

/-- The antipode of a sum of a sequence of series. -/
theorem antipode_sum (s : ℕ → Ass K X) : antipode (sum s) = sum fun d => antipode (s d) := by
  refine ext fun w => ?_
  simp only [coeff_antipode, coeff_sum, mul_sum, List.length_reverse]

/-- The antipode of a Lie series is its negative. -/
theorem antipode_of_mem_lie {f : Ass K X} (hf : f ∈ lie K X) : antipode f = -f := by
  have key : ∀ p ∈ LieSubalgebra.lieSpan K (FreeAlgebra K X) (Set.range (FreeAlgebra.ι K)),
      antipode (FreeAlgebra.lift K (gen : X → Ass K X) p) =
        -FreeAlgebra.lift K (gen : X → Ass K X) p := fun p hp => by
    induction hp using LieSubalgebra.lieSpan_induction with
    | mem p hp =>
      obtain ⟨y, rfl⟩ := hp
      rw [FreeAlgebra.lift_ι_apply, antipode_gen]
    | zero => simp
    | add p q _ _ hp hq => rw [map_add, map_add, hp, hq, neg_add]
    | smul r p _ hp => rw [map_smul, map_smul, hp, smul_neg]
    | lie p q _ _ hp hq =>
      rw [Ring.lie_def, map_sub, map_mul, map_mul, map_sub, antipode_mul, antipode_mul, hp, hq]
      have hneg : ∀ a b : Ass K X, -a * -b = a * b := fun a b => neg_mul_neg a b
      rw [hneg, hneg, neg_sub]
  refine ext fun w => ?_
  have h := congrArg (coeff w) (key _ (mem_lie_iff.mp hf w.length))
  rw [coeff_antipode, map_neg, coeff_lift_gen_component, coeff_lift_gen_component,
    List.length_reverse, if_pos rfl, if_pos rfl] at h
  rw [coeff_antipode, map_neg, h]

/-- The antipode of the value of a power series at a series. -/
theorem antipode_evalSeries (p : PowerSeries K) (f : Ass K X) :
    antipode (evalSeries p f) = evalSeries p (antipode f) := by
  rw [evalSeries, evalSeries, antipode_sum]
  simp only [map_smul, antipode_pow]

/-- The class of the antipode of a series is determined by the class of the series. -/
theorem cyclicClass_antipode_apply [DecidableEq X] (f : Ass K X) (c : Cycle X) :
    cyclicClass (antipode f) c = (-1 : K) ^ c.length * cyclicClass f c.reverse := by
  rw [cyclicClass_apply, cyclicClass_apply, mul_sum]
  refine sum_nbij' List.reverse List.reverse ?_ ?_ (fun w _ => w.reverse_reverse)
    (fun w _ => w.reverse_reverse) fun w hw => ?_
  · intro w hw
    rw [Multiset.mem_toFinset, Cycle.mem_lists_iff_coe_eq] at hw ⊢
    rw [← hw, Cycle.reverse_coe]
  · intro w hw
    rw [Multiset.mem_toFinset, Cycle.mem_lists_iff_coe_eq] at hw ⊢
    rw [← Cycle.reverse_coe, hw, Cycle.reverse_reverse]
  · rw [Multiset.mem_toFinset, Cycle.mem_lists_iff_coe_eq] at hw
    rw [coeff_antipode, ← hw, Cycle.length_coe]

end Ass

variable {n : ℕ}

/-- The antipode commutes with the derivation of a tuple of Lie series. -/
theorem antipode_tupleDer {u : Fin n → Ass K (Fin n)} (hu : ∀ k, u k ∈ lie K (Fin n))
    (f : Ass K (Fin n)) : Ass.antipode (tupleDer u f) = tupleDer u (Ass.antipode f) := by
  refine LinearMap.congr_fun
    (Ass.linearMap_ext_of_lift_gen (T := Ass.antipode ∘ₗ tupleDer u)
      (T' := tupleDer u ∘ₗ Ass.antipode)
      (fun m f hf => Ass.antipode_mem_degreeGE (tupleDer_mem_degreeGE u hf))
      (fun m f hf => tupleDer_mem_degreeGE u (Ass.antipode_mem_degreeGE hf)) fun a => ?_) f
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    simp [Algebra.algebraMap_eq_smul_one, tupleDer_one, Ass.antipode_one]
  | grade1 x =>
    have hneg : ∀ a b : Ass K (Fin n), -a * -b = a * b := fun a b => neg_mul_neg a b
    rw [LinearMap.comp_apply, LinearMap.comp_apply, FreeAlgebra.lift_ι_apply, tupleDer_gen,
      map_sub, Ass.antipode_mul, Ass.antipode_mul, Ass.antipode_gen,
      Ass.antipode_of_mem_lie (hu x), map_neg, tupleDer_gen, hneg, hneg, neg_sub]
  | mul a b ha hb =>
    simp only [LinearMap.comp_apply] at ha hb ⊢
    simp only [map_mul, tupleDer_mul, map_add, Ass.antipode_mul, ha, hb]
    abel
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The antipode commutes with the powers of the derivation of a tuple of Lie series. -/
theorem antipode_tupleDer_pow {u : Fin n → Ass K (Fin n)} (hu : ∀ k, u k ∈ lie K (Fin n))
    (m : ℕ) (f : Ass K (Fin n)) :
    Ass.antipode ((tupleDer u ^ m) f) = (tupleDer u ^ m) (Ass.antipode f) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [pow_succ', Module.End.mul_apply, antipode_tupleDer hu, ih]

end KV

namespace GoldmanTuraev

open KV

variable {K : Type*} [Field K] {X : Type*} {n : ℕ}

/-- **Series with one class in `tr` and one constant term have one class in `|A|`.** -/
theorem cyclicClass_eq_of_mk_eq [DecidableEq X] {f g : Ass K X} (h : tr.mk f = tr.mk g)
    (h0 : Ass.coeff [] f = Ass.coeff [] g) : Ass.cyclicClass f = Ass.cyclicClass g := by
  have key : ∀ e ∈ trKer K X,
      Ass.cyclicClass e = Ass.coeff [] e • Ass.cyclicClass (1 : Ass K X) := fun e he => by
    induction he using Submodule.span_induction with
    | mem e he =>
      rcases he with rfl | ⟨a, b, rfl⟩
      · simp [Ass.coeff_one]
      · rw [map_sub, Ass.cyclicClass_mul_comm, sub_self, map_sub]
        simp [Ass.coeff_mul, mul_comm]
    | zero => simp
    | add e e' _ _ he he' => rw [map_add, map_add, he, he', add_smul]
    | smul r e _ he => rw [map_smul, map_smul, he, smul_assoc]
  have hk := key (f - g) (tr.mk_eq_zero_iff.1 (by rw [map_sub, h, sub_self]))
  rwa [map_sub, map_sub, h0, sub_self, zero_smul, sub_eq_zero] at hk

/-- The part `∂ᵢ a` in `a = a₀ + ∑ i, xᵢ ∂ᵢ a`: the words that begin with the letter, with that
letter removed. -/
def leftDeriv (k : Fin n) : Ass K (Fin n) →ₗ[K] Ass K (Fin n) :=
  Ass.mkLinear fun e =>
    ((FreeAlgebra.basisFreeMonoid K (Fin n)).constr K fun w =>
      if (FreeMonoid.toList w).head? = some k
      then FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList (FreeMonoid.toList w).tail)
      else 0) ∘ₗ GradedCompletion.component (FreeAlgebra.gradedPart K (Fin n)) (e + 1)

/-- The first-letter derivative in coefficients. -/
theorem coeff_leftDeriv (k : Fin n) (a : Ass K (Fin n)) (w : List (Fin n)) :
    Ass.coeff w (leftDeriv k a) = Ass.coeff (k :: w) a := by
  classical
  have hR : ((FreeAlgebra.basisFreeMonoid K (Fin n)).coord (FreeMonoid.ofList w)).comp
      ((FreeAlgebra.basisFreeMonoid K (Fin n)).constr K fun v =>
        if (FreeMonoid.toList v).head? = some k
        then FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList (FreeMonoid.toList v).tail)
        else 0) =
      (FreeAlgebra.basisFreeMonoid K (Fin n)).coord (FreeMonoid.ofList (k :: w)) := by
    refine (FreeAlgebra.basisFreeMonoid K (Fin n)).ext fun v => ?_
    simp only [LinearMap.comp_apply, Module.Basis.constr_basis, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    rcases hv : FreeMonoid.toList v with - | ⟨j, l⟩
    · have h : v ≠ FreeMonoid.ofList (k :: w) := fun e => by simp [e] at hv
      rw [if_neg (by simp), map_zero, Finsupp.zero_apply, if_neg h]
    · have hv' : v = FreeMonoid.ofList (j :: l) := congrArg FreeMonoid.ofList hv
      simp only [List.head?_cons, List.tail_cons, Option.some.injEq, hv',
        FreeMonoid.ofList.injective.eq_iff, List.cons.injEq]
      by_cases hj : j = k
      · simp [hj, Finsupp.single_apply, FreeMonoid.ofList.injective.eq_iff]
      · simp [hj]
  rw [Ass.coeff_eq_repr_component, leftDeriv, Ass.component_mkLinear,
    FreeAlgebra.repr_homogeneousComponent,
    if_pos (show (FreeMonoid.ofList w).length = w.length from rfl), Ass.coeff_eq_repr_component,
    List.length_cons]
  exact LinearMap.congr_fun hR _

/-- On a Lie series the first-letter derivative is the antipode of the last-letter one. -/
theorem leftDeriv_eq_antipode {a : Ass K (Fin n)} (ha : a ∈ lie K (Fin n)) (k : Fin n) :
    leftDeriv k a = Ass.antipode (Ass.partialDeriv k a) := by
  refine Ass.ext fun w => ?_
  have h := congrArg (Ass.coeff (k :: w)) (Ass.antipode_of_mem_lie ha)
  rw [Ass.coeff_antipode, map_neg, List.reverse_cons, List.length_cons, pow_succ] at h
  rw [coeff_leftDeriv, Ass.coeff_antipode, Ass.coeff_partialDeriv]
  linear_combination h

/-- The class of a sum of a sequence of series, degree by degree. -/
theorem cyclicClass_sum_apply [DecidableEq X] (s : ℕ → Ass K X) (c : Cycle X) :
    Ass.cyclicClass (Ass.sum s) c = ∑ m ∈ range (c.length + 1), Ass.cyclicClass (s m) c := by
  simp only [Ass.cyclicClass_apply, Ass.coeff_sum]
  rw [sum_comm' (t' := range (c.length + 1)) (s' := fun _ => c.lists.toFinset)]
  intro w m
  rw [Multiset.mem_toFinset, Cycle.mem_lists_iff_coe_eq]
  constructor
  · rintro ⟨h, hm⟩
    exact ⟨h, by rwa [← h, Cycle.length_coe]⟩
  · rintro ⟨h, hm⟩
    exact ⟨h, by rwa [← h, Cycle.length_coe] at hm⟩

/-- Iterated derivations of a product have a class that does not depend on the order. -/
theorem cyclicClass_tupleDer_pow_mul_comm (u : Fin n → Ass K (Fin n)) (m : ℕ) :
    ∀ f g : Ass K (Fin n), Ass.cyclicClass ((tupleDer u ^ m) (f * g)) =
      Ass.cyclicClass ((tupleDer u ^ m) (g * f)) := by
  induction m with
  | zero => exact fun f g => Ass.cyclicClass_mul_comm f g
  | succ m ih =>
    intro f g
    rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, tupleDer_mul, tupleDer_mul,
      map_add, map_add, map_add, map_add, ih f, ih (tupleDer u f), add_comm]

/-- A tangential derivation is a tuple of Lie series. -/
theorem mem_tangentialDerivations_iff {u : Fin n → Ass K (Fin n)} :
    u ∈ tangentialDerivations K n ↔ ∀ i, u i ∈ lie K (Fin n) := by
  simp [tangentialDerivations, Submodule.mem_iInf]

variable [CharZero K]

/-- The Jacobian built from first letters. -/
def leftJacobian (u : Fin n → Ass K (Fin n)) : CyclicSeries K (Fin n) :=
  Ass.cyclicClass (Ass.sum fun m => ((m + 1).factorial : K)⁻¹ •
    (tupleDer u ^ m) (∑ k, Ass.gen k * leftDeriv k (u k)))

/-- The first-letter Jacobian of `exp u` has the form `|∑ i, h(xᵢ) - h(log (e^{x₁} ⋯ e^{xₙ}))|`
for a power series `h`. -/
def HasLeftDufloFunction (u : Fin n → Ass K (Fin n)) : Prop :=
  ∃ h : PowerSeries K, leftJacobian u = Ass.cyclicClass
    ((∑ i, Ass.evalSeries h (Ass.gen i)) - Ass.evalSeries h (bchList n))

/-- The Jacobian is the class of the series of the last-letter Jacobian. -/
theorem jacobian_eq_cyclicClass_jacRep (u : Fin n → Ass K (Fin n)) :
    jacobian u = Ass.cyclicClass (jacRep u) := by
  rw [jacobian, jacRep, divRep_apply]

/-- The series of the last-letter Jacobian has no constant term. -/
theorem coeff_nil_jacRep (u : Fin n → Ass K (Fin n)) : Ass.coeff [] (jacRep u) = 0 := by
  rw [jacRep, Ass.coeff_sum]
  simp [divRep_apply, Ass.coeff_mul, Ass.coeff_gen]

/-- **For Lie series the first-letter Jacobian is minus the antipode of the last-letter one.** -/
theorem leftJacobian_eq_neg_cyclicClass_antipode {u : Fin n → Ass K (Fin n)}
    (hu : ∀ k, u k ∈ lie K (Fin n)) :
    leftJacobian u = -Ass.cyclicClass (Ass.antipode (jacRep u)) := by
  have hD : ∑ k, Ass.gen k * leftDeriv k (u k) =
      -Ass.antipode (∑ k, Ass.partialDeriv k (u k) * Ass.gen k) := by
    have hneg : ∀ a b : Ass K (Fin n), -a * b = -(a * b) := fun a b => neg_mul a b
    simp [Ass.antipode_mul, Ass.antipode_gen, leftDeriv_eq_antipode (hu _), hneg]
  rw [leftJacobian, jacRep, Ass.antipode_sum]
  ext c
  rw [Pi.neg_apply, cyclicClass_sum_apply, cyclicClass_sum_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [hD, map_neg, ← antipode_tupleDer_pow hu, divRep_apply]
  simp only [map_neg, map_smul, Pi.neg_apply, Pi.smul_apply, Ass.cyclicClass_antipode_apply,
    map_sum, Finset.sum_apply, cyclicClass_tupleDer_pow_mul_comm u m (Ass.partialDeriv _ _)]
  simp

/-- **The comparison of the Jacobians**: a representative of the last-letter Jacobian of Lie series
gives the first-letter one. -/
theorem leftJacobian_eq_of_jac_eq {u : Fin n → Ass K (Fin n)} (hu : ∀ k, u k ∈ lie K (Fin n))
    {f : Ass K (Fin n)} (h : jac u = tr.mk f) (h0 : Ass.coeff [] f = 0) :
    leftJacobian u = -Ass.cyclicClass (Ass.antipode f) := by
  have e := cyclicClass_eq_of_mk_eq ((jac_eq_mk_jacRep u).symm.trans h)
    ((coeff_nil_jacRep u).trans h0.symm)
  rw [leftJacobian_eq_neg_cyclicClass_antipode hu]
  ext c
  simp only [Pi.neg_apply, Ass.cyclicClass_antipode_apply, e]

end GoldmanTuraev

end
