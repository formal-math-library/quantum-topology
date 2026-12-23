import Canon.Lemmas.KashiwaraVergne.GroupLike
import Canon.Lemmas.KashiwaraVergne.LowDegree

/-!
# Drinfeld associators: from chord diagrams to tangential automorphisms

`Associator.IsDrinfeldAssociator μ Ψ` states the pentagon relation in the algebra of horizontal
chord diagrams on four strands and the hexagon relation for two free variables `A`, `B` and
`C = -A - B`; `KV.IsDrinfeldAssociator Φ` states the pentagon and the two hexagon equations of
Alekseev and Torossian between operators on noncommutative formal series, with the hexagon
parameter `1`. This file proves that for `μ ≠ 0` the series `Φ(A, B) = Ψ(μ⁻¹ B, μ⁻¹ A)` is a
Drinfeld associator in the second sense when `Ψ` is one in the first sense.

The steps:

* values `Associator.eval Φ a b` in an arbitrary algebra: the product formula
  `Φ(a + a', b + b') = Φ(a, b) Φ(a', b')` for a group-like series and commuting pairs
  (`KV.eval_add_add`), the exponential series of a sum of commuting elements, and the values
  `Φ(z, 0) = Φ(0, z) = 1` of a group-like series without term of degree one;
* the hexagon relation with `C = -A - B` gives, for elements `A`, `B`, `T` whose sum commutes
  with `A` and `B`, the relation
  `exp(μ (T + B) / 2) = Ψ(T, A) exp(μ T / 2) Ψ(B, T) exp(μ B / 2) Ψ(A, B)` (`KV.eval_hexagon`);
* a series of operators on formal series whose coefficient of degree `d` raises degrees by `d`
  has a sum (`KV.Ass.opSum`), multiplicative on such series; the sum of `Φ(a, b)` is
  `KV.Ass.opEval Φ ![a, b]` and the sum of an exponential series is a tangential automorphism;
* the chord `u_ij` acts on series by a multiple of the tangential derivation of `t^{i,j}`
  (`KV.chordRep`);
* the series `Ψ(c B, c A)`, formed with `KV.Ass.subst`, in terms of the homogeneous components
  of `Ψ`.

## Main results

* `KV.pentagonDefect_subst_swap_smul`, `KV.hexagonDefect_subst_swap_smul`: the pentagon and
  hexagon equations of `KV.IsDrinfeldAssociator` for `Ψ(μ⁻¹ B, μ⁻¹ A)`.
* `KV.isDrinfeldAssociator_subst_swap_smul`: the series `Ψ(μ⁻¹ B, μ⁻¹ A)` is a Drinfeld
  associator in the sense of `KV.IsDrinfeldAssociator`.
-/

open GradedCompletion (degreeGE)
open FreeAlgebra (gradedPart)

namespace KV

/-! ### Values of a series in an algebra -/

section Eval

open Associator (eval expSeries freeComul)
open TensorProduct

variable {K : Type*} [Field K] {S : Type*} [Ring S] [Algebra K S]

/-- The coefficient of degree `d` of the value `Φ(a, b)`. -/
theorem coeff_eval (Φ : Ass K (Fin 2)) (a b : S) (d : ℕ) :
    PowerSeries.coeff d (eval Φ a b) = FreeAlgebra.lift K ![a, b]
      (GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) d Φ) := by
  rw [eval, PowerSeries.coeff_map]
  rfl

/-- An algebra map sends the value `Φ(a, b)` to the value of `Φ` at the images of `a`, `b`. -/
theorem map_eval {S' : Type*} [Ring S'] [Algebra K S'] (f : S →ₐ[K] S') (Φ : Ass K (Fin 2))
    (a b : S) : PowerSeries.map f.toRingHom (eval Φ a b) = eval Φ (f a) (f b) := by
  ext d
  rw [PowerSeries.coeff_map, coeff_eval, coeff_eval]
  have h : f.comp (FreeAlgebra.lift K ![a, b]) = FreeAlgebra.lift K ![f a, f b] := by
    apply FreeAlgebra.hom_ext
    funext x
    fin_cases x <;> simp
  exact AlgHom.congr_fun h _

/-- The value of a noncommutative polynomial at elements that commute with `s` commutes with
`s`. -/
theorem commute_lift_of_forall {X : Type*} {f : X → S} {s : S} (h : ∀ x, Commute (f x) s)
    (P : FreeAlgebra K X) : Commute (FreeAlgebra.lift K f P) s := by
  induction P using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Algebra.commute_algebraMap_left r s
  | grade1 x =>
    rw [FreeAlgebra.lift_ι_apply]
    exact h x
  | mul a b ha hb =>
    rw [map_mul]
    exact ha.mul_left hb
  | add a b ha hb =>
    rw [map_add]
    exact ha.add_left hb

/-- The product formula for a group-like series: if `a'` and `b'` commute with `a` and `b`,
then `Φ(a + a', b + b') = Φ(a, b) Φ(a', b')`. -/
theorem eval_add_add {Φ : Ass K (Fin 2)} (hΦ : Associator.IsGroupLike Φ) {a b a' b' : S}
    (haa : Commute a a') (hab : Commute a b') (hba : Commute b a') (hbb : Commute b b') :
    eval Φ (a + a') (b + b') = eval Φ a b * eval Φ a' b' := by
  have hc : ∀ P Q, Commute (FreeAlgebra.lift K ![a, b] P) (FreeAlgebra.lift K ![a', b'] Q) := by
    intro P Q
    refine commute_lift_of_forall (fun x => ?_) P
    refine (commute_lift_of_forall (fun y => ?_) Q).symm
    fin_cases x <;> fin_cases y <;> simp [haa.symm, hab.symm, hba.symm, hbb.symm]
  have key : FreeAlgebra.lift K ![a + a', b + b'] =
      (Algebra.TensorProduct.lift (FreeAlgebra.lift K ![a, b]) (FreeAlgebra.lift K ![a', b'])
        hc).comp (freeComul K (Fin 2)) := by
    apply FreeAlgebra.hom_ext
    funext x
    fin_cases x <;> simp [freeComul]
  ext d
  rw [PowerSeries.coeff_mul, coeff_eval, key, AlgHom.comp_apply, hΦ.comul_component d, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Algebra.TensorProduct.lift_tmul, coeff_eval, coeff_eval]

/-! ### Exponential series -/

section ExpSeries

variable [Algebra ℚ K]

/-- The coefficient of degree `n` of `exp(c a T)`. -/
theorem coeff_expSeries (c : K) (a : S) (n : ℕ) :
    PowerSeries.coeff n (expSeries c a) =
      (algebraMap ℚ K (n.factorial : ℚ)⁻¹ * c ^ n) • a ^ n := by
  rw [expSeries, PowerSeries.coeff_mk]

/-- `exp(c (x + y) T) = exp(c x T) exp(c y T)` for commuting `x` and `y`. -/
theorem expSeries_add_of_commute (c : K) {x y : S} (h : Commute x y) :
    expSeries c (x + y) = expSeries c x * expSeries c y := by
  ext n
  rw [PowerSeries.coeff_mul, coeff_expSeries, h.add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hn : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  subst hn
  have hq : p.1 + p.2 - p.1 = p.2 := by omega
  have h1 : (((p.1 + p.2).factorial : ℚ)⁻¹) * ((p.1 + p.2).choose p.1 : ℚ) =
      ((p.1.factorial : ℚ)⁻¹) * ((p.2.factorial : ℚ)⁻¹) := by
    have := inv_factorial_mul_choose_cast (K := ℚ) (k := p.1 + p.2) (m := p.1) (by omega)
    rwa [hq] at this
  have h2 : algebraMap ℚ K (((p.1 + p.2).factorial : ℚ)⁻¹) * ((p.1 + p.2).choose p.1 : K) =
      algebraMap ℚ K ((p.1.factorial : ℚ)⁻¹) * algebraMap ℚ K ((p.2.factorial : ℚ)⁻¹) := by
    rw [← map_mul, ← h1, map_mul, map_natCast]
  rw [coeff_expSeries, coeff_expSeries, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul K,
    smul_smul]
  congr 1
  rw [pow_add]
  linear_combination (c ^ p.1 * c ^ p.2) * h2

/-- `exp(c 0 T) = 1`. -/
theorem expSeries_zero (c : K) : expSeries c (0 : S) = 1 := by
  ext n
  rw [coeff_expSeries, PowerSeries.coeff_one]
  split_ifs with h
  · subst h
    simp
  · rw [zero_pow h, smul_zero]

/-- `exp(-c x T) exp(c x T) = 1`. -/
theorem expSeries_neg_mul_expSeries (c : K) (x : S) :
    expSeries c (-x) * expSeries c x = 1 := by
  rw [← expSeries_add_of_commute c (Commute.neg_left (Commute.refl x)), neg_add_cancel,
    expSeries_zero]

/-- `exp(c (r a) T) = exp(c r a T)`. -/
theorem expSeries_smul (c r : K) (a : S) : expSeries c (r • a) = expSeries (c * r) a := by
  ext n
  rw [coeff_expSeries, coeff_expSeries, smul_pow, smul_smul, mul_pow, mul_assoc]

/-- An algebra map sends `exp(c a T)` to the exponential series of the image of `a`. -/
theorem map_expSeries {S' : Type*} [Ring S'] [Algebra K S'] (f : S →ₐ[K] S') (c : K) (a : S) :
    PowerSeries.map f.toRingHom (expSeries c a) = expSeries c (f a) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_expSeries, coeff_expSeries]
  simp

end ExpSeries

/-! ### Group-like series without term of degree one -/

section Letter

/-- The shuffles of a power of a letter with that letter. -/
theorem shuffles_replicate_singleton {X : Type*} (y : X) (d : ℕ) :
    shuffles (List.replicate d y) [y] = List.replicate (d + 1) (List.replicate (d + 1) y) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ, shuffles_cons_cons, ih, shuffles_nil_right, List.map_replicate,
      List.map_singleton, ← List.replicate_succ, ← List.replicate_succ, ← List.replicate_succ]
    exact (List.replicate_succ' ..).symm

/-- A group-like series without the letter `y` in degree one has no power of `y` in positive
degree. -/
theorem Ass.IsGroupLike.coeff_replicate_succ [CharZero K] {X : Type*} {Φ : Ass K X}
    (h : Ass.IsGroupLike Φ) {y : X} (hy : Ass.coeff [y] Φ = 0) (d : ℕ) :
    Ass.coeff (List.replicate (d + 1) y) Φ = 0 := by
  have h1 := h.2 (List.replicate d y) [y]
  rw [hy, mul_zero, shuffles_replicate_singleton, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul] at h1
  have h2 : ((d + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  exact (mul_eq_zero.mp h1.symm).resolve_left h2

/-- The value of a word at a family of elements: the product of the values of its letters. -/
theorem lift_basisFreeMonoid {X : Type*} (N : X → S) (w : FreeMonoid X) :
    FreeAlgebra.lift K N (FreeAlgebra.basisFreeMonoid K X w) = (w.toList.map N).prod := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp [FreeAlgebra.basisFreeMonoid_apply]
  | of_mul x w ih =>
    rw [← FreeAlgebra.basisFreeMonoid_mul, map_mul, ih, FreeAlgebra.basisFreeMonoid_apply K X
      (FreeMonoid.of x), FreeMonoid.lift_eval_of, FreeAlgebra.lift_ι_apply]
    simp

/-- If a family vanishes outside the letter `y`, the value at it of the term of degree `d` of a
series in which `y ^ d` does not occur is zero. -/
theorem lift_component_eq_zero {X : Type*} {N : X → S} {y : X} (hN : ∀ x, x ≠ y → N x = 0)
    {d : ℕ} {Φ : Ass K X} (h : Ass.coeff (List.replicate d y) Φ = 0) :
    FreeAlgebra.lift K N (GradedCompletion.component (FreeAlgebra.gradedPart K X) d Φ) = 0 := by
  classical
  set P := GradedCompletion.component (FreeAlgebra.gradedPart K X) d Φ with hP
  have hmem : P ∈ FreeAlgebra.gradedPart K X d := Ass.component_mem d Φ
  rw [← (FreeAlgebra.basisFreeMonoid K X).linearCombination_repr P, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [map_smul, lift_basisFreeMonoid]
  by_cases hw : w.length = d
  · by_cases hr : w.toList = List.replicate d y
    · have hc : (FreeAlgebra.basisFreeMonoid K X).repr P w = 0 := by
        rw [Ass.coeff_eq_repr_component, List.length_replicate, ← hr] at h
        exact h
      rw [hc, zero_smul]
    · rw [List.eq_replicate_iff] at hr
      push Not at hr
      obtain ⟨x, hx, hxy⟩ := hr hw
      rw [List.prod_eq_zero, smul_zero]
      exact List.mem_map.mpr ⟨x, hx, hN x hxy⟩
  · rw [FreeAlgebra.repr_eq_zero_of_mem_gradedPart hmem hw, zero_smul]

/-- A group-like series without terms of degree one takes the value `1` at `(z, 0)`. -/
theorem eval_left_zero [CharZero K] {Φ : Ass K (Fin 2)} (h : Ass.IsGroupLike Φ)
    (h0 : Ass.coeff [0] Φ = 0) (z : S) : eval Φ z 0 = 1 := by
  ext d
  rw [coeff_eval, PowerSeries.coeff_one]
  split_ifs with hd
  · subst hd
    rw [((Ass.isGroupLike_iff_comul Φ).mp h).component_zero, map_one]
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    refine lift_component_eq_zero (y := 0) (fun x hx => ?_) (h.coeff_replicate_succ h0 e)
    fin_cases x
    · exact absurd rfl hx
    · rfl

/-- A group-like series without terms of degree one takes the value `1` at `(0, z)`. -/
theorem eval_zero_right [CharZero K] {Φ : Ass K (Fin 2)} (h : Ass.IsGroupLike Φ)
    (h1 : Ass.coeff [1] Φ = 0) (z : S) : eval Φ 0 z = 1 := by
  ext d
  rw [coeff_eval, PowerSeries.coeff_one]
  split_ifs with hd
  · subst hd
    rw [((Ass.isGroupLike_iff_comul Φ).mp h).component_zero, map_one]
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    refine lift_component_eq_zero (y := 1) (fun x hx => ?_) (h.coeff_replicate_succ h1 e)
    fin_cases x
    · rfl
    · exact absurd rfl hx

end Letter

/-! ### The hexagon relation for elements with a central sum -/

section Hexagon

/-- Two power series commute when their coefficients commute. -/
theorem commute_of_coeff {P Q : PowerSeries S}
    (h : ∀ i j, Commute (PowerSeries.coeff i P) (PowerSeries.coeff j Q)) : Commute P Q := by
  refine PowerSeries.ext fun d => ?_
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun p _ => (h p.2 p.1).eq

variable [Algebra ℚ K]

/-- `exp(c z T)` commutes with `Φ(a, b)` when `z` commutes with `a` and `b`. -/
theorem commute_expSeries_eval (c : K) {z a b : S} (ha : Commute z a) (hb : Commute z b)
    (Φ : Ass K (Fin 2)) : Commute (expSeries c z) (eval Φ a b) := by
  refine commute_of_coeff fun i j => ?_
  rw [coeff_expSeries, coeff_eval]
  refine Commute.smul_left (Commute.pow_left (Commute.symm ?_) i) _
  refine commute_lift_of_forall (fun x => ?_) _
  fin_cases x
  · exact ha.symm
  · exact hb.symm

/-- The hexagon relation of a Drinfeld associator `Ψ` with parameter `μ`, written for three
elements `A`, `B`, `T` of an algebra whose sum commutes with `A` and `B`, as it holds for the
infinitesimal braids `t^{1,2}`, `t^{2,3}`, `t^{1,3}`:
`exp(μ (T + B) / 2) = Ψ(T, A) exp(μ T / 2) Ψ(B, T) exp(μ B / 2) Ψ(A, B)`. -/
theorem eval_hexagon {μ : K} {Ψ : Ass K (Fin 2)}
    (h : Associator.IsDrinfeldAssociator μ Ψ) (h0 : ∀ z : S, eval Ψ z 0 = 1)
    (h1 : ∀ z : S, eval Ψ 0 z = 1) {A B T : S} (hA : Commute (A + B + T) A)
    (hB : Commute (A + B + T) B) :
    expSeries ((2⁻¹ : ℚ) • μ) (T + B) =
      eval Ψ T A * expSeries ((2⁻¹ : ℚ) • μ) T * eval Ψ B T * expSeries ((2⁻¹ : ℚ) • μ) B *
        eval Ψ A B := by
  have hG := h.groupLike
  set ν : K := (2⁻¹ : ℚ) • μ with hν
  set c : S := A + B + T with hc
  set C : S := -A - B with hC
  have hT : T = C + c := by rw [hC, hc]; abel
  have hcC : Commute c C := (hA.neg_right).sub_right hB
  -- the hexagon relation of `Ψ` at `A`, `B`, `C`
  have H := congrArg (PowerSeries.map (FreeAlgebra.lift K ![A, B]).toRingHom) h.hexagon
  simp only [map_mul, map_one, map_eval, map_expSeries, map_sub, map_neg,
    FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at H
  -- the shifts by the central element
  have e1 : eval Ψ T A = eval Ψ C A := by
    have := eval_add_add hG (a := C) (b := A) (a' := c) (b' := 0) hcC.symm (Commute.zero_right C)
      hA.symm (Commute.zero_right A)
    rw [add_zero, ← hT, h0, mul_one] at this
    exact this
  have e2 : eval Ψ B T = eval Ψ B C := by
    have := eval_add_add hG (a := B) (b := C) (a' := 0) (b' := c) (Commute.zero_right B)
      hB.symm (Commute.zero_right C) hcC.symm
    rw [add_zero, ← hT, h1, mul_one] at this
    exact this
  have e3 : expSeries ν T = expSeries ν c * expSeries ν C := by
    rw [hT, add_comm, expSeries_add_of_commute ν hcC]
  have e4 : expSeries ν (T + B) = expSeries ν c * expSeries ν (-A) := by
    rw [← expSeries_add_of_commute ν hA.neg_right]
    congr 1
    rw [hc]
    abel
  have e5 : Commute (expSeries ν c) (eval Ψ C A) := commute_expSeries_eval ν hcC hA Ψ
  have X : eval Ψ C A * expSeries ν C * eval Ψ B C * expSeries ν B * eval Ψ A B =
      expSeries ν (-A) := by
    calc eval Ψ C A * expSeries ν C * eval Ψ B C * expSeries ν B * eval Ψ A B
        = expSeries ν (-A) * (expSeries ν A * eval Ψ C A * expSeries ν C * eval Ψ B C *
            expSeries ν B * eval Ψ A B) := by
          simp only [← mul_assoc, expSeries_neg_mul_expSeries, one_mul]
      _ = expSeries ν (-A) := by rw [H, mul_one]
  rw [e1, e2, e3, e4, ← X]
  simp only [← mul_assoc]
  rw [e5.eq]

end Hexagon

end Eval

/-! ### Sums of graded series of operators -/

namespace Ass

variable {K : Type*} [Field K] {X : Type*}

/-- The sum of a series of operators on noncommutative formal series: the operator
`f ↦ ∑ d, P_d f`, where `P_d` is the coefficient of degree `d`. It is meant for series whose
coefficient of degree `d` raises degrees by `d`. -/
noncomputable def opSum (P : PowerSeries (Module.End K (Ass K X))) : Module.End K (Ass K X) :=
  Ass.sum ∘ₗ LinearMap.pi fun d => PowerSeries.coeff d P

/-- The sum of a series of operators, applied to a series. -/
theorem opSum_apply (P : PowerSeries (Module.End K (Ass K X))) (f : Ass K X) :
    opSum P f = Ass.sum fun d => PowerSeries.coeff d P f :=
  rfl

/-- A series of operators on noncommutative formal series is graded when its coefficient of
degree `d` raises degrees by `d`, for every `d`. -/
def IsGradedSeries (P : PowerSeries (Module.End K (Ass K X))) : Prop :=
  ∀ d, RaisesDegreeBy d (PowerSeries.coeff d P)

/-- Every series starts in degree `0`. -/
theorem mem_degreeGE_zero (f : Ass K X) : f ∈ degreeGE (gradedPart K X) 0 := by
  rw [mem_degreeGE_iff]
  intro d hd
  omega

/-- Up to terms of degree at least `N`, the sum of a graded series of operators is the sum of
its first `N` coefficients. -/
theorem opSum_sub_sum_mem_degreeGE {P : PowerSeries (Module.End K (Ass K X))}
    (hP : IsGradedSeries P) (f : Ass K X) (N : ℕ) :
    opSum P f - ∑ d ∈ Finset.range N, PowerSeries.coeff d P f ∈ degreeGE (gradedPart K X) N := by
  rw [opSum_apply]
  refine sum_sub_partial_mem_degreeGE (fun d => ?_) N
  have h := hP d 0 f (mem_degreeGE_zero f)
  rwa [zero_add] at h

/-- The product of two graded series of operators is graded. -/
theorem IsGradedSeries.mul {P Q : PowerSeries (Module.End K (Ass K X))}
    (hP : IsGradedSeries P) (hQ : IsGradedSeries Q) : IsGradedSeries (P * Q) := by
  intro d m f hf
  rw [PowerSeries.coeff_mul, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun p hp => ?_
  have h := (hP p.1).mul (hQ p.2) m f hf
  rwa [Finset.mem_antidiagonal.mp hp] at h

/-- The sum of a product of two graded series of operators is the composite of their sums. -/
theorem opSum_mul {P Q : PowerSeries (Module.End K (Ass K X))}
    (hP : IsGradedSeries P) (hQ : IsGradedSeries Q) : opSum (P * Q) = opSum P * opSum Q := by
  refine LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply]
  apply eq_of_forall_sub_mem_degreeGE
  intro N
  let F : ℕ → ℕ → Ass K X := fun p q => PowerSeries.coeff p P (PowerSeries.coeff q Q f)
  have hF : ∀ p q, N ≤ p + q → F p q ∈ degreeGE (gradedPart K X) N := by
    intro p q hpq
    have h := hP p _ _ (hQ q 0 f (mem_degreeGE_zero f))
    exact degreeGE_antitone (by omega) h
  have h1 := opSum_sub_sum_mem_degreeGE (hP.mul hQ) f N
  have h2 := opSum_sub_sum_mem_degreeGE hQ f N
  have h3 := opSum_sub_sum_mem_degreeGE hP (opSum Q f) N
  have h4 : ∑ p ∈ Finset.range N, PowerSeries.coeff p P (opSum Q f) -
      ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N, F p q ∈ degreeGE (gradedPart K X) N := by
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [← map_sum, ← map_sub]
    have h := hP p N _ h2
    exact degreeGE_antitone (by omega) h
  have h5 : ∑ d ∈ Finset.range N, PowerSeries.coeff d (P * Q) f =
      ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1), F m (k - m) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerSeries.coeff_mul, LinearMap.sum_apply,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rfl
  have h7 := sum_range_sum_range_sub_sum_diag_mem (degreeGE (gradedPart K X) N) F N hF
  rw [h5] at h1
  have e : opSum (P * Q) f - opSum P (opSum Q f) =
      opSum (P * Q) f - ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1), F m (k - m) -
        (opSum P (opSum Q f) - ∑ p ∈ Finset.range N, PowerSeries.coeff p P (opSum Q f)) -
        (∑ p ∈ Finset.range N, PowerSeries.coeff p P (opSum Q f) -
          ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N, F p q) -
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j -
          ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1), F m (k - m)) := by
    abel
  rw [e]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ h1 h3) h4) h7

/-- The powers of an operator that raises degrees. -/
theorem RaisesDegree.pow {T : Module.End K (Ass K X)} (h : RaisesDegree T) (n : ℕ) :
    RaisesDegreeBy n (T ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact raisesDegreeBy_one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul (raisesDegreeBy_one_iff_raisesDegree.mpr h)

/-- The series `Φ(a, b)` of operators is graded when `a` and `b` raise degrees. -/
theorem isGradedSeries_eval {a b : Module.End K (Ass K X)} (ha : RaisesDegree a)
    (hb : RaisesDegree b) (Φ : Ass K (Fin 2)) : IsGradedSeries (Associator.eval Φ a b) := by
  intro d m f hf
  have e : PowerSeries.coeff d (Associator.eval Φ a b) = FreeAlgebra.lift K ![a, b]
      (GradedCompletion.component (gradedPart K (Fin 2)) d Φ) := coeff_eval Φ a b d
  rw [e]
  refine lift_apply_mem_degreeGE (fun y => ?_) (Ass.component_mem d Φ) hf
  fin_cases y
  · exact ha
  · exact hb

/-- The sum of the series `Φ(a, b)` of operators is the value of `Φ` at `a` and `b`. -/
theorem opSum_eval (Φ : Ass K (Fin 2)) {a b : Module.End K (Ass K X)} (ha : RaisesDegree a)
    (hb : RaisesDegree b) : opSum (Associator.eval Φ a b) = opEval Φ ![a, b] := by
  refine LinearMap.ext fun f => (opEval_apply (fun y => ?_) Φ f).symm
  fin_cases y
  · exact ha
  · exact hb

variable [Algebra ℚ K]

/-- The exponential series of an operator that raises degrees is graded. -/
theorem isGradedSeries_expSeries (c : K) {a : Module.End K (Ass K X)} (ha : RaisesDegree a) :
    IsGradedSeries (Associator.expSeries c a) := by
  intro d
  have e : PowerSeries.coeff d (Associator.expSeries c a) =
      (algebraMap ℚ K (d.factorial : ℚ)⁻¹ * c ^ d) • a ^ d := coeff_expSeries c a d
  rw [e]
  exact (ha.pow d).smul _

/-- The sum of the exponential series of `c` times a tangential derivation is the tangential
automorphism of `c` times its tuple. -/
theorem opSum_expSeries_tupleDer {n : ℕ} (c : K) (u : Fin n → Ass K (Fin n)) :
    opSum (Associator.expSeries c (tupleDer u)) = tanExp (c • u) := by
  refine LinearMap.ext fun f => ?_
  rw [opSum_apply]
  change _ = Ass.sum fun k => (k.factorial : K)⁻¹ • (tupleDer (c • u) ^ k) f
  congr 1
  funext k
  have e : PowerSeries.coeff k (Associator.expSeries c (tupleDer u)) =
      (algebraMap ℚ K (k.factorial : ℚ)⁻¹ * c ^ k) • tupleDer u ^ k := coeff_expSeries c _ k
  rw [e, tupleDer_smul, smul_pow, LinearMap.smul_apply, LinearMap.smul_apply, smul_smul]
  congr 1
  rw [map_inv₀, map_natCast]

end Ass

/-! ### The action of the horizontal chord diagrams -/

section ChordRep

open ChordDiagram Ass

variable {K : Type*} [Field K]

/-- The operator attached to a chord on `m` strands, for a scalar `c` and a map `e` of the
strands into `n` strands: `c` times the tangential derivation of the infinitesimal braid of the
images of the two strands of the chord. -/
noncomputable def chordOp (c : K) {m n : ℕ} (e : Fin m → Fin n) (s : Chord m) :
    Module.End K (Ass K (Fin n)) :=
  Sym2.lift ⟨fun i j => c • tupleDer (infBraid K n (e i) (e j)),
    fun i j => congrArg (fun u : Fin n → Ass K (Fin n) => c • tupleDer u)
      (infBraid_comm n (e i) (e j))⟩ s.1

/-- The operator of the chord joining `i` and `j`. -/
theorem chordOp_mk (c : K) {m n : ℕ} (e : Fin m → Fin n) (i j : Fin m) (h : i ≠ j) :
    chordOp c e (Chord.mk i j h) = c • tupleDer (infBraid K n (e i) (e j)) :=
  rfl

/-- The operators of the chords satisfy the horizontal four-term relation. -/
theorem chordOp_fourTerm (c : K) {m n : ℕ} (e : Fin m → Fin n) (he : Function.Injective e)
    (i j l : Fin m) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    chordOp c e (Chord.mk i j hij) * (chordOp c e (Chord.mk i l hil) +
        chordOp c e (Chord.mk j l hjl)) =
      (chordOp c e (Chord.mk i l hil) + chordOp c e (Chord.mk j l hjl)) *
        chordOp c e (Chord.mk i j hij) := by
  rw [chordOp_mk, chordOp_mk, chordOp_mk, ← smul_add, ← tupleDer_add]
  exact (((commute_tupleDer_infBraid_add (K := K) (he.ne hij) (he.ne hil)
    (he.ne hjl)).smul_left c).smul_right c).eq

/-- The operators of two chords without a common strand commute. -/
theorem chordOp_comm (c : K) {m n : ℕ} (e : Fin m → Fin n) (he : Function.Injective e)
    (i j l k : Fin m) (hij : i ≠ j) (hlk : l ≠ k) (h1 : i ≠ l) (h2 : i ≠ k) (h3 : j ≠ l)
    (h4 : j ≠ k) :
    chordOp c e (Chord.mk i j hij) * chordOp c e (Chord.mk l k hlk) =
      chordOp c e (Chord.mk l k hlk) * chordOp c e (Chord.mk i j hij) := by
  rw [chordOp_mk, chordOp_mk]
  exact (((commute_tupleDer_infBraid_of_disjoint (K := K) (he.ne h1) (he.ne h2) (he.ne h3)
    (he.ne h4)).smul_left c).smul_right c).eq

/-- The algebra of horizontal chord diagrams on `m` strands acts on the noncommutative formal
series in `n` variables, for an injective map `e` of the strands: the chord joining `i` and `j`
acts by `c` times the tangential derivation of `t^{e i, e j}`. -/
noncomputable def chordRep (c : K) {m n : ℕ} (e : Fin m → Fin n) (he : Function.Injective e) :
    HorizontalAlgebra K m →ₐ[K] Module.End K (Ass K (Fin n)) :=
  HorizontalAlgebra.lift (chordOp c e) (chordOp_fourTerm c e he)
    (fun i j l k hij hlk h1 h2 h3 h4 => chordOp_comm c e he i j l k hij hlk h1 h2 h3 h4)

/-- The action of the generator `u_ij`. -/
theorem chordRep_chord (c : K) {m n : ℕ} (e : Fin m → Fin n) (he : Function.Injective e)
    (i j : Fin m) (h : i ≠ j) :
    chordRep c e he (HorizontalAlgebra.chord K i j h) =
      c • tupleDer (infBraid K n (e i) (e j)) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply K (FreeAlgebra.lift K (chordOp c e)) _ _).trans
    (FreeAlgebra.lift_ι_apply (chordOp c e) (Chord.mk i j h))

end ChordRep

/-! ### The series `Φ(c B, c A)` -/

section Subst

open Ass Associator

variable {K : Type*} [Field K] {X Y : Type*}

/-- An algebra map of noncommutative polynomials that sends the variables to homogeneous
polynomials of degree one keeps the degree. -/
theorem lift_mem_gradedPart {ℓ : X → FreeAlgebra K Y}
    (hℓ : ∀ x, ℓ x ∈ FreeAlgebra.gradedPart K Y 1) {d : ℕ} {a : FreeAlgebra K X}
    (ha : a ∈ FreeAlgebra.gradedPart K X d) :
    FreeAlgebra.lift K ℓ a ∈ FreeAlgebra.gradedPart K Y d := by
  have key : ∀ d, FreeAlgebra.gradedPart K X d ≤
      Submodule.comap (FreeAlgebra.lift K ℓ).toLinearMap (FreeAlgebra.gradedPart K Y d) := by
    intro d
    induction d with
    | zero =>
      rw [FreeAlgebra.gradedPart, pow_zero, Submodule.one_le]
      show FreeAlgebra.lift K ℓ 1 ∈ FreeAlgebra.gradedPart K Y 0
      rw [map_one]
      exact SetLike.GradedOne.one_mem
    | succ d ih =>
      rw [FreeAlgebra.gradedPart, pow_succ, Submodule.mul_le]
      intro m hm n hn
      show FreeAlgebra.lift K ℓ (m * n) ∈ FreeAlgebra.gradedPart K Y (d + 1)
      rw [map_mul]
      refine SetLike.mul_mem_graded (ih hm) ?_
      have h1 : Submodule.span K (Set.range (FreeAlgebra.ι K)) ≤
          Submodule.comap (FreeAlgebra.lift K ℓ).toLinearMap (FreeAlgebra.gradedPart K Y 1) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        show FreeAlgebra.lift K ℓ (FreeAlgebra.ι K x) ∈ FreeAlgebra.gradedPart K Y 1
        rw [FreeAlgebra.lift_ι_apply]
        exact hℓ x
      exact h1 hn
  exact key d ha

/-- The term of degree `e` of a series in which homogeneous polynomials of degree one are put
for the variables: make the substitution in the term of degree `e`. -/
theorem Ass.component_subst_lift_gen {ℓ : X → FreeAlgebra K Y}
    (hℓ : ∀ x, ℓ x ∈ FreeAlgebra.gradedPart K Y 1) (Φ : Ass K X) (e : ℕ) :
    GradedCompletion.component (FreeAlgebra.gradedPart K Y) e
        (Ass.subst (fun x => FreeAlgebra.lift K (Ass.gen : Y → Ass K Y) (ℓ x)) Φ) =
      FreeAlgebra.lift K ℓ (GradedCompletion.component (FreeAlgebra.gradedPart K X) e Φ) := by
  classical
  have hb : (fun x : X => FreeAlgebra.lift K (Ass.gen : Y → Ass K Y) (ℓ x) -
      algebraMap K (Ass K Y) (Ass.coeff [] (FreeAlgebra.lift K (Ass.gen : Y → Ass K Y) (ℓ x)))) =
      fun x => FreeAlgebra.lift K (Ass.gen : Y → Ass K Y) (ℓ x) := by
    funext x
    have h0 : Ass.coeff [] (FreeAlgebra.lift K (Ass.gen : Y → Ass K Y) (ℓ x)) = 0 := by
      rw [← Ass.component_zero_eq_zero_iff, Ass.component_lift_gen_of_mem (hℓ x),
        if_neg (by decide)]
    rw [h0, map_zero, sub_zero]
  have hφ : FreeAlgebra.lift K (fun x : X => FreeAlgebra.lift K (Ass.gen : Y → Ass K Y) (ℓ x)) =
      (FreeAlgebra.lift K (Ass.gen : Y → Ass K Y)).comp (FreeAlgebra.lift K ℓ) := by
    apply FreeAlgebra.hom_ext
    funext x
    simp
  change GradedCompletion.component _ e (Ass.sum fun d =>
    (FreeAlgebra.lift K fun x : X => FreeAlgebra.lift K (Ass.gen : Y → Ass K Y) (ℓ x) -
      algebraMap K (Ass K Y) (Ass.coeff [] (FreeAlgebra.lift K (Ass.gen : Y → Ass K Y) (ℓ x))))
      (GradedCompletion.component _ d Φ)) = _
  rw [Ass.component_sum, hb, hφ]
  simp only [AlgHom.comp_apply]
  rw [Finset.sum_eq_single e]
  · rw [Ass.component_lift_gen_of_mem (lift_mem_gradedPart hℓ (Ass.component_mem e Φ)),
      if_pos rfl]
  · intro d _ hd
    rw [Ass.component_lift_gen_of_mem (lift_mem_gradedPart hℓ (Ass.component_mem d Φ)),
      if_neg (Ne.symm hd)]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self e)) h

/-- The letters are homogeneous of degree one. -/
theorem ι_mem_gradedPart_one (x : X) : FreeAlgebra.ι K x ∈ FreeAlgebra.gradedPart K X 1 := by
  rw [FreeAlgebra.gradedPart, pow_one]
  exact Submodule.subset_span ⟨x, rfl⟩

/-- The series `Φ(c B, c A)` in terms of polynomials: its term of degree `e` is the term of
degree `e` of `Φ` with `c B` put for `A` and `c A` for `B`. -/
theorem Ass.component_subst_swap_smul (c : K) (Φ : Ass K (Fin 2)) (e : ℕ) :
    GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) e
        (Ass.subst ![c • Ass.gen 1, c • Ass.gen 0] Φ) =
      FreeAlgebra.lift K ![c • FreeAlgebra.ι K (1 : Fin 2), c • FreeAlgebra.ι K (0 : Fin 2)]
        (GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) e Φ) := by
  have hℓ : ∀ x, (![c • FreeAlgebra.ι K (1 : Fin 2), c • FreeAlgebra.ι K (0 : Fin 2)] :
      Fin 2 → FreeAlgebra K (Fin 2)) x ∈ FreeAlgebra.gradedPart K (Fin 2) 1 := by
    intro x
    fin_cases x
    · exact Submodule.smul_mem _ c (ι_mem_gradedPart_one 1)
    · exact Submodule.smul_mem _ c (ι_mem_gradedPart_one 0)
  have hb : (![c • Ass.gen 1, c • Ass.gen 0] : Fin 2 → Ass K (Fin 2)) =
      fun x => FreeAlgebra.lift K (Ass.gen : Fin 2 → Ass K (Fin 2))
        ((![c • FreeAlgebra.ι K (1 : Fin 2), c • FreeAlgebra.ι K (0 : Fin 2)] :
          Fin 2 → FreeAlgebra K (Fin 2)) x) := by
    funext x
    fin_cases x <;> simp
  rw [hb]
  exact Ass.component_subst_lift_gen hℓ Φ e

/-- The value at `a`, `b` of the series `Φ(c B, c A)` is `Φ(c b, c a)`. -/
theorem eval_subst_swap_smul {S : Type*} [Ring S] [Algebra K S] (c : K) (Φ : Ass K (Fin 2))
    (a b : S) :
    eval (Ass.subst ![c • Ass.gen 1, c • Ass.gen 0] Φ) a b = eval Φ (c • b) (c • a) := by
  have h : (FreeAlgebra.lift K ![a, b]).comp (FreeAlgebra.lift K
      ![c • FreeAlgebra.ι K (1 : Fin 2), c • FreeAlgebra.ι K (0 : Fin 2)]) =
      FreeAlgebra.lift K ![c • b, c • a] := by
    apply FreeAlgebra.hom_ext
    funext x
    fin_cases x <;> simp
  ext e
  rw [coeff_eval, coeff_eval, Ass.component_subst_swap_smul, ← h]
  rfl

end Subst

/-! ### The equations of `KV.IsDrinfeldAssociator` -/

section Link

open Ass Associator ChordDiagram

variable {K : Type*} [Field K]

/-- The value at two operators of the series `Φ(c B, c A)` is `Φ(c b, c a)`. -/
theorem Ass.opEval_subst_swap_smul {Z : Type*} (c : K) (Ψ : Ass K (Fin 2))
    (a b : Module.End K (Ass K Z)) :
    Ass.opEval (Ass.subst ![c • Ass.gen 1, c • Ass.gen 0] Ψ) ![a, b] =
      Ass.opEval Ψ ![c • b, c • a] := by
  have hℓ : ∀ P : FreeAlgebra K (Fin 2), FreeAlgebra.lift K ![a, b] (FreeAlgebra.lift K
      ![c • FreeAlgebra.ι K (1 : Fin 2), c • FreeAlgebra.ι K (0 : Fin 2)] P) =
      FreeAlgebra.lift K ![c • b, c • a] P := fun P => by
    rw [← AlgHom.comp_apply]
    congr 1
    apply FreeAlgebra.hom_ext
    funext x
    fin_cases x <;> simp
  unfold Ass.opEval
  congr 1
  funext e
  congr 1
  funext d
  rw [Ass.component_subst_swap_smul, hℓ]

/-- The series `Φ(c B, c A)` is group-like when `Φ` is. -/
theorem isGroupLike_subst_swap_smul (c : K) {Ψ : Ass K (Fin 2)}
    (h : Associator.IsGroupLike Ψ) :
    Associator.IsGroupLike (Ass.subst ![c • Ass.gen 1, c • Ass.gen 0] Ψ : Ass K (Fin 2)) := by
  set ℓ : Fin 2 → FreeAlgebra K (Fin 2) :=
    ![c • FreeAlgebra.ι K (1 : Fin 2), c • FreeAlgebra.ι K (0 : Fin 2)] with hℓ
  have key : (freeComul K (Fin 2)).comp (FreeAlgebra.lift K ℓ) =
      (Algebra.TensorProduct.map (FreeAlgebra.lift K ℓ) (FreeAlgebra.lift K ℓ)).comp
        (freeComul K (Fin 2)) := by
    apply FreeAlgebra.hom_ext
    funext x
    fin_cases x <;>
      simp [freeComul, hℓ, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]
  refine ⟨?_, fun d => ?_⟩
  · rw [Ass.component_subst_swap_smul, h.component_zero, map_one]
  · rw [Ass.component_subst_swap_smul]
    have e := AlgHom.congr_fun key
      (GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) d Ψ)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h.comul_component d, map_sum] at e
    rw [e]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Algebra.TensorProduct.map_tmul, Ass.component_subst_swap_smul,
      Ass.component_subst_swap_smul]

/-- The series `Φ(c B, c A)` satisfies the inversion relation when `Φ` does. -/
theorem subst_swap_mul_subst_swap_smul (c : K) {Ψ : Ass K (Fin 2)}
    (h : eval Ψ (FreeAlgebra.ι K (1 : Fin 2)) (FreeAlgebra.ι K (0 : Fin 2)) *
      eval Ψ (FreeAlgebra.ι K (0 : Fin 2)) (FreeAlgebra.ι K (1 : Fin 2)) = 1) :
    Ass.subst ![Ass.gen 1, Ass.gen 0]
        (Ass.subst ![c • Ass.gen 1, c • Ass.gen 0] Ψ : Ass K (Fin 2)) *
      (Ass.subst ![c • Ass.gen 1, c • Ass.gen 0] Ψ : Ass K (Fin 2)) = 1 := by
  rw [Ass.subst_swap_mul_eq_one_iff, eval_subst_swap_smul, eval_subst_swap_smul]
  have H := congrArg (PowerSeries.map (FreeAlgebra.lift K
    ![c • FreeAlgebra.ι K (1 : Fin 2), c • FreeAlgebra.ι K (0 : Fin 2)]).toRingHom) h
  rw [map_mul, map_one, map_eval, map_eval] at H
  simpa only [FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using H

/-- A pair of tangential derivations is a family of operators that raise degrees. -/
theorem raisesDegree_pair {n : ℕ} (a b : Fin n → Ass K (Fin n)) (y : Fin 2) :
    RaisesDegree (![tupleDer a, tupleDer b] y) := by
  fin_cases y <;> exact raisesDegree_tupleDer _

/-- A series with constant term `1` that satisfies the pentagon equation has no term of degree
one: in degree one the pentagon equation reads `α t^{1,2} + β t^{3,4} = 0` for the coefficients
`α` of `A` and `β` of `B`. -/
theorem coeff_letter_of_pentagonDefect {Φ : Ass K (Fin 2)} (h0 : Ass.coeff [] Φ = 1)
    (hp : IsDrinfeldAssociator.pentagonDefect Φ = 0) (y : Fin 2) : Ass.coeff [y] Φ = 0 := by
  have hE := fun a b : Fin 4 → Ass K (Fin 4) => hasExpansion_opEval (raisesDegree_pair a b) h0
  have hL := (hE (infBraid K 4 0 2 + infBraid K 4 1 2) (infBraid K 4 2 3)).mul
    (hE (infBraid K 4 0 1) (infBraid K 4 1 2 + infBraid K 4 1 3))
  have hR := ((hE (infBraid K 4 0 1) (infBraid K 4 1 2)).mul
    (hE (infBraid K 4 0 1 + infBraid K 4 0 2) (infBraid K 4 1 3 + infBraid K 4 2 3))).mul
    (hE (infBraid K 4 1 2) (infBraid K 4 2 3))
  have key := fun (x : Fin 4) (w : List (Fin 4)) (hw : w.length < 3) =>
    hL.coeff_eq_of_sub_eq_zero hR hp x hw
  fin_cases y
  · have h1 := key 0 [0, 1] (by simp)
    simp [tupleDer_add, tupleDer_gen, infBraid, coeff_mul_gen, coeff_gen] at h1
    exact h1
  · have h1 := key 3 [3, 2] (by simp)
    simp [tupleDer_add, tupleDer_gen, infBraid, coeff_mul_gen, coeff_gen] at h1
    exact h1

variable [Algebra ℚ K]

/-- The pentagon equation for the series `Ψ(c B, c A)`, for a Drinfeld associator `Ψ` in the
sense of `Associator.IsDrinfeldAssociator`: the image of the pentagon relation of `Ψ` under the
action of the horizontal chord diagrams on four strands on series in four variables, with the
strands in the reverse order. -/
theorem pentagonDefect_subst_swap_smul {μ : K} {Ψ : Ass K (Fin 2)}
    (h : Associator.IsDrinfeldAssociator μ Ψ) (c : K) :
    IsDrinfeldAssociator.pentagonDefect
      (Ass.subst ![c • Ass.gen 1, c • Ass.gen 0] Ψ : Ass K (Fin 2)) = 0 := by
  set ρ : HorizontalAlgebra K 4 →ₐ[K] Module.End K (Ass K (Fin 4)) :=
    chordRep c Fin.rev Fin.rev_injective with hρ
  have e : ∀ a b : HorizontalAlgebra K 4,
      PowerSeries.map ρ.toRingHom (eval Ψ a b) = eval Ψ (ρ a) (ρ b) := fun a b =>
    map_eval (S' := Module.End K (Ass K (Fin 4))) ρ Ψ a b
  have hc : ∀ (i j : Fin 4) (hij : i ≠ j), ρ (HorizontalAlgebra.chord K i j hij) =
      c • tupleDer (infBraid K 4 (Fin.rev i) (Fin.rev j)) := fun i j hij =>
    chordRep_chord c Fin.rev Fin.rev_injective i j hij
  have hr : ∀ u : Fin 4 → Ass K (Fin 4), RaisesDegree (c • tupleDer u) := fun u => by
    rw [← tupleDer_smul]
    exact raisesDegree_tupleDer _
  have hg : ∀ u v : Fin 4 → Ass K (Fin 4),
      IsGradedSeries (eval Ψ (c • tupleDer u) (c • tupleDer v)) := fun u v =>
    isGradedSeries_eval (hr u) (hr v) Ψ
  have r0 : Fin.rev (0 : Fin 4) = 3 := rfl
  have r1 : Fin.rev (1 : Fin 4) = 2 := rfl
  have r2 : Fin.rev (2 : Fin 4) = 1 := rfl
  have r3 : Fin.rev (3 : Fin 4) = 0 := rfl
  have H := congrArg (PowerSeries.map ρ.toRingHom) h.pentagon
  rw [map_mul, map_mul, map_mul, e, e, e, e, e] at H
  simp only [map_add, hc, r0, r1, r2, r3] at H
  rw [infBraid_comm 4 3 2, infBraid_comm 4 2 1, infBraid_comm 4 2 0, infBraid_comm 4 3 1,
    infBraid_comm 4 1 0] at H
  simp only [← smul_add, ← tupleDer_add] at H
  rw [add_comm (infBraid K 4 1 2) (infBraid K 4 0 2),
    add_comm (infBraid K 4 1 3) (infBraid K 4 1 2),
    add_comm (infBraid K 4 2 3) (infBraid K 4 1 3),
    add_comm (infBraid K 4 0 2) (infBraid K 4 0 1)] at H
  have H2 := congrArg Ass.opSum H
  rw [opSum_mul (hg _ _) (hg _ _), opSum_mul ((hg _ _).mul (hg _ _)) (hg _ _),
    opSum_mul (hg _ _) (hg _ _)] at H2
  simp only [fun Φ u v => opSum_eval Φ (hr u) (hr v)] at H2
  unfold IsDrinfeldAssociator.pentagonDefect assocAut
  rw [opEval_subst_swap_smul, opEval_subst_swap_smul, opEval_subst_swap_smul,
    opEval_subst_swap_smul, opEval_subst_swap_smul]
  exact sub_eq_zero.mpr H2

/-- The hexagon equation for the series `Ψ(μ⁻¹ B, μ⁻¹ A)` and three distinct strands, for a
Drinfeld associator `Ψ` with parameter `μ ≠ 0` in the sense of
`Associator.IsDrinfeldAssociator`. -/
theorem hexagonDefect_subst_swap_smul [CharZero K] {μ : K} (hμ : μ ≠ 0) {Ψ : Ass K (Fin 2)}
    (h : Associator.IsDrinfeldAssociator μ Ψ) {n : ℕ} {i j k : Fin n} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    IsDrinfeldAssociator.hexagonDefect
      (Ass.subst ![μ⁻¹ • Ass.gen 1, μ⁻¹ • Ass.gen 0] Ψ : Ass K (Fin 2)) ![i, j, k] = 0 := by
  set c : K := μ⁻¹ with hc
  set Φ : Ass K (Fin 2) := Ass.subst ![c • Ass.gen 1, c • Ass.gen 0] Ψ with hΦ
  have hG : Ass.IsGroupLike Φ :=
    (Ass.isGroupLike_iff_comul Φ).mpr (isGroupLike_subst_swap_smul c h.groupLike)
  have hl := coeff_letter_of_pentagonDefect hG.1 (pentagonDefect_subst_swap_smul h c)
  have hc0 : c ≠ 0 := inv_ne_zero hμ
  -- the values of `Ψ` at `(z, 0)` and at `(0, z)`
  have h0 : ∀ z : Module.End K (Ass K (Fin n)), eval Ψ z 0 = 1 := fun z => by
    have e := eval_subst_swap_smul c Ψ (0 : Module.End K (Ass K (Fin n))) (c⁻¹ • z)
    rw [smul_zero, smul_smul, mul_inv_cancel₀ hc0, one_smul] at e
    rw [← e]
    exact eval_zero_right hG (hl 1) _
  have h1 : ∀ z : Module.End K (Ass K (Fin n)), eval Ψ 0 z = 1 := fun z => by
    have e := eval_subst_swap_smul c Ψ (c⁻¹ • z) (0 : Module.End K (Ass K (Fin n)))
    rw [smul_zero, smul_smul, mul_inv_cancel₀ hc0, one_smul] at e
    rw [← e]
    exact eval_left_zero hG (hl 0) _
  -- the hexagon relation of `Ψ` at the derivations of the infinitesimal braids
  have c1 : Commute (tupleDer (infBraid K n i j))
      (tupleDer (infBraid K n i k) + tupleDer (infBraid K n j k)) := by
    rw [← tupleDer_add]
    exact commute_tupleDer_infBraid_add hij hik hjk
  have c2 : Commute (tupleDer (infBraid K n j k))
      (tupleDer (infBraid K n i j) + tupleDer (infBraid K n i k)) := by
    have := commute_tupleDer_infBraid_add (K := K) hjk hij.symm hik.symm
    rw [infBraid_comm n j i, infBraid_comm n k i, tupleDer_add] at this
    exact this
  have hA : Commute (c • tupleDer (infBraid K n i j) + c • tupleDer (infBraid K n j k) +
      c • tupleDer (infBraid K n i k)) (c • tupleDer (infBraid K n i j)) := by
    rw [← smul_add, ← smul_add]
    refine (Commute.smul_right ?_ c).smul_left c
    have := (Commute.refl (tupleDer (infBraid K n i j))).add_left c1.symm
    rwa [show tupleDer (infBraid K n i j) + (tupleDer (infBraid K n i k) +
      tupleDer (infBraid K n j k)) = tupleDer (infBraid K n i j) + tupleDer (infBraid K n j k) +
      tupleDer (infBraid K n i k) by abel] at this
  have hB : Commute (c • tupleDer (infBraid K n i j) + c • tupleDer (infBraid K n j k) +
      c • tupleDer (infBraid K n i k)) (c • tupleDer (infBraid K n j k)) := by
    rw [← smul_add, ← smul_add]
    refine (Commute.smul_right ?_ c).smul_left c
    have := (Commute.refl (tupleDer (infBraid K n j k))).add_left c2.symm
    rwa [show tupleDer (infBraid K n j k) + (tupleDer (infBraid K n i j) +
      tupleDer (infBraid K n i k)) = tupleDer (infBraid K n i j) + tupleDer (infBraid K n j k) +
      tupleDer (infBraid K n i k) by abel] at this
  have H := eval_hexagon h h0 h1 hA hB
  have hν : (2⁻¹ : ℚ) • μ * c = 1 / 2 := by
    rw [Algebra.smul_def, map_inv₀, map_ofNat, hc, mul_assoc, mul_inv_cancel₀ hμ, mul_one,
      one_div]
  have hr : ∀ u : Fin n → Ass K (Fin n), RaisesDegree (c • tupleDer u) := fun u => by
    rw [← tupleDer_smul]
    exact raisesDegree_tupleDer _
  have hg : ∀ u v : Fin n → Ass K (Fin n),
      IsGradedSeries (eval Ψ (c • tupleDer u) (c • tupleDer v)) := fun u v =>
    isGradedSeries_eval (hr u) (hr v) Ψ
  have hx : ∀ u : Fin n → Ass K (Fin n),
      IsGradedSeries (expSeries ((2⁻¹ : ℚ) • μ) (c • tupleDer u)) := fun u =>
    isGradedSeries_expSeries _ (hr u)
  have hs : ∀ u : Fin n → Ass K (Fin n),
      opSum (expSeries ((2⁻¹ : ℚ) • μ) (c • tupleDer u)) =
        IsDrinfeldAssociator.expHalf u := fun u => by
    rw [expSeries_smul, hν, opSum_expSeries_tupleDer]
    rfl
  rw [← smul_add, ← tupleDer_add] at H
  have H2 := congrArg Ass.opSum H
  rw [opSum_mul ((((hg _ _).mul (hx _)).mul (hg _ _)).mul (hx _)) (hg _ _),
    opSum_mul (((hg _ _).mul (hx _)).mul (hg _ _)) (hx _),
    opSum_mul ((hg _ _).mul (hx _)) (hg _ _), opSum_mul (hg _ _) (hx _)] at H2
  simp only [fun Φ u v => opSum_eval Φ (hr u) (hr v), hs] at H2
  show IsDrinfeldAssociator.expHalf (infBraid K n i k + infBraid K n j k) -
    assocAut Φ j i k * IsDrinfeldAssociator.expHalf (infBraid K n i k) * assocAut Φ i k j *
      IsDrinfeldAssociator.expHalf (infBraid K n j k) * assocAut Φ k j i = 0
  unfold assocAut
  rw [hΦ, opEval_subst_swap_smul, opEval_subst_swap_smul, opEval_subst_swap_smul,
    infBraid_comm n j i, infBraid_comm n k j]
  exact sub_eq_zero.mpr H2

/-- A Drinfeld associator `Ψ` with parameter `μ ≠ 0` in the sense of
`Associator.IsDrinfeldAssociator`, whose pentagon relation holds in the algebra of horizontal
chord diagrams, gives the Drinfeld associator `Φ(A, B) = Ψ(μ⁻¹ B, μ⁻¹ A)` in the sense of
`KV.IsDrinfeldAssociator`, whose equations hold between operators on noncommutative formal
series and have the parameter `1`. -/
theorem isDrinfeldAssociator_subst_swap_smul [CharZero K] {μ : K} (hμ : μ ≠ 0)
    {Ψ : Ass K (Fin 2)} (h : Associator.IsDrinfeldAssociator μ Ψ) :
    IsDrinfeldAssociator (Ass.subst ![μ⁻¹ • Ass.gen 1, μ⁻¹ • Ass.gen 0] Ψ : Ass K (Fin 2)) :=
  ⟨(Ass.isGroupLike_iff_comul _).mpr (isGroupLike_subst_swap_smul _ h.groupLike),
    subst_swap_mul_subst_swap_smul _ h.swap_mul, pentagonDefect_subst_swap_smul h _,
    hexagonDefect_subst_swap_smul hμ h (by decide) (by decide) (by decide),
    hexagonDefect_subst_swap_smul hμ h (by decide) (by decide) (by decide)⟩

end Link

end KV
