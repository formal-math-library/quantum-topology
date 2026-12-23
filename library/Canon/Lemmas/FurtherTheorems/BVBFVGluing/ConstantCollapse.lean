/-
Collapses to a constant at one of finitely many points.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualAnticommute

/-!
# Collapses to constants

On a boundary of dimension zero a subgraph without external fields collapses to a constant at a
point, and the remaining fields are then taken off this point.  Such an operation takes a sublist of
the variables away, multiplies by the constant of a point and applies a map to the other variables.
It squares to zero and anticommutes with odd operators in unseen variables; with a collapse of
variables to one variable it only has nested terms in common.

## Main definitions

* `FurtherTheorems.BVBFVGluing.constantCollapse`: the operator.
* `FurtherTheorems.BVBFVGluing.nestedConstant`: a collapse to a variable inside one to a constant.

## Main results

* `FurtherTheorems.BVBFVGluing.constantCollapse_constantCollapse`: it squares to zero.
* `FurtherTheorems.BVBFVGluing.collapseField_add_constantCollapse`: the anticommutator with a collapse.
* `FurtherTheorems.BVBFVGluing.constantCollapse_insertion_insertion`,
  `FurtherTheorems.BVBFVGluing.derivation_add_constantCollapse`: anticommutation in unseen variables.

This file contains lemmas and auxiliary definitions only.
-/

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open BVBFV

variable {W : GradedSpace.{0}} {R : Type*} [CommRing R] {Y : Type*}

/-- An odd constant changes places with a list by the sign of the degree of the list. -/
theorem koszulSign_mul_constant {C : List W.Point → Y → R}
    (hC : ∀ S y, C S y ≠ 0 → W.listDegree S = 1) (a : ℤ) (S : List W.Point) (y : Y) (r : R) :
    koszulSign R a (W.listDegree S) * (C S y * r) = koszulSign R a 1 * (C S y * r) := by
  by_cases h : C S y = 0
  · simp [h]
  · rw [hC S y h]

/-- A sum over divisions into three parts that changes sign with the first two is zero. -/
theorem tripleSum_eq_zero_of_antisymmetric [Algebra ℝ R]
    {Ψ : List W.Point → List W.Point → List W.Point → R}
    (h : ∀ S S' T, koszulSign R (W.listDegree S) (W.listDegree S') * Ψ S' S T = -Ψ S S' T)
    (l : List W.Point) : tripleSum Ψ l = 0 := by
  have h1 : tripleSum Ψ l = -1 * tripleSum Ψ l := by
    conv_lhs => rw [splitSum_swap]
    simp only [tripleSum, h, ← splitSum_const_mul, neg_one_mul]
  have h2 : (2 : ℝ) • tripleSum Ψ l = 0 := by
    rw [two_smul]
    linear_combination h1
  have h3 := congrArg ((2 : ℝ)⁻¹ • ·) h2
  simpa using h3

/-- The constants of a collapse to one variable followed by a collapse of it to a constant. -/
def nestedConstant (κ : List W.Point → List (R × List W.Point)) (C : List W.Point → Y → R)
    (U : List W.Point) (y : Y) : R :=
  splitSum (fun S S' => listKernelValue (κ S) fun m => C (m ++ S') y) U

/-- The value of a finite sum. -/
theorem listKernelValue_finset_sum {α : Type*} (p : List (R × List W.Point)) (s : Finset α)
    (g : α → List W.Point → R) :
    listKernelValue p (fun m => ∑ a ∈ s, g a m) = ∑ a ∈ s, listKernelValue p (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [listKernelValue]
  | insert a s ha ih => simp only [Finset.sum_insert ha, listKernelValue_add, ih]

variable [Fintype Y]

/-- The operator that takes a sublist `S` away, with the factor `C S y` for a point `y`, and applies
the map `φ y` to the other variables. -/
def constantCollapse (C : List W.Point → Y → R) (φ : Y → W.Point → W.Point)
    (f : List W.Point → R) : List W.Point → R :=
  splitSum fun S T => ∑ y, C S y * f (T.map (φ y))

variable {C : List W.Point → Y → R} {φ : Y → W.Point → W.Point}
  (hφ : ∀ y x, W.degree (φ y x).1 = W.degree x.1)
  (hC : ∀ S y, C S y ≠ 0 → W.listDegree S = 1)

include hφ hC in
/-- **Constants at distinct points anticommute**: the operator squares to zero. -/
theorem constantCollapse_constantCollapse [Algebra ℝ R] [DecidableEq Y]
    (hφφ : ∀ y y' x, φ y (φ y' x) = φ y' (φ y x))
    (hCφ : ∀ S y y', C (S.map (φ y')) y = if y = y' then 0 else C S y)
    (f : List W.Point → R) (l : List W.Point) :
    constantCollapse C φ (constantCollapse C φ f) l = 0 := by
  have h : constantCollapse C φ (constantCollapse C φ f) l = tripleSum (fun S S' T =>
      ∑ y, ∑ y', C S y * ((if y' = y then 0 else C S' y') *
        f ((T.map (φ y)).map (φ y')))) l := by
    simp only [constantCollapse, tripleSum]
    refine splitSum_congr fun S T _ => ?_
    simp only [splitSum_map _ (hφ _), hCφ, ← splitSum_const_mul, Finset.mul_sum]
    exact splitSum_finset_sum _ _ _
  rw [h]
  refine tripleSum_eq_zero_of_antisymmetric (fun S S' T => ?_) l
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y' _ => ?_
  have hT : (T.map (φ y')).map (φ y) = (T.map (φ y)).map (φ y') := by
    simp [Function.comp_def, hφφ]
  by_cases hy : y = y'
  · simp [hy]
  rw [if_neg hy, if_neg (Ne.symm hy), hT, mul_left_comm (C S' y'), koszulSign_comm,
    koszulSign_mul_constant hC]
  by_cases h' : C S' y' = 0
  · simp [h']
  · rw [hC S' y' h']
    simp [koszulSign]

include hφ hC in
/-- **The anticommutator with a collapse to one variable** has the nested terms alone. -/
theorem collapseField_add_constantCollapse {κ : List W.Point → List (R × List W.Point)}
    {f : List W.Point → R} (hκ : ∀ S, ∀ c ∈ κ S, ∃ w, c.2 = [w] ∧
      (W.degree w.1 = W.listDegree S - 1 ∨ ∀ y T, f ((w :: T).map (φ y)) = 0))
    (hκφ : ∀ S₀ y, C S₀ y ≠ 0 → ∀ S (g : List W.Point → R),
      listKernelValue (κ (S.map (φ y))) g = listKernelValue (κ S) fun m => g (m.map (φ y)))
    (l : List W.Point) :
    collapseField κ (constantCollapse C φ f) l + constantCollapse C φ (collapseField κ f) l =
      splitSum (fun U T => ∑ y, nestedConstant κ C U y * f (T.map (φ y))) l := by
  have h₁ : collapseField κ (constantCollapse C φ f) l =
      tripleSum (fun S S' T => listKernelValue (κ S) fun m =>
        ∑ y, C (m ++ S') y * f (T.map (φ y))) l +
      tripleSum (fun S S' T => listKernelValue (κ S) fun m =>
        koszulSign R (W.listDegree m) (W.listDegree S') *
          ∑ y, C S' y * f ((m ++ T).map (φ y))) l := by
    rw [tripleSum, tripleSum, ← splitSum_add]
    refine splitSum_congr fun S T _ => ?_
    rw [← listKernelValue_splitSum, ← listKernelValue_splitSum, ← listKernelValue_add]
    refine listKernelValue_congr fun c hc => ?_
    obtain ⟨w, hw, -⟩ := hκ S c hc
    rw [hw]
    simp only [constantCollapse, List.singleton_append, splitSum_cons, List.map_cons]
    simp [GradedSpace.listDegree]
  have h₂ : constantCollapse C φ (collapseField κ f) l = tripleSum (fun S S' T =>
      koszulSign R (W.listDegree S) (W.listDegree S') * ∑ y, C S' y *
        listKernelValue (κ S) fun m => f ((m ++ T).map (φ y))) l := by
    rw [← splitSum_swap fun S' S T => ∑ y, C S' y *
        listKernelValue (κ S) fun m => f ((m ++ T).map (φ y))]
    simp only [constantCollapse, tripleSum]
    refine splitSum_congr fun S T _ => ?_
    rw [← splitSum_finset_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [splitSum_const_mul]
    by_cases hy : C S y = 0
    · simp [hy]
    refine congrArg (_ * ·) ?_
    rw [collapseField, splitSum_map _ (hφ y)]
    refine splitSum_congr fun S' T' _ => ?_
    rw [hκφ S y hy]
    simp only [List.map_append]
  have h₃ : ∀ S S' T, (listKernelValue (κ S) fun m =>
        koszulSign R (W.listDegree m) (W.listDegree S') *
          ∑ y, C S' y * f ((m ++ T).map (φ y))) =
      -(koszulSign R (W.listDegree S) (W.listDegree S') * ∑ y, C S' y *
        listKernelValue (κ S) fun m => f ((m ++ T).map (φ y))) := by
    intro S S' T
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp only [Finset.mul_sum, listKernelValue_finset_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : C S' y = 0
    · simp [hy, listKernelValue]
    rw [← neg_mul, ← mul_assoc, ← listKernelValue_const_mul]
    refine listKernelValue_congr fun c hc => ?_
    obtain ⟨w, hw, hdeg | h0⟩ := hκ S c hc
    swap
    · rw [hw, List.singleton_append, h0]
      simp
    rw [hw, hC S' y hy, ← mul_assoc]
    refine congrArg (· * _ * _) ?_
    simp only [koszulSign, GradedSpace.listDegree, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, mul_one] at hdeg ⊢
    rw [hdeg]
    exact negOnePow_eq_neg_of_sub_odd ⟨-1, by ring⟩
  have h₄ : tripleSum (fun S S' T => listKernelValue (κ S) fun m =>
        ∑ y, C (m ++ S') y * f (T.map (φ y))) l =
      splitSum (fun U T => ∑ y, nestedConstant κ C U y * f (T.map (φ y))) l := by
    rw [splitSum_assoc]
    refine splitSum_congr fun U T _ => ?_
    simp only [listKernelValue_finset_sum, nestedConstant, mul_comm _ (f _),
      listKernelValue_const_mul, ← splitSum_finset_sum, splitSum_const_mul]
  rw [h₁, h₂, h₄, add_assoc, add_eq_left, tripleSum, tripleSum, ← splitSum_add]
  simp only [← splitSum_add, h₃, neg_add_cancel]
  simp [splitSum]

include hC in
/-- **A second derivative in unseen variables anticommutes** with the collapse to constants. -/
theorem constantCollapse_insertion_insertion {a b : W.Point} (ha : ∀ S y, C (a :: S) y = 0)
    (hb : ∀ S y, C (b :: S) y = 0) (hab : Odd (W.degree a.1 + W.degree b.1))
    (hφa : ∀ y, φ y a = a) (hφb : ∀ y, φ y b = b) (f : List W.Point → R) (l : List W.Point) :
    constantCollapse C φ f (a :: b :: l) +
      constantCollapse C φ (fun k => f (a :: b :: k)) l = 0 := by
  simp only [constantCollapse, splitSum_cons, ha, hb, List.map_cons, hφa, hφb, zero_mul,
    Finset.sum_const_zero, mul_zero, ← splitSum_add, zero_add]
  refine (splitSum_congr (Ψ := fun _ _ => 0) fun S T _ => ?_).trans (by simp [splitSum])
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : C S y = 0
  · simp [hy]
  have h : koszulSign R (W.degree a.1) 1 * koszulSign R (W.degree b.1) 1 = -1 := by
    rw [← koszulSign_add_left, koszulSign, mul_one, Int.negOnePow_odd _ hab]
    simp
  rw [hC S y hy]
  linear_combination (C S y * f (a :: b :: T.map (φ y))) * h

include hφ hC in
/-- **An odd derivation in unseen variables anticommutes** with the collapse to constants. -/
theorem derivation_add_constantCollapse {s : ℤ} (hs : Odd s) (L : GradedMap W W s)
    (hL : ∀ y l, derivation L (fun S => C S y) l = 0)
    (hLφ : ∀ y x, L.apply (φ y x) = (L.apply x).map (φ y)) (f : List W.Point → R)
    (l : List W.Point) :
    derivation L (constantCollapse C φ f) l + constantCollapse C φ (derivation L f) l = 0 := by
  rw [constantCollapse, derivation_splitSum, constantCollapse, ← splitSum_add]
  refine (splitSum_congr (Ψ := fun _ _ => 0) fun S T _ => ?_).trans (by simp [splitSum])
  have h₁ : derivation L (fun S' => ∑ y, C S' y * f (T.map (φ y))) S = 0 := by
    rw [FieldTheoryResults.BVBFV.derivation_finset_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    have h := congrFun (derivation_smul L (f (T.map (φ y))) fun S' => C S' y) S
    simp only [Pi.smul_apply, smul_eq_mul, hL, mul_zero] at h
    rw [← h]
    exact congrArg (fun g => derivation L g S) (funext fun S' => mul_comm _ _)
  have h₂ : derivation L (fun T' => ∑ y, C S y * f (T'.map (φ y))) T =
      ∑ y, C S y * derivation L f (T.map (φ y)) := by
    rw [FieldTheoryResults.BVBFV.derivation_finset_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [derivation_map L L (φ y) (hφ y) (hLφ y)]
    exact congrFun (derivation_smul L (C S y) fun T' => f (T'.map (φ y))) T
  rw [h₁, h₂, zero_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : C S y = 0
  · simp [hy]
  have h : koszulSign R s 1 = -1 := by
    rw [koszulSign, mul_one, Int.negOnePow_odd _ hs]
    simp
  rw [hC S y hy, h, neg_one_mul, neg_add_cancel]

end FurtherTheorems.BVBFVGluing

end
