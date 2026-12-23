/-
A sphere of representations of a surface group.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Atlas
import Canon.Lemmas.JonesRep.UnitaryExp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A sphere of representations of a surface group

Let `W` be a matrix of `SU(n)` and `A` one of its Lie algebra that commutes with `W A W⁻¹`.  Then
the commutator of `exp(κA)` and `W` is `exp(κ(A - W A W⁻¹))`.  So the pairs of `exp(κA)` and `W` on
the first handle, and of `exp((1 - κ)A)` and `W` on the second, give representations of the surface
group, from one that is trivial on the first handle to one that is trivial on the second, once `W`
is moved to the identity at both ends.  Twists of the first handle by a closed one-parameter group
make a sphere of this path.

## Main definition

* `FurtherNotions.PrequantumIntegrality.twistTuple`: the values at the generators.

## Main results

* `FurtherNotions.PrequantumIntegrality.lift_twistTuple`: the value at the relator.
-/

open FurtherTheory.Faithful FlatConnection Matrix
open scoped commutatorElement ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace FurtherNotions.PrequantumIntegrality

variable {n : ℕ}

/-- The exponential of the sum of two commuting elements. -/
theorem suExp_add {A B : suAlgebra n} (h : Commute A.1 B.1) :
    suExp (A + B) = suExp A * suExp B :=
  Subtype.ext (Matrix.exp_add_of_commute A.1 B.1 h)

/-- The exponential of the negative of an element. -/
theorem suExp_neg (A : suAlgebra n) : suExp (-A) = (suExp A)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← suExp_add (by simp), neg_add_cancel, suExp_zero]

/-- The exponential of a conjugate element. -/
theorem suExp_suAd (W : specialUnitaryGroup (Fin n) ℂ) (A : suAlgebra n) :
    suExp (suAd n W A) = W * suExp A * W⁻¹ :=
  Subtype.ext (JonesRep.exp_unitary_conj (su_mul_star W) A.1)

/-- The exponentials of commuting elements commute. -/
theorem commute_suExp {A B : suAlgebra n} (h : Commute A.1 B.1) : Commute (suExp A) (suExp B) := by
  rw [commute_iff_eq, ← suExp_add h, ← suExp_add h.symm, add_comm]

/-- The commutator of `exp(κA)` with a matrix `W` such that `A` and `W A W⁻¹` commute. -/
theorem commutator_suExp {W : specialUnitaryGroup (Fin n) ℂ} {A : suAlgebra n}
    (h : Commute A.1 (suAd n W A).1) (r : ℝ) :
    ⁅suExp (r • A), W⁆ = suExp (r • (A - suAd n W A)) := by
  rw [smul_sub, sub_eq_add_neg, suExp_add ((h.smul_left r).smul_right r).neg_right, ← map_smul,
    suExp_neg, suExp_suAd, commutatorElement_def]
  simp [mul_assoc]

/-- A smooth function that is `0` up to `i / 3` and `1` from `(i + 1) / 3` on. -/
def step (i : ℕ) (s : ℝ) : ℝ := Real.smoothTransition (3 * s - i)

/-- The values at the generators of the surface group of the representations of the sphere. -/
def twistTuple (g : ℕ) (A Z X Y : suAlgebra n) (y : ℝ × ℝ) : Tuple g n := fun x =>
  if x.1.val = 0 then
    suExp (y.2 • X) * ![suExp (step 1 y.1 • A), suExp (step 0 y.1 • Z)] x.2 * (suExp (y.2 • X))⁻¹
  else if x.1.val = 1 then ![suExp ((1 - step 1 y.1) • A), suExp ((1 - step 2 y.1) • Z)] x.2
  else ![suExp Y, 1] x.2

variable {A Z X Y : suAlgebra n}

/-- The steps begin at `0`. -/
theorem step_zero (i : ℕ) : step i 0 = 0 := Real.smoothTransition.zero_of_nonpos (by simp)

/-- The steps end at `1`. -/
theorem step_one {i : ℕ} (hi : i ≤ 2) : step i 1 = 1 := by
  have h : (i : ℝ) ≤ 2 := by exact_mod_cast hi
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-- The function `step 0` is `1` where `step 1` is not `0`. -/
theorem step_one_eq_zero_or (s : ℝ) : step 1 s = 0 ∨ step 0 s = 1 := by
  rcases le_total (3 * s) 1 with h | h
  · exact Or.inl (Real.smoothTransition.zero_of_nonpos (by push_cast; linarith))
  · exact Or.inr (Real.smoothTransition.one_of_one_le (by push_cast; linarith))

/-- The function `step 2` is `0` where `step 1` is not `1`. -/
theorem step_one_eq_one_or (s : ℝ) : step 1 s = 1 ∨ step 2 s = 0 := by
  rcases le_total (3 * s) 2 with h | h
  · exact Or.inr (Real.smoothTransition.zero_of_nonpos (by push_cast; linarith))
  · exact Or.inl (Real.smoothTransition.one_of_one_le (by push_cast; linarith))

/-- The commutator of the values on a handle. -/
theorem commutator_suExp_smul (h : Commute A.1 (suAd n (suExp Z) A).1) {r q : ℝ}
    (hrq : r = 0 ∨ q = 1) :
    ⁅suExp (r • A), suExp (q • Z)⁆ = suExp (r • (A - suAd n (suExp Z) A)) := by
  rcases hrq with rfl | rfl
  · simp
  · rw [one_smul, commutator_suExp h]

/-- The commutator of the values on the first handle. -/
theorem commutator_twistTuple {g : ℕ} {i : Fin g} (hi : i.val = 0)
    (h : Commute A.1 (suAd n (suExp Z) A).1) (hX : Commute X.1 (A - suAd n (suExp Z) A).1)
    (y : ℝ × ℝ) : ⁅twistTuple g A Z X Y y (i, 0), twistTuple g A Z X Y y (i, 1)⁆ =
      suExp (step 1 y.1 • (A - suAd n (suExp Z) A)) := by
  have h1 : ∀ u p q : specialUnitaryGroup (Fin n) ℂ,
      ⁅u * p * u⁻¹, u * q * u⁻¹⁆ = u * ⁅p, q⁆ * u⁻¹ :=
    fun u p q => by simp [commutatorElement_def, mul_assoc]
  simp only [twistTuple, if_pos hi, cons_val_zero, cons_val_one, cons_val_fin_one, h1,
    commutator_suExp_smul h (step_one_eq_zero_or y.1)]
  rw [(commute_suExp ((hX.smul_left y.2).smul_right (step 1 y.1))).eq, mul_inv_cancel_right]

/-- **The value at the relator.** -/
theorem lift_twistTuple {g : ℕ} (hg : 2 ≤ g) (h : Commute A.1 (suAd n (suExp Z) A).1)
    (hX : Commute X.1 (A - suAd n (suExp Z) A).1) (y : ℝ × ℝ) :
    FreeGroup.lift (twistTuple g A Z X Y y) (FreeGroup.mk (surfaceWord g)) =
      suExp (A - suAd n (suExp Z) A) := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hg
  have h1 : 1 - step 1 y.1 = 0 ∨ 1 - step 2 y.1 = 1 := (step_one_eq_one_or y.1).imp
    (fun h => by rw [h, sub_self]) fun h => by rw [h, sub_zero]
  rw [mk_surfaceWord, Goldman.commutatorPrefix_self, map_list_prod, List.map_ofFn, List.ofFn_succ,
    List.ofFn_succ, List.prod_cons, List.prod_cons, List.prod_eq_one, mul_one]
  · have h2 : ⁅twistTuple (g + 2) A Z X Y y (Fin.succ 0, 0),
        twistTuple (g + 2) A Z X Y y (Fin.succ 0, 1)⁆ = _ := commutator_suExp_smul h h1
    simp only [Function.comp_apply, map_commutatorElement, FreeGroup.lift_apply_of]
    rw [commutator_twistTuple rfl h hX, h2,
      ← suExp_add (((Commute.refl _).smul_left _).smul_right _), ← add_smul, add_sub_cancel,
      one_smul]
  · simp [twistTuple]

/-- The curves of representations are closed. -/
theorem twistTuple_one_right {g : ℕ}
    (hX : suExp X ∈ Subgroup.center (specialUnitaryGroup (Fin n) ℂ)) (s : ℝ) :
    twistTuple g A Z X Y (s, 1) = twistTuple g A Z X Y (s, 0) := by
  funext x
  have h := Subgroup.mem_center_iff.1 hX
  simp [twistTuple, ← h]

/-- The first curve is constant. -/
theorem twistTuple_zero_left {g : ℕ} (t : ℝ) :
    twistTuple g A Z X Y (0, t) = twistTuple g A Z X Y (0, 0) := by
  funext x
  obtain ⟨i, k⟩ := x
  fin_cases k <;> simp [twistTuple, step_zero]

/-- The last curve consists of conjugate representations. -/
theorem twistTuple_one_left {g : ℕ} (hY : Commute X.1 Y.1) (t : ℝ) :
    conjTuple (suExp (t • X)) (twistTuple g A Z X Y (1, 0)) = twistTuple g A Z X Y (1, t) := by
  funext x
  have h3 : ∀ B : suAlgebra n, Commute X.1 B.1 →
      suExp (t • X) * suExp B * (suExp (t • X))⁻¹ = suExp B := fun B hB => by
    rw [(commute_suExp (hB.smul_left t)).eq, mul_inv_cancel_right]
  obtain ⟨i, k⟩ := x
  simp only [twistTuple, conjTuple, step_one one_le_two, step_one le_rfl]
  split_ifs <;> fin_cases k <;> simp [h3 Y hY]

/-- The steps are smooth. -/
theorem contDiff_step (i : ℕ) : ContDiff ℝ ∞ (step i) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The values at the generators are smooth. -/
theorem contDiff_twistTuple {g : ℕ} (x : Fin g × Fin 2) :
    ContDiff ℝ ∞ fun y => (twistTuple g A Z X Y y x).1 := by
  have h : ∀ {f : ℝ × ℝ → ℝ} (B : suAlgebra n), ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun y => (suExp (f y • B)).1 := fun B hf =>
    contDiff_suExp.comp (hf.smul contDiff_const)
  have hs : ∀ i, ContDiff ℝ ∞ fun y : ℝ × ℝ => step i y.1 := fun i =>
    (contDiff_step i).comp contDiff_fst
  have hX := h X contDiff_snd
  have hX' : ContDiff ℝ ∞ fun y : ℝ × ℝ => ((suExp (y.2 • X))⁻¹).1 :=
    (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] Matrix (Fin n) (Fin n) ℂ).contDiff.comp hX
  obtain ⟨i, k⟩ := x
  simp only [twistTuple]
  split_ifs
  · fin_cases k
    · exact (hX.mul (h A (hs 1))).mul hX'
    · exact (hX.mul (h Z (hs 0))).mul hX'
  · fin_cases k
    · exact h A (contDiff_const.sub (hs 1))
    · exact h Z (contDiff_const.sub (hs 2))
  · exact contDiff_const

end FurtherNotions.PrequantumIntegrality
