/-
Divisors of different finite points of the sphere.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchPointLimit
import Canon.Lemmas.GromovWitten.VirtualClass.FormChart

/-!
# Divisors of different points

The divisors of `r` different points of the plane come close to every fixed divisor of the sphere.
Near such a divisor the points are coordinates of the space of divisors: the coefficients of the
polynomial are holomorphic functions of its zeros, and the divisor determines its points.

## Main definitions

* `GromovWitten.FormSpace.finitePoints`: points of the plane as points of the sphere.

## Main results

* `GromovWitten.FormSpace.frequently_ofPoints`: different points near a fixed divisor.
* `GromovWitten.FormSpace.exists_chart_eq_ofPoints`: different points are coordinates.
-/

open Set Topology Filter Function Polynomial OnePoint

noncomputable section

namespace GromovWitten.FormSpace

variable {r : ℕ}

/-- Points of the plane, as points of the sphere. -/
def finitePoints (b : Fin r → ℂ) : Sym (OnePoint ℂ) r :=
  ⟨Finset.univ.val.map fun i => (b i : OnePoint ℂ), by simp⟩

/-- The coefficients of a product of linear polynomials are polynomials in their coefficients. -/
theorem differentiable_coeff_prod {ι : Type*} [Finite ι] (s : Finset ι) (k : ℕ) :
    Differentiable ℂ fun p : (ι → ℂ) × (ι → ℂ) =>
      (∏ i ∈ s, (C (p.1 i) * X + C (p.2 i))).coeff k := by
  classical
  have := Fintype.ofFinite ι
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, coeff_mul]
    refine Differentiable.fun_sum fun x _ => .mul ?_ (ih x.2)
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> fun_prop

/-- The divisor of the zeros of linear polynomials. -/
theorem ofPoints_eq_mk {u v b : Fin r → ℂ} (hu : ∀ i, u i ≠ 0) (hb : ∀ i, v i = -(u i * b i)) :
    ∃ h, ofPoints (finitePoints b) =
      mk ⟨fun k => (∏ i, (C (u i) * X + C (v i))).coeff k, h⟩ := by
  have h : ∏ i, (C (u i) * X + C (v i)) = C (∏ i, u i) * rootPolynomial (finitePoints b).1 := by
    rw [rootPolynomial, finitePoints, Multiset.map_map]
    change _ = _ * ∏ i, (X - C (b i))
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_sub, hb, C_neg, C_mul, sub_eq_add_neg]
  have h1 : (fun k : Fin (r + 1) => (∏ i, (C (u i) * X + C (v i))).coeff k) =
      (∏ i, u i) • (coeffs (finitePoints b)).1 := funext fun k => by
    rw [h, coeff_C_mul]
    rfl
  exact ⟨h1.trans_ne (smul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hu i) (coeffs _).2),
    (mk_eq_mk_of_smul h1).symm⟩

/-- **Different points near a fixed divisor.** -/
theorem frequently_ofPoints (j : Fin (r + 1)) :
    ∃ᶠ x in 𝓝 (point j), ∃ b : Fin r → ℂ, Injective b ∧ x = ofPoints (finitePoints b) := by
  let u (ε : ℝ) (i : Fin r) : ℂ := if (i : ℕ) < j then 1 else (ε : ℂ) ^ ((i : ℕ) + 1)
  let v (ε : ℝ) (i : Fin r) : ℂ := if (i : ℕ) < j then -(ε : ℂ) ^ ((i : ℕ) + 1) else -1
  let e (i : Fin r) : ℤ := if (i : ℕ) < j then ((i + 1 : ℕ) : ℤ) else -((i + 1 : ℕ) : ℤ)
  let P (ε : ℝ) (k : Fin (r + 1)) : ℂ := (∏ i, (C (u ε i) * X + C (v ε i))).coeff k
  have huv : Continuous fun ε => (u ε, v ε) := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
    · by_cases h : (i : ℕ) < j <;> simp only [u, h, if_true, if_false] <;> fun_prop
    · by_cases h : (i : ℕ) < j <;> simp only [v, h, if_true, if_false] <;> fun_prop
  have hP : Continuous P := continuous_pi fun k =>
    (differentiable_coeff_prod Finset.univ k).continuous.comp huv
  obtain ⟨c, hc, h0⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∀ k, P 0 k = if k = j then c else 0 := by
    have h1 (i : Fin r) : C (u 0 i) * X + C (v 0 i) = if (i : ℕ) < j then X else C (-1) := by
      by_cases h : (i : ℕ) < j <;> simp [u, v, h]
    refine ⟨(-1) ^ (Finset.univ.filter fun i : Fin r => ¬ (i : ℕ) < j).card, by simp, fun k => ?_⟩
    simp only [P, h1]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Fin.card_filter_val_lt,
      min_eq_right (Nat.le_of_lt_succ j.2), ← C_pow, coeff_mul_C, coeff_X_pow]
    simp [Fin.ext_iff]
  have hne : P 0 ≠ 0 := fun h => hc (by simpa [h0] using congrFun h j)
  have hj : mk ⟨P 0, hne⟩ = point j := (mk_eq_point_iff j).2 fun i hi => (h0 i).trans (if_neg hi)
  refine frequently_iff.2 fun {U} hU => ?_
  obtain ⟨O, hO, hOU⟩ := mem_nhds_subtype _ _ _ |>.1 (mk.continuous.continuousAt (hj ▸ hU))
  obtain ⟨ε, hε, h1⟩ := ((hP.tendsto 0).eventually hO |>.filter_mono nhdsWithin_le_nhds |>.and
    (Ioo_mem_nhdsGT one_pos)).exists
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.1.ne'
  obtain ⟨h2, h3⟩ := ofPoints_eq_mk (u := u ε) (v := v ε) (b := fun i => ((ε ^ e i : ℝ) : ℂ))
    (fun i => by by_cases h : (i : ℕ) < j <;> simp [u, h, hε0]) fun i => by
      by_cases h : (i : ℕ) < j <;> simp only [u, v, e, h, if_true, if_false, zpow_neg, one_mul,
        zpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow, mul_inv_cancel₀ (pow_ne_zero _ hε0)]
  refine ⟨_, hOU (a := ⟨P ε, h2⟩) hε, _, fun i i' hi => ?_, h3.symm⟩
  have h4 : e i = e i' := zpow_right_injective₀ h1.1 h1.2.ne (Complex.ofReal_injective hi)
  refine Fin.ext ?_
  simp only [e] at h4
  split_ifs at h4 <;> omega

/-- **Different points are coordinates** of the divisors. -/
theorem exists_chart_eq_ofPoints {j : Fin (r + 1)} {b : Fin r → ℂ} (hb : Injective b)
    (hj : ofPoints (finitePoints b) ∈ range (chart j)) :
    ∃ O ∈ 𝓝 b, ∃ R : (Fin r → ℂ) → Fin r → ℂ, DifferentiableOn ℂ R O ∧ InjOn R O ∧
      ∀ x ∈ O, chart j (R x) = ofPoints (finitePoints x) := by
  have hd (k : Fin (r + 1)) : Differentiable ℂ fun x : Fin r → ℂ =>
      (coeffs (finitePoints x)).1 k := by
    have h : (fun x : Fin r → ℂ => (coeffs (finitePoints x)).1 k) = fun x : Fin r → ℂ =>
        (∏ i, (C ((1 : Fin r → ℂ) i) * X + C ((-x) i))).coeff k := funext fun x => by
      have h1 : rootPolynomial (finitePoints x).1 =
          ∏ i, (C ((1 : Fin r → ℂ) i) * X + C ((-x) i)) := by
        rw [rootPolynomial, finitePoints, Multiset.map_map]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [sub_eq_add_neg]
      exact congrArg (fun P : ℂ[X] => P.coeff k) h1
    have h2 : Differentiable ℂ fun x : Fin r → ℂ => ((1 : Fin r → ℂ), -x) := by fun_prop
    have h3 := (differentiable_coeff_prod Finset.univ k).comp h2
    exact h ▸ h3
  have hne : (coeffs (finitePoints b)).1 j ≠ 0 := by
    obtain ⟨q, hq⟩ := hj
    obtain ⟨s, hs⟩ := mk_eq_mk_iff.1 hq.symm
    rw [← hs, NonzeroForm.smul_val, chartForm_same]
    exact (smul_ne_zero_iff_ne _).2 one_ne_zero
  have ho (i k : Fin r) : IsOpen {p : (Fin r → ℂ) × (Fin r → ℂ) | p.1 i ≠ p.2 k} :=
    isOpen_ne_fun (by fun_prop) (by fun_prop)
  obtain ⟨T, hT, h1⟩ := (eventually_prod_self_iff (la := 𝓝 b)
    (r := fun x x' => ∀ i k, i ≠ k → x i ≠ x' k)).1 <| eventually_all.2 fun i =>
      eventually_all.2 fun k => eventually_imp_distrib_left.2 fun hik =>
        nhds_prod_eq (x := b) (y := b) ▸ (ho i k).mem_nhds (hb.ne hik)
  refine ⟨T ∩ {x | (coeffs (finitePoints x)).1 j ≠ 0}, inter_mem hT
    ((hd j).continuous.continuousAt.eventually_ne hne), fun x =>
      coordinates j (coeffs (finitePoints x)), ?_, fun x hx x' hx' h => ?_, fun x hx =>
        chart_coordinates j hx.2⟩
  · refine differentiableOn_pi.2 fun i => ?_
    simp only [coordinates, div_eq_mul_inv]
    exact (hd _).differentiableOn.fun_mul ((hd j).differentiableOn.fun_inv fun x hx => hx.2)
  · have h2 : Finset.univ.val.map (fun i => (x i : OnePoint ℂ)) =
        Finset.univ.val.map fun i => (x' i : OnePoint ℂ) := congrArg Subtype.val (injective_ofPoints
      ((chart_coordinates j hx.2).symm.trans ((congrArg (chart j) h).trans
        (chart_coordinates j hx'.2))))
    refine funext fun i => ?_
    obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 (h2 ▸ Multiset.mem_map_of_mem
      (fun i => (x i : OnePoint ℂ)) (Finset.mem_univ_val i))
    have h4 : x i = x' k := OnePoint.coe_injective hk.symm
    by_cases hik : i = k
    · rw [h4, hik]
    · exact absurd h4 (h1 x hx.1 x' hx'.1 i k hik)

end GromovWitten.FormSpace
