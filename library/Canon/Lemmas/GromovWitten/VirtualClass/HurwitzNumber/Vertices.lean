/-
The integrals at the vertices of a fixed map to the projective line as Hurwitz numbers.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.LowGenus
import Canon.Lemmas.GromovWitten.ELSV.RecursionNumbers
import Canon.Lemmas.GromovWitten.ELSV.Unstable
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Vertex
import Canon.Lemmas.FurtherNotions.FixedLocus.Cover
import Canon.Lemmas.FurtherNotions.FixedLocus.Vertex

/-!
# The vertices of a fixed map to the line

A vertex of a stable map to the projective line that a torus fixes is a curve which is contracted to
a fixed point, where covers of degrees `w i` end.  By the formula of Ekedahl, Lando, Shapiro and
Vainshtein the integral over the moduli space of these curves is the number of factorisations of a
permutation with cycles of the lengths `w i` into transpositions.

## Main results

* `GromovWitten.integral_vertexClass_line`
-/

open Finset FurtherTheory MvPolynomial FurtherNotions FurtherNotions.FixedLocus StableMappingClass.Moduli
  StableMappingClass.Recon TopologicalRecursion.Local Homfly.TorusKnot
open scoped Nat

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)

/-- **A contracted curve** in a variety of any dimension, without marked points. -/
theorem integral_vertexClass_stable {g r : ℕ} (w : Fin r → ℂ) {z : List ℂ} (hz : ∀ x ∈ z, x ≠ 0)
    (h : 2 < 2 * g + z.length) {N : ℕ} (hN : 3 * g + z.length - 3 < N) :
    DeligneMumford.integral g _ (vertexClass g w z []).1 = (∏ i, w i) ^ ((z.length : ℤ) - 1) *
      ∑ k : Fin z.length → Fin N, (∏ j : Fin z.length, z[j]⁻¹ ^ ((k j : ℕ) + 1)) *
        hodgeIntegral g (univ.val.map fun j => (k j : ℕ)) (∏ i, dualHodgePolynomial g (w i)) := by
  have key : ∀ {n : ℕ} (_ : n = z.length + 0) (ψ : ℕ → evenRing (Moduli g n))
      (_ : ∀ j (hj : j < n), ψ j = cotangentClass ⟨j, hj⟩), DeligneMumford.integral g n
        (algebraMap ℂ (evenRing (Moduli g n)) ((∏ t, w t) ^ ((z.length : ℤ) - 1)) *
          (∏ t, dualHodgeClass g n (w t)) *
            ∏ j : Fin z.length, Ring.inverse (algebraMap ℂ (evenRing (Moduli g n)) z[j] - ψ j) :
          evenRing (Moduli g n)).1 = (∏ i, w i) ^ ((z.length : ℤ) - 1) *
      ∑ k : Fin z.length → Fin N, (∏ j : Fin z.length, z[j]⁻¹ ^ ((k j : ℕ) + 1)) *
        hodgeIntegral g (univ.val.map fun j => (k j : ℕ)) (∏ i, dualHodgePolynomial g (w i)) := by
    rintro n rfl ψ hψ
    have e := sum_hodgeIntegral_eq_integral (g := g) (∏ i, dualHodgePolynomial g (w i))
      (z := fun j : Fin z.length => z[j]) (fun j => hz _ (List.getElem_mem _))
      (Fin.elim0 : Fin 0 → ℕ) (N := N) (by omega)
    simp only [univ_eq_empty, prod_empty, mul_one, empty_val, Multiset.map_zero, add_zero] at e
    rw [e, mul_assoc, ← Algebra.smul_def, Subalgebra.coe_smul, map_smul, smul_eq_mul, map_prod]
    simp only [dualHodgeClass_eq]
    congr 4
    exact prod_congr rfl fun j _ => by
      rw [hψ j (by omega)]
      rfl
  have hn : numPoints g z.length ([] : List ℕ).length = z.length + 0 := by
    rw [numPoints, List.length_nil]
    split_ifs <;> omega
  rw [← key hn (psi g z []) fun j hj => dif_pos hj, vertexClass, mapClass, curveClass,
    if_pos (by simpa using h)]
  exact congrArg (fun c : vertexRing g z [] => DeligneMumford.integral g _ c.1)
    ((congrArg (_ * ·) (Fin.prod_univ_zero _)).trans (mul_one _))

/-- The power of the weight in a linear Hodge integral. -/
theorem pow_mul_hodgeIntegral {g d r : ℕ} (hr : r + 2 = 2 * g + 2 * d) {t : ℂ} (ht : t ≠ 0)
    (K : Fin d → ℕ) : t ^ r * (t⁻¹ ^ d * (t ^ ((d : ℤ) - 1) * ((∏ j, t⁻¹ ^ (K j + 1)) *
      hodgeIntegral g (univ.val.map K) (dualHodgePolynomial g t)))) =
        hodgeNumber g (univ.val.map K) (dualHodgePolynomial g (1 : ℂ)) := by
  rw [hodgeIntegral_dualHodgePolynomial, hodgeNumber_dualHodgePolynomial, prod_pow_eq_pow_sum]
  simp only [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [hodgeIntegral_X_eq_hodgeNumber]
  by_cases h : ∑ j, K j + i + 3 = 3 * g + d
  swap
  · have h' : (univ.val.map K).sum + i + 3 ≠ 3 * g + (univ.val.map K).card := by
      rwa [Multiset.card_map, card_val, card_univ, Fintype.card_fin]
    rw [hodgeNumber_eq_zero g _ (isWeightedHomogeneous_X ℂ id i) h']
    simp
  have e : t ^ r * (t⁻¹ ^ d *
      (t ^ ((d : ℤ) - 1) * (t⁻¹ ^ (∑ j, (K j + 1)) * t ^ (g - i)))) = 1 := by
    have hi' : i ≤ g := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    generalize ∑ j, K j = S at h
    simp only [← zpow_natCast, inv_zpow', ← zpow_add₀ ht]
    convert zpow_zero t using 2
    omega
  rw [one_pow, mul_one]
  linear_combination (-1) ^ i * hodgeNumber g (univ.val.map K) (X i : MvPolynomial ℕ ℂ) * e

/-- **A contracted curve** of a map to the line, the covers that end there in any order. -/
theorem integral_vertexClass_ofFn {g n : ℕ} {s : ℂ} {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    (h : 2 < 2 * g + n) {N : ℕ} (hN : 3 * g + n - 3 < N) :
    DeligneMumford.integral g _ (vertexClass g ![s] (List.ofFn z) []).1 = s ^ ((n : ℤ) - 1) *
      ∑ K ∈ Fintype.piFinset fun _ : Fin n => range N, (∏ j, (z j)⁻¹ ^ (K j + 1)) *
        hodgeIntegral g (univ.val.map K) (dualHodgePolynomial g s) := by
  have e : ∀ m (h : m = n), ∑ k : Fin m → Fin N, (∏ j, (z (Fin.cast h j))⁻¹ ^ ((k j : ℕ) + 1)) *
      hodgeIntegral g (univ.val.map fun j => (k j : ℕ)) (dualHodgePolynomial g s) =
    ∑ K ∈ Fintype.piFinset fun _ : Fin n => range N, (∏ j, (z j)⁻¹ ^ (K j + 1)) *
      hodgeIntegral g (univ.val.map K) (dualHodgePolynomial g s) := by
    rintro m rfl
    refine sum_nbij (fun k j => (k j : ℕ)) (fun k _ => ?_) (fun k _ k' _ h => ?_)
      (fun K hK => ?_) fun k _ => rfl
    · exact Fintype.mem_piFinset.2 fun j => mem_range.2 (k j).2
    · exact funext fun j => Fin.ext (congrFun h j)
    · have hK' := fun j => mem_range.1 (Fintype.mem_piFinset.1 (mem_coe.1 hK) j)
      exact ⟨fun j => ⟨K j, hK' j⟩, mem_coe.2 (mem_univ _), rfl⟩
  have hz' : ∀ x ∈ List.ofFn z, x ≠ 0 := fun x hx => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    exact hz i
  rw [integral_vertexClass_stable ![s] hz' (by simpa using h) (N := N) (by simpa using hN),
    ← e _ (List.length_ofFn (f := z))]
  simp only [Fin.prod_univ_one, Matrix.cons_val_fin_one, List.length_ofFn]
  refine congrArg (_ * ·) (sum_congr rfl fun k _ => congrArg (· * _) (prod_congr rfl fun j _ => ?_))
  rw [Fin.getElem_fin, List.getElem_ofFn]
  rfl

/-- **The integral at a vertex** of a fixed map to the line is a number of factorisations. -/
theorem integral_vertexClass_line {g n r : ℕ} (w : Fin (n + 1) → ℕ+) {s : ℂ} (hs : s ≠ 0)
    (hr : r + 2 = 2 * g + ∑ i, (w i : ℕ) + (n + 1)) :
    s ^ r * (∏ i, ((w i : ℕ) : ℂ) ^ (w i : ℕ) / (((w i : ℕ)! : ℂ) * s ^ (w i : ℕ))) *
      DeligneMumford.integral g _ (vertexClass g ![s] (List.ofFn fun i => s / (w i : ℕ)) []).1 =
    (factorisations (fun i => (w i : ℕ)) r).ncard / r ! := by
  have h2 := coeff_cumulant_factorizationSeries_eq_factorisations w r
  have hw (i) : ((w i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (w i).ne_zero
  have hf (m : ℕ+) : ((m : ℕ)! : ℂ) = (m : ℕ) * ((m : ℕ) - 1)! := by
    rw [← Nat.cast_mul, Nat.mul_factorial_pred m.ne_zero]
  rw [← h2]
  obtain hg | hg := le_or_gt 2 (2 * g + n)
  · have h1 := coeff_cumulant_factorizationSeries hg w
    rw [show 2 * (g : ℤ) - 1 + n + (∑ i, (w i : ℕ) : ℕ) = r by omega] at h1
    rw [h1, integral_vertexClass_ofFn (fun i => div_ne_zero hs (hw i)) (by omega)
      (N := 3 * g + (n + 1)) (by omega), mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun K _ => ?_
    have h3 := pow_mul_hodgeIntegral (g := g) (d := n + 1) (r := 2 * g + 2 * n) (by omega) hs K
    have h4 : s ^ r * (∏ i, s ^ (w i : ℕ))⁻¹ = s ^ (2 * g + 2 * n) * s⁻¹ ^ (n + 1) := by
      rw [prod_pow_eq_pow_sum, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
        div_eq_div_iff (pow_ne_zero _ hs) (pow_ne_zero _ hs), ← pow_add, ← pow_add]
      congr 1
      omega
    have h5 : (∏ i, ((w i : ℕ) : ℂ) ^ (w i : ℕ) / (((w i : ℕ)! : ℂ) * s ^ (w i : ℕ))) *
        ∏ i, (s / (w i : ℕ))⁻¹ ^ (K i + 1) =
      (∏ i, ((w i : ℕ) : ℂ) ^ (w i : ℕ) / (((w i : ℕ) - 1)! : ℂ)) * (∏ i, ((w i : ℕ) : ℂ) ^ K i) *
        (∏ i, s ^ (w i : ℕ))⁻¹ * ∏ i, s⁻¹ ^ (K i + 1) := by
      rw [← prod_inv_distrib, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib,
        ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [hf, inv_div, div_pow, inv_pow, pow_succ _ (K i)]
      have := hw i
      field_simp
    have hl : labels K univ = univ.val.map K := rfl
    rw [hl, ← h3]
    generalize hodgeIntegral g (univ.val.map K) (dualHodgePolynomial g s) = H
    linear_combination s ^ r * s ^ (((n + 1 : ℕ) : ℤ) - 1) * H * h5 +
      (∏ i, ((w i : ℕ) : ℂ) ^ (w i : ℕ) / (((w i : ℕ) - 1)! : ℂ)) * (∏ i, ((w i : ℕ) : ℂ) ^ K i) *
        (∏ i, s⁻¹ ^ (K i + 1)) * s ^ (((n + 1 : ℕ) : ℤ) - 1) * H * h4
  · obtain rfl : g = 0 := by omega
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · have h1 : (w 0 : ℕ) = r + 1 := by simpa using hr.symm
      have h3 : s ^ (w 0 : ℕ) = s ^ r * s := by rw [h1, pow_succ]
      have h0 := hw 0
      have h4 : DeligneMumford.integral 0 _
          (vertexClass 0 ![s] (List.ofFn fun i => s / (w i : ℕ)) []).1 = s / (w 0 : ℕ) :=
        (integral_vertexClass_point ![s] (by simp) (by simp)).trans (by simp)
      rw [h4, List.ofFn_zero, show (r : ℤ) = (w 0 : ℕ) - 1 by omega,
        coeff_cumulant_factorizationSeries_one, Fin.prod_univ_one, hf, h3]
      field_simp
    · have h1 : r = (w 0 : ℕ) + (w 1 : ℕ) := by simpa using hr
      have h3 : s ^ r = s ^ (w 0 : ℕ) * s ^ (w 1 : ℕ) := by rw [h1, pow_add]
      have h0 := hw 0
      have h0' := hw 1
      have h4 : ((w 0 : ℕ) : ℂ) + (w 1 : ℕ) ≠ 0 := by
        rw [← Nat.cast_add]
        exact Nat.cast_ne_zero.2 (by have := (w 0).pos; omega)
      have h5 : DeligneMumford.integral 0 _
          (vertexClass 0 ![s] (List.ofFn fun i => s / (w i : ℕ)) []).1 =
            s * (s / (w 0 : ℕ) + s / (w 1 : ℕ))⁻¹ :=
        (integral_vertexClass_point ![s] (by simp) (by simp)).trans (by simp)
      have h6 : (s / (w 0 : ℕ) + s / (w 1 : ℕ))⁻¹ =
          (w 0 : ℕ) * (w 1 : ℕ) / (s * ((w 0 : ℕ) + (w 1 : ℕ))) := by
        rw [inv_eq_iff_eq_inv, inv_div]
        field_simp
        ring
      rw [h5, h6, show List.ofFn (Fin.tail w) = [w 1] from rfl,
        show (r : ℤ) = (w 0 : ℕ) + (w 1 : ℕ) by omega, coeff_cumulant_factorizationSeries_two,
        Fin.prod_univ_two, hf, hf, h3]
      field_simp

/-- The coefficients for a list of lengths given by a function. -/
theorem coeff_transitiveSeries_ofFn {n : ℕ} (w : Fin n → ℕ) (r : ℕ) :
    PowerSeries.coeff r (transitiveSeries (List.ofFn w)) = (factorisations w r).ncard / r ! := by
  have h : ∀ m (h : m = n) (w' : Fin m → ℕ), (∀ i, w' i = w (Fin.cast h i)) →
      (factorisations w' r).ncard = (factorisations w r).ncard := by
    rintro m rfl w' hw
    rw [funext hw]
    rfl
  rw [transitiveSeries, PowerSeries.coeff_mk,
    h _ List.length_ofFn (fun i => (List.ofFn w)[i]) fun i => List.getElem_ofFn _]

/-- The integral at a vertex where covers of the degrees `μ` end. -/
theorem integral_vertexClass_map {g r : ℕ} {μ : List ℕ} (hμ : ∀ k ∈ μ, 0 < k) (h0 : μ ≠ []) {s : ℂ}
    (hs : s ≠ 0) (hr : r + 2 = 2 * g + (μ.sum + μ.length)) :
    s ^ r * (μ.map fun k : ℕ => (k : ℂ) ^ k / ((k ! : ℂ) * s ^ k)).prod *
      DeligneMumford.integral g _ (vertexClass g ![s] (μ.map fun k : ℕ => s / (k : ℂ)) []).1 =
    PowerSeries.coeff r (transitiveSeries μ) := by
  obtain ⟨n, w, rfl⟩ : ∃ (n : ℕ) (w : Fin (n + 1) → ℕ+), μ = List.ofFn fun i => (w i : ℕ) := by
    obtain ⟨k, K, rfl⟩ := List.exists_cons_of_ne_nil h0
    exact ⟨K.length, fun i => ⟨(k :: K)[i], hμ _ (List.getElem_mem _)⟩, List.ofFn_getElem.symm⟩
  have h := integral_vertexClass_line (g := g) (r := r) w hs (by
    rw [hr, List.sum_ofFn, List.length_ofFn, add_assoc])
  rw [coeff_transitiveSeries_ofFn, List.map_ofFn, List.map_ofFn, List.prod_ofFn]
  exact h

/-- A cover of the line of degree `k`, in terms of its two ends. -/
theorem coverClass_line {t : ℂ} (ht : t ≠ 0) {k : ℕ} (hk : 0 < k) :
    coverClass t ![t] ![2] k =
      (k : ℂ) ^ k / ((k ! : ℂ) * t ^ k) * ((k : ℂ) ^ k / ((k ! : ℂ) * (-t) ^ k)) := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have h1 : ∏ m ∈ (Icc 0 (2 * (k : ℤ))).filter fun m : ℤ => t - m * (t / k) ≠ 0, (t - m * (t / k)) =
      ∏ m ∈ range (k + (k + 1)), if m = k then 1 else ((k : ℂ) - m) * (t / k) := by
    rw [prod_filter]
    refine prod_nbij' Int.toNat Nat.cast (fun m hm => ?_) (fun m hm => ?_) (fun m hm => ?_)
      (fun m _ => Int.toNat_natCast m) fun m hm => ?_
    · have := mem_Icc.1 hm
      exact mem_range.2 (by omega)
    · have := mem_range.1 hm
      exact mem_Icc.2 (by omega)
    · exact Int.toNat_of_nonneg (mem_Icc.1 hm).1
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (mem_Icc.1 hm).1
      have h : t - ((n : ℤ) : ℂ) * (t / k) = ((k : ℂ) - n) * (t / k) := by
        push_cast
        field_simp
      rw [h, Int.toNat_natCast]
      by_cases hn : n = k
      · simp [hn]
      · rw [if_neg hn, if_pos]
        exact mul_ne_zero (sub_ne_zero.2 (Nat.cast_injective.ne (Ne.symm hn))) (div_ne_zero ht hk')
  have hx (x : ℂ) : ∏ m ∈ range k, (((m + 1 : ℕ) : ℂ) * x) = k ! * x ^ k := by
    rw [prod_mul_distrib, ← Nat.cast_prod, prod_range_add_one_eq_factorial, prod_const, card_range]
  have h2 : ∏ m ∈ range k, (if m = k then 1 else ((k : ℂ) - m) * (t / k)) = k ! * (t / k) ^ k := by
    rw [← hx, ← prod_range_reflect]
    refine prod_congr rfl fun m hm => ?_
    have hm := mem_range.1 hm
    rw [if_neg (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_succ]
    push_cast
    ring
  have h3 : ∏ m ∈ range (k + 1), (if k + m = k then 1 else ((k : ℂ) - (k + m : ℕ)) * (t / k)) =
      k ! * (-t / k) ^ k := by
    rw [prod_range_succ', if_pos (add_zero k), mul_one, ← hx]
    refine prod_congr rfl fun m _ => ?_
    rw [if_neg (by omega)]
    push_cast
    ring
  rw [coverClass_eq_prod, Fin.prod_univ_one]
  simp only [Matrix.cons_val_fin_one]
  rw [h1, prod_range_add, h2, h3, Ioo_eq_empty (by omega), prod_empty, div_pow, div_pow]
  field_simp

end GromovWitten
