/-
The normalisations of the symplectic form that have a prequantum line bundle.
-/
import Canon.Lemmas.FurtherNotions.PrequantumIntegrality.Torus
import Canon.Lemmas.FurtherNotions.PrequantumIntegrality.TwistSphere

/-!
# The normalisations of the symplectic form that have a prequantum line bundle

Let `K` times the pairing of Atiyah and Bott be the Chern form of a circle bundle with connection
over the irreducible locus of the moduli space of flat `SU(n)`-connections with central holonomy
`exp(2πid/n)`.  The areas of the spheres of representations are integers, and those of diagonal
twists are `Ke / 2n` for the integers `e` that are congruent to `-d` modulo `n`.  So `K` is a
multiple of `2n / gcd(n, d)`, the number in `QuantumRep.SUn.PrequantumModuli`.

## Main results

* `Supplements.exists_isSphere`: spheres of representations of known area.
* `FurtherNotions.PrequantumIntegrality.exists_eq_mul_ampleMultiple`: the possible factors `K`.
* `FurtherNotions.PrequantumIntegrality.ne_one_of_hasCurvatureForm`: the pairing itself is the Chern
  form of no line bundle.
-/

open FurtherTheory.Faithful FlatConnection Matrix QuantumRep.SUn
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions.PrequantumIntegrality

section Diagonal

variable {g n : ℕ} [NeZero n]

/-- The diagonal elements do not see constants. -/
theorem torusVec_const (c : ℝ) : torusVec (fun _ : Fin n => c) = 0 := by
  refine Subtype.ext ((coe_torusVec _).trans ?_)
  simp [NeZero.ne (n : ℝ)]

/-- The exponential of a diagonal element with integral entries is central. -/
theorem suExp_torusVec_intCast (x : Fin n → ℤ) :
    suExp (torusVec fun j => (x j : ℝ)) = (specialUnitaryCentre n (-(∑ j, x j : ℤ) : ℤ)).1 := by
  obtain ⟨k, hk⟩ : (n : ℤ) ∣ ∑ j, x j + (ZMod.val ((-(∑ j, x j) : ℤ) : ZMod n) : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  refine Subtype.ext ((coe_suExp_torusVec _).trans ?_)
  change _ = Complex.exp _ • (1 : Matrix (Fin n) (Fin n) ℂ)
  rw [smul_one_eq_diagonal]
  congr 1
  funext j
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨x j - k, ?_⟩
  have h : ∑ j, (x j : ℝ) + (ZMod.val ((-(∑ j, x j) : ℤ) : ZMod n) : ℝ) = n * k := by
    exact_mod_cast hk
  rw [eq_sub_of_add_eq h]
  push_cast
  field_simp [NeZero.ne (n : ℂ)]
  ring

/-- The fractions `j / n`. -/
def fraction (j : Fin n) : ℝ := j.val / n

/-- The fractions under rotation. -/
theorem fraction_sub_fraction (j : Fin n) :
    fraction j - fraction (j + 1) = (Pi.single (-1) 1 : Fin n → ℝ) j - 1 / n := by
  have h1 : (j + 1).val = (j.val + 1) % n := by simp [Fin.val_add]
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  by_cases h : j = -1
  · have h2 : j + 1 = 0 := by rw [h, neg_add_cancel]
    have h3 : (j.val : ℝ) + 1 = n := by
      rw [h2, Fin.val_zero] at h1
      exact_mod_cast Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero _)
        (Nat.dvd_of_mod_eq_zero h1.symm) (by omega)
    rw [fraction, fraction, h2, Fin.val_zero, h, Pi.single_eq_same, ← h, eq_sub_of_add_eq h3]
    field_simp
    simp
  · have h2 : j.val + 1 < n := (Nat.succ_le_of_lt j.2).lt_of_ne fun h2 =>
      h (eq_neg_of_add_eq_zero_left (Fin.ext (by rw [h1, ← Nat.succ_eq_add_one, h2]; simp)))
    rw [fraction, fraction, h1, Nat.mod_eq_of_lt h2, Pi.single_eq_of_ne h]
    push_cast
    ring

/-- A diagonal element that is fixed by the rotation of the entries vanishes. -/
theorem torusVec_eq_zero {y : Fin n → ℝ} (hy : torusVec (y ∘ Equiv.addRight 1) = torusVec y) :
    torusVec y = 0 := by
  have h1 : ∀ j, y (j + 1) = y j := fun j => by
    have h2 := mul_left_cancel₀ Real.two_pi_pos.ne' (Complex.ofReal_injective (mul_right_cancel₀
      Complex.I_ne_zero (congrFun (diagonal_injective (congrArg Subtype.val hy)) j)))
    simp only [Function.comp_apply] at h2
    rw [Equiv.sum_comp (Equiv.addRight (1 : Fin n)) y] at h2
    exact sub_left_injective h2
  have h2 : ∀ j, y j = y 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    refine Fin.induction rfl fun j hj => ?_
    rw [← hj, ← h1 j.castSucc, Fin.coeSucc_eq_succ]
  rw [funext h2, torusVec_const]

/-- The multiples of the fractions by a number that is prime to `n` are distinct modulo `1`. -/
theorem injective_exp_fraction {e : ℤ} (he : IsCoprime e n) : Function.Injective fun j : Fin n =>
    Complex.exp ((2 * Real.pi * (e * fraction j) : ℝ) * Complex.I) := fun i j hij => by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hij
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  have h1 : (e : ℝ) * (i.val - j.val) = m * n := by
    have h2 : 2 * Real.pi * (e * fraction i) = 2 * Real.pi * (e * fraction j + m) := by
      refine Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (hm.trans ?_))
      push_cast
      ring
    have h3 := mul_left_cancel₀ Real.two_pi_pos.ne' h2
    rw [fraction, fraction] at h3
    field_simp at h3
    linarith
  have h2 : (n : ℤ) ∣ i.val - j.val := he.symm.dvd_of_dvd_mul_left ⟨m, by
    rw [mul_comm (n : ℤ)]
    exact_mod_cast h1⟩
  exact Fin.ext (by exact_mod_cast sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h2 (by
    rw [abs_lt]
    omega)))

/-- **The representations of the sphere are irreducible.** -/
theorem isIrreducible_twistTuple (hg : 2 ≤ g) {e : ℤ} (he : 3 ≤ g ∨ IsCoprime e n) {Z : suAlgebra n}
    (hZ : ∀ x, suAd n (suExp Z) (torusVec x) = torusVec (x ∘ Equiv.addRight 1)) (x : Fin n → ℝ)
    (y : ℝ × ℝ) : IsIrreducible (twistTuple g (torusVec ((e : ℝ) • fraction)) Z (torusVec x)
      (torusVec fraction) y) := by
  refine (isIrreducible_iff (NeZero.pos n) _).2 fun B hB => ?_
  set A : suAlgebra n := torusVec ((e : ℝ) • fraction) with hA
  set u := suExp (y.2 • torusVec x) with hu
  have h0 : suAd n (u * suExp (step 1 y.1 • A) * u⁻¹) B = B := hB (⟨0, by omega⟩, 0)
  have h0' : suAd n (u * suExp (step 0 y.1 • Z) * u⁻¹) B = B := hB (⟨0, by omega⟩, 1)
  have h1 : suAd n (suExp ((1 - step 1 y.1) • A)) B = B := hB (⟨1, hg⟩, 0)
  have h1' : suAd n (suExp ((1 - step 2 y.1) • Z)) B = B := hB (⟨1, hg⟩, 1)
  -- the element is diagonal
  obtain ⟨b, rfl⟩ : ∃ b, torusVec b = B := by
    rcases he with he | he
    · have h2 : suAd n (suExp (torusVec fraction)) B = B := hB (⟨2, he⟩, 0)
      refine exists_eq_torusVec ?_ h2
      simpa using injective_exp_fraction (n := n) isCoprime_one_left
    · refine exists_eq_torusVec (injective_exp_fraction he) ?_
      have h2 : suExp A = u * suExp (step 1 y.1 • A) * u⁻¹ * suExp ((1 - step 1 y.1) • A) := by
        rw [(commute_suExp (((commute_torusVec _ _).smul_left _).smul_right _)).eq,
          mul_inv_cancel_right, ← suExp_add (((Commute.refl _).smul_left _).smul_right _),
          ← add_smul, add_sub_cancel, one_smul]
      exact (congrArg (suAd n · B) h2).trans (by rw [map_mul, Module.End.mul_apply, h1, h0])
  -- it is fixed by the rotation of the entries
  have h2 : ∀ c, suAd n u (torusVec c) = torusVec c := fun c => by
    rw [hu, ← map_smul, suAd_torusVec]
  have h3 : suAd n u⁻¹ (torusVec b) = torusVec b := by
    conv_lhs => rw [← h2 b]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  refine torusVec_eq_zero ?_
  rcases step_one_eq_zero_or y.1 with h | h
  · rw [← hZ]
    rwa [(step_one_eq_one_or y.1).resolve_left (by simp [h]), sub_zero, one_smul] at h1'
  · rwa [h, one_smul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h3, hZ, h2]
      at h0'

/-- If `Ke / 2n` is an integer for the integers `e` that are congruent to `-d` modulo `n`, then `K`
is an integral multiple of `2n / gcd(n, d)`. -/
theorem _root_.Supplements.exists_eq_mul_of_forall {n : ℕ} [NeZero n] {d : ZMod n} {K : ℝ}
    (h : ∀ k : ℤ, ∃ m : ℤ, K * (-d.val + k * n : ℤ) = 2 * n * m) :
    ∃ m : ℤ, K = 2 * ampleMultiple n d * m := by
  obtain ⟨m₀, h0⟩ := h 0
  obtain ⟨m₁, h1⟩ := h 1
  have hn' : (n : ℝ) ≠ 0 := NeZero.ne _
  push_cast at h0 h1
  have hK : K = 2 * (m₁ - m₀ : ℤ) := mul_right_cancel₀ hn' (by
    push_cast
    linarith)
  have h2 : (n : ℤ) ∣ d.val * (m₁ - m₀) := ⟨-m₀, by
    rw [hK] at h0
    have h3 : (d.val : ℝ) * (m₁ - m₀) = n * -m₀ := by
      push_cast at h0
      linarith
    exact_mod_cast h3⟩
  have h3 : ampleMultiple n d ∣ (m₁ - m₀).natAbs := by
    refine (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _)
      (Nat.gcd_pos_of_pos_left _ (NeZero.pos n))).2 (dvd_gcd_mul_of_dvd_mul ?_)
    rw [← Int.natAbs_natCast d.val, ← Int.natAbs_mul]
    exact Int.natCast_dvd.1 h2
  obtain ⟨m, hm⟩ := Int.natCast_dvd.2 h3
  exact ⟨m, by rw [hK, hm]; push_cast; ring⟩

end Diagonal

section Bundle

variable {g n : ℕ} {d : ZMod n}
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] {K : ℝ}
  {Ω : Π m : irreducibleModuli g n d, TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ]
    TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ] ℝ}
  (hA : IsModuliAtlas g n d) (hΩ : IsAtiyahBottForm K Ω) (hg : 2 ≤ g) (hn : 2 ≤ n)
include hA hΩ hg hn

/-- **The spheres of diagonal twists.** -/
theorem _root_.Supplements.exists_isSphere [NeZero n] {e : ℤ} (he : (e : ZMod n) = -d)
    (hed : 3 ≤ g ∨ IsCoprime e n) : ∃ f : ℝ × ℝ → irreducibleModuli g n d,
      Supplements.IsSphere (E := EuclideanSpace ℝ (Fin (moduliDim g n))) (fun m v w => Ω m v w) f
        (-(K * e / (2 * n))) := by
  obtain ⟨Z, hZ⟩ := exists_suAd_torusVec (Equiv.addRight (1 : Fin n))
  set A : suAlgebra n := torusVec ((e : ℝ) • fraction) with hA'
  have hL : A - suAd n (suExp Z) A = torusVec fun j => ((Pi.single (-1) e : Fin n → ℤ) j : ℝ) := by
    have h1 : (e : ℝ) • fraction - ((e : ℝ) • fraction) ∘ Equiv.addRight (1 : Fin n) =
        (fun j => ((Pi.single (-1) e : Fin n → ℤ) j : ℝ)) - fun _ => (e / n : ℝ) := by
      funext j
      have h2 : ((Pi.single (-1) e : Fin n → ℤ) j : ℝ) = e * (Pi.single (-1) 1 : Fin n → ℝ) j := by
        simp [Pi.single_apply]
      have h3 : (e : ℝ) * fraction j - e * fraction (j + 1) =
          ((Pi.single (-1) e : Fin n → ℤ) j : ℝ) - e / n := by
        rw [← mul_sub, fraction_sub_fraction, h2]
        ring
      exact h3
    rw [hA', hZ, ← map_sub, h1, map_sub, torusVec_const, sub_zero]
  have hX := suExp_torusVec_intCast (Pi.single 0 1 : Fin n → ℤ)
  obtain ⟨f, hf⟩ := Supplements.exists_isSphere_of_twistTuple hA hΩ hg (A := A) (Z := Z)
    (X := torusVec fun j => ((Pi.single 0 1 : Fin n → ℤ) j : ℝ)) (Y := torusVec fraction)
    (by rw [hZ]; exact commute_torusVec _ _) (by rw [hL]; exact commute_torusVec _ _)
    (by rw [hX]; exact Subtype.prop _) (commute_torusVec _ _)
    (by
      rw [hL, suExp_torusVec_intCast, Finset.sum_pi_single']
      simp [he]) (isIrreducible_twistTuple hg hed hZ _)
  refine ⟨f, ?_⟩
  have h0 : ∀ j : Fin n, ((Pi.single (-1) e : Fin n → ℤ) j : ℝ) *
      ((Pi.single 0 1 : Fin n → ℤ) j : ℝ) = 0 := fun j => by
    have h1 : (-1 : Fin n) ≠ 0 := fun h1 => by
      simpa [Fin.val_one', Nat.mod_eq_of_lt hn] using congrArg Fin.val (neg_eq_zero.1 h1)
    rcases eq_or_ne j 0 with rfl | hj
    · simp [h1.symm]
    · simp [hj]
  convert hf using 1
  rw [hL, suForm_torusVec, Finset.sum_eq_zero fun j _ => h0 j, ← Int.cast_sum, ← Int.cast_sum,
    Finset.sum_pi_single', Finset.sum_pi_single', if_pos (Finset.mem_univ _),
    if_pos (Finset.mem_univ _)]
  have hn' : (n : ℝ) ≠ 0 := NeZero.ne _
  field_simp
  push_cast
  ring

variable {P : Type*} [TopologicalSpace P]
  [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n + 1))) P]
  [IsManifold (𝓡 (moduliDim g n + 1)) ∞ P] [MulAction Circle P] {π : P → irreducibleModuli g n d}
  {θ : Π p : P, TangentSpace (𝓡 (moduliDim g n + 1)) p →L[ℝ] ℝ}
  (h : IsCircleConnection (E := EuclideanSpace ℝ (Fin (moduliDim g n)))
    (fun (t : ℝ) (p : P) => Circle.exp t • p) π θ) (hπ : Function.Surjective π)
  (hc : HasCurvatureForm (𝓡 (moduliDim g n + 1)) θ fun p v w => Ω (π p)
    (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) π p v)
    (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) π p w))
include h hπ hc

/-- The area of one sphere. -/
theorem exists_mul_eq [NeZero n] {e : ℤ} (he : (e : ZMod n) = -d) (hed : 3 ≤ g ∨ IsCoprime e n) :
    ∃ m : ℤ, K * e = 2 * n * m := by
  obtain ⟨f, hf⟩ := Supplements.exists_isSphere hA hΩ hg hn he hed
  obtain ⟨m, hm⟩ := hf.exists_int h (by simp) hπ hc
  have hn' : (n : ℝ) ≠ 0 := NeZero.ne _
  refine ⟨-m, ?_⟩
  field_simp at hm
  push_cast
  linarith

/-- **The normalisations of the symplectic form that have a prequantum line bundle**: if `K` times
the pairing of Atiyah and Bott is the Chern form of a circle bundle with connection over the
irreducible locus, then `K` is an integral multiple of `2n / gcd(n, d)`. -/
theorem exists_eq_mul_ampleMultiple (hd : 3 ≤ g ∨ n.Coprime d.val) :
    ∃ m : ℤ, K = 2 * ampleMultiple n d * m := by
  have : NeZero n := ⟨by omega⟩
  exact Supplements.exists_eq_mul_of_forall fun k =>
    exists_mul_eq hA hΩ hg hn h hπ hc (by simp) (hd.imp_right fun hd =>
      ((Nat.isCoprime_iff_coprime.2 hd.symm).neg_left).add_mul_right_left k)

/-- **The pairing of Atiyah and Bott itself is no Chern form**: over the irreducible locus no circle
bundle with connection has the curvature `(√-1/2π)F = ∫{φ₁ ∧ φ₂}`. -/
theorem ne_one_of_hasCurvatureForm (hd : 3 ≤ g ∨ n.Coprime d.val) : K ≠ 1 := fun hK => by
  obtain ⟨m, hm⟩ := exists_eq_mul_ampleMultiple hA hΩ hg hn h hπ hc hd
  rw [hK, mul_assoc] at hm
  have h1 : (1 : ℤ) = 2 * (ampleMultiple n d * m) := by exact_mod_cast hm
  omega

end Bundle

end FurtherNotions.PrequantumIntegrality
