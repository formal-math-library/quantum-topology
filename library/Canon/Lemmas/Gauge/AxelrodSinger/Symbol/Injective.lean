/-
A homogeneous symbol killed by the Dirac operator is zero.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Symbol.Dirac

/-!
# Injectivity of the Dirac operator on symbols

At a fixed parameter every symbol of degree `m` is one product `r ^ N • h`.  If `D` kills it, so
does the Laplacian, so `h` is a multiple of `r ^ 2 Δ h` and the degree of `h` drops by two, while
in degree zero the symbol `D (r ^ N c)` is `N r ^ (N - 2)` times Clifford multiplication of `c` by
an invertible vector.  Hence `D` is injective on the symbols of degree `m > 1 - n`.

## Main results

* `Gauge.Symbol.IsSymbol.exists_eq_zpow_smul`: a symbol is a single product.
* `Gauge.Symbol.IsSymbol.eq_zero_of_dirac_eq_zero`: injectivity at one parameter.
* `Gauge.Symbol.IsSymbol.eq_of_dirac_eq`: uniqueness of the solution of `D E = R`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Gauge.Symbol

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {U : Set Y} {g G : Y → Fin n → Fin n → ℝ}

/-- Even powers of the radius keep polynomial symbols. -/
theorem IsPolySymbol.radius_pow_smul (hg : IsFrozenMetric U g G) {d : ℕ}
    {h : Y → EuclideanSpace ℝ (Fin n) → W} (hh : IsPolySymbol U d h) (k : ℕ) :
    IsPolySymbol U (d + 2 * k) fun y z => radius g y z ^ (2 * k) • h y z := by
  induction k with
  | zero => simpa using hh
  | succ k ih =>
    rw [show d + 2 * (k + 1) = d + 2 * k + 2 by ring]
    exact (ih.quadratic_smul (a := fun i j y => g y i j) hg.smooth).congr fun y hy z => by
      have hq : (∑ i, ∑ j, g y i j * z i * z j) = radius g y z ^ 2 := (hg.radius_sq hy z).symm
      rw [hq, smul_smul]
      ring_nf

/-- **A symbol is one odd power of the radius times a polynomial symbol.** -/
theorem IsSymbol.exists_eq_zpow_smul (hg : IsFrozenMetric U g G) {m : ℤ}
    {F : Y → EuclideanSpace ℝ (Fin n) → W} (hF : IsSymbol U g m F) :
    ∃ (N : ℤ) (d : ℕ) (h : Y → EuclideanSpace ℝ (Fin n) → W), IsPolySymbol U d h ∧ Odd N ∧
      (d : ℤ) + N = m ∧ ∀ y ∈ U, ∀ z, z ≠ 0 → F y z = radius g y z ^ N • h y z := by
  induction hF with
  | zero =>
    rcases Int.even_or_odd m with he | ho
    · exact ⟨m - 1 - 2 * m.natAbs, 1 + 2 * m.natAbs, fun _ _ => 0, .zero _,
        (he.sub_odd odd_one).sub_even (even_two_mul _), by push_cast; ring, fun y _ z _ => by simp⟩
    · exact ⟨m - 2 * m.natAbs, 2 * m.natAbs, fun _ _ => 0, .zero _,
        ho.sub_even (even_two_mul _), by push_cast; ring, fun y _ z _ => by simp⟩
  | @term N d h hh hN hd => exact ⟨N, d, h, hh, hN, hd, fun y _ z _ => rfl⟩
  | @add F F' _ _ ih ih' =>
    obtain ⟨N, d, h, hh, hN, hd, he⟩ := ih
    obtain ⟨N', d', h', hh', hN', hd', he'⟩ := ih'
    have key : ∀ (N N' : ℤ) (d d' : ℕ) (h h' : Y → EuclideanSpace ℝ (Fin n) → W),
        IsPolySymbol U d h → IsPolySymbol U d' h' → Odd N → Odd N' → (d : ℤ) + N = m →
        (d' : ℤ) + N' = m → N ≤ N' → ∃ q, IsPolySymbol U d q ∧ ∀ y ∈ U, ∀ z, z ≠ 0 →
          radius g y z ^ N • h y z + radius g y z ^ N' • h' y z =
            radius g y z ^ N • q y z := by
      intro N N' d d' h h' hh hh' hN hN' hd hd' hle
      obtain ⟨a, rfl⟩ := hN
      obtain ⟨b, rfl⟩ := hN'
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - a by omega)
      have hdk : d' + 2 * k = d := by omega
      refine ⟨fun y z => h y z + radius g y z ^ (2 * k) • h' y z,
        hh.add (hdk ▸ hh'.radius_pow_smul hg k), fun y hy z hz => ?_⟩
      have hp : radius g y z ^ (2 * b + 1) =
          radius g y z ^ (2 * a + 1) * radius g y z ^ (2 * k) := by
        rw [← zpow_natCast (radius g y z) (2 * k), ← zpow_add₀ (hg.radius_pos hy hz).ne']
        congr 1
        push_cast
        omega
      rw [hp, smul_add, mul_smul]
    rcases le_total N N' with hle | hle
    · obtain ⟨q, hq, hq'⟩ := key N N' d d' h h' hh hh' hN hN' hd hd' hle
      exact ⟨N, d, q, hq, hN, hd, fun y hy z hz => by
        show F y z + F' y z = _
        rw [he y hy z hz, he' y hy z hz, hq' y hy z hz]⟩
    · obtain ⟨q, hq, hq'⟩ := key N' N d' d h' h hh' hh hN' hN hd' hd hle
      exact ⟨N', d', q, hq, hN', hd', fun y hy z hz => by
        show F y z + F' y z = _
        rw [he y hy z hz, he' y hy z hz, add_comm, hq' y hy z hz]⟩
  | @congr F F' _ hFF ih =>
    obtain ⟨N, d, h, hh, hN, hd, he⟩ := ih
    exact ⟨N, d, h, hh, hN, hd, fun y hy z hz => (hFF y hy z hz).symm.trans (he y hy z hz)⟩

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- The Dirac operator at a point sees a map only off the origin. -/
theorem dirac_congr {A : Fin n → Y → W →L[ℝ] W} {F F' : Y → EuclideanSpace ℝ (Fin n) → W}
    {y : Y} (he : ∀ w, w ≠ 0 → F y w = F' y w) {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    dirac A F y z = dirac A F' y z := by
  simp only [dirac]
  rw [Filter.EventuallyEq.fderiv_eq
    (Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hz) fun w hw => he w hw)]

/-- A product `r ^ N • h` killed by `D` is zero if `d + N > 1 - n`. -/
theorem zpow_smul_eq_zero_of_dirac_eq_zero (hg : IsFrozenMetric U g G)
    {A : Fin n → Y → W →L[ℝ] W}
    (hcl : ∀ y ∈ U, ∀ i j w, A i y (A j y w) + A j y (A i y w) = (-2 * G y i j) • w) {y : Y}
    (hy : y ∈ U) {d : ℕ} {N : ℤ} {h : Y → EuclideanSpace ℝ (Fin n) → W}
    (hh : IsPolySymbol U d h) (hN : Odd N) (hm : 1 - (n : ℤ) < d + N)
    (h0 : ∀ z, z ≠ 0 → dirac A (fun y z => radius g y z ^ N • h y z) y z = 0)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) : radius g y z ^ N • h y z = 0 := by
  induction d using Nat.strong_induction_on generalizing N h z with
  | _ d ih =>
    have hN0 : N ≠ 0 := fun h => by simp [h] at hN
    have hr : radius g y z ≠ 0 := (hg.radius_pos hy hz).ne'
    have hsym : IsSymbol U g ((d : ℤ) + N) fun y z => radius g y z ^ N • h y z :=
      .term hh hN rfl
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · set b : Fin n → ℝ := fun i => pairing g y z (EuclideanSpace.single i 1)
      set K : W →L[ℝ] W := ∑ i, b i • A i y
      have hK : K (h y z) = 0 := by
        have h1 := h0 z hz
        have hd1 : ∀ i, fderiv ℝ (fun w => radius g y w ^ N • h y w) z
            (EuclideanSpace.single i 1) = ((N : ℝ) * radius g y z ^ (N - 2) * b i) • h y z :=
          fun i => by
            rw [fderiv_fun_smul (hg.fderiv_radius_zpow hy hz N).1 (hh.differentiableAt_snd hy z),
              hh.fderiv_snd_eq_zero hy]
            simp [(hg.fderiv_radius_zpow hy hz N).2, b]
        simp only [dirac, hd1, map_smul] at h1
        refine smul_right_injective W
          (mul_ne_zero (Int.cast_ne_zero.2 hN0) (zpow_ne_zero (N - 2) hr)) ?_
        simpa [K, Finset.smul_sum, smul_smul] using h1
      have hKK : (2 : ℝ) • K (K (h y z)) = (-2 * pairing g y z z) • h y z := by
        have hexp : K (K (h y z)) = ∑ i, ∑ j, (b i * b j) • A i y (A j y (h y z)) := by
          simp [K, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
        calc (2 : ℝ) • K (K (h y z))
            = ∑ i, ∑ j, (b i * b j) • (A i y (A j y (h y z)) + A j y (A i y (h y z))) := by
              rw [two_smul, hexp]
              conv_lhs => arg 2; rw [Finset.sum_comm]
              simp only [smul_add, Finset.sum_add_distrib]
              exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                rw [mul_comm])
          _ = (-2 * ∑ i, ∑ j, G y i j * (b i * b j)) • h y z := by
              simp only [hcl y hy, Finset.mul_sum, Finset.sum_smul, smul_smul]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring_nf
          _ = (-2 * pairing g y z z) • h y z := by
              have : ∀ i, ∑ j, G y i j * (b i * b j) = b i * z i := fun i => by
                rw [← hg.sum_inv_mul_pairing hy z i, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
              rw [Finset.sum_congr rfl fun i _ => this i]
              simp only [b, pairing_single, Finset.sum_mul]
              rw [Finset.sum_comm]
              rfl
      rw [hK, map_zero, smul_zero] at hKK
      rw [(smul_eq_zero.1 hKK.symm).resolve_left
        (mul_ne_zero (by norm_num) (hg.pairing_self_pos hy hz).ne'), smul_zero]
    · set a : ℝ := (N : ℝ) * (N + n - 2 + 2 * d) with ha
      have ha0 : a ≠ 0 := by
        refine mul_ne_zero (Int.cast_ne_zero.2 hN0) ?_
        exact_mod_cast (by omega : N + (n : ℤ) - 2 + 2 * (d : ℤ) ≠ 0)
      have hstep : ∀ w, w ≠ 0 → radius g y w ^ N • h y w =
          radius g y w ^ (N + 2) • (-a⁻¹) • laplace G h y w := fun w hw => by
        have hl : laplace G (fun y z => radius g y z ^ N • h y z) y w = 0 := by
          rw [← neg_eq_zero, ← dirac_dirac hg hcl hsym hy hw,
            dirac_congr (F' := fun _ _ => 0) h0 hw]
          simp [dirac]
        rw [laplace_radius_zpow_smul hg hh N hy hw, ← ha] at hl
        have hrw : radius g y w ≠ 0 := (hg.radius_pos hy hw).ne'
        have hh' : (a * radius g y w ^ (N - 2)) • h y w =
            -(radius g y w ^ N • laplace G h y w) := eq_neg_of_add_eq_zero_left hl
        have := congrArg ((a⁻¹ * radius g y w ^ (2 : ℤ)) • ·) hh'
        simp only [smul_neg, smul_smul] at this
        rw [show a⁻¹ * radius g y w ^ (2 : ℤ) * (a * radius g y w ^ (N - 2)) =
          radius g y w ^ N by
            rw [show N = 2 + (N - 2) by ring, zpow_add₀ hrw, show 2 + (N - 2) - 2 = N - 2 by ring]
            field_simp] at this
        rw [this, smul_smul, ← neg_smul, zpow_add₀ hrw]
        ring_nf
      rcases Nat.lt_or_ge d 2 with h2 | h2
      · rw [hstep z hz, hh.laplace_eq_zero (by omega) hy, smul_zero, smul_zero]
      · rw [hstep z hz]
        refine ih (d - 2) (by omega)
          ((hh.laplace hg).smul (contDiffOn_const (c := -a⁻¹)))
          (hN.add_even even_two) (by omega) (fun w hw => ?_) hz
        rw [← dirac_congr (F := fun y z => radius g y z ^ N • h y z) hstep hw]
        exact h0 w hw

/-- **The Dirac operator is injective on the symbols of degree `m > 1 - n`, at each parameter.** -/
theorem IsSymbol.eq_zero_of_dirac_eq_zero (hg : IsFrozenMetric U g G)
    {A : Fin n → Y → W →L[ℝ] W}
    (hcl : ∀ y ∈ U, ∀ i j w, A i y (A j y w) + A j y (A i y w) = (-2 * G y i j) • w) {m : ℤ}
    (hm : 1 - (n : ℤ) < m) {F : Y → EuclideanSpace ℝ (Fin n) → W} (hF : IsSymbol U g m F) {y : Y}
    (hy : y ∈ U) (h0 : ∀ z, z ≠ 0 → Gauge.Symbol.dirac A F y z = 0)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) : F y z = 0 := by
  obtain ⟨N, d, h, hh, hN, hd, he⟩ := hF.exists_eq_zpow_smul hg
  rw [he y hy z hz]
  exact zpow_smul_eq_zero_of_dirac_eq_zero hg hcl hy hh hN (hd ▸ hm)
    (fun w hw => by rw [← dirac_congr (he y hy) hw]; exact h0 w hw) hz

/-- Two symbols of degree `m > 1 - n` with the same image under the Dirac operator at `y` are
equal there. -/
theorem IsSymbol.eq_of_dirac_eq (hg : IsFrozenMetric U g G) {A : Fin n → Y → W →L[ℝ] W}
    (hcl : ∀ y ∈ U, ∀ i j w, A i y (A j y w) + A j y (A i y w) = (-2 * G y i j) • w) {m : ℤ}
    (hm : 1 - (n : ℤ) < m) {F F' : Y → EuclideanSpace ℝ (Fin n) → W} (hF : IsSymbol U g m F)
    (hF' : IsSymbol U g m F') {y : Y} (hy : y ∈ U)
    (h0 : ∀ z, z ≠ 0 → Gauge.Symbol.dirac A F y z = Gauge.Symbol.dirac A F' y z)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) : F y z = F' y z := by
  refine sub_eq_zero.1 ((hF.sub hF').eq_zero_of_dirac_eq_zero hg hcl hm hy (fun w hw => ?_) hz)
  rw [← sub_eq_zero.2 (h0 w hw)]
  simp only [Gauge.Symbol.dirac, ← Finset.sum_sub_distrib, ← map_sub]
  rw [fderiv_fun_sub (hF.differentiableAt_snd hg hy hw) (hF'.differentiableAt_snd hg hy hw)]
  rfl

end Gauge.Symbol
