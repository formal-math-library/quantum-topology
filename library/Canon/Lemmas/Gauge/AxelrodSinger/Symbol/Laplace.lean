/-
The constant coefficient Laplacian on homogeneous symbols.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Symbol.Basic

/-!
# The Laplacian on symbols

The operator `∑ G y i j ∂ᵢ ∂ⱼ` of an inner product with inverse coefficients `G y` lowers the
degree of symbols by two and has a right inverse on every degree `m > -n`: for a polynomial `h`
of degree `d` one has
`Δ (r ^ (N + 2) h) = (N + 2) (2 d + N + n) r ^ N h + r ^ (N + 2) Δ h`, and neither factor vanishes
for odd `N` with `d + N = m`.  So no logarithm enters.

## Main definitions

* `Gauge.Symbol.laplace G F`: the Laplacian in the vector variable.

## Main results

* `Gauge.Symbol.IsSymbol.laplace`: the Laplacian lowers the degree by two.
* `Gauge.Symbol.laplace_radius_zpow_smul`: the formula above.
* `Gauge.Symbol.IsSymbol.exists_laplace_eq`: the right inverse.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Gauge.Symbol

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {U : Set Y} {g G : Y → Fin n → Fin n → ℝ}

/-- The Laplacian `∑ G y i j ∂ᵢ ∂ⱼ` in the vector variable. -/
def laplace (G : Y → Fin n → Fin n → ℝ) (F : Y → EuclideanSpace ℝ (Fin n) → W) (y : Y)
    (z : EuclideanSpace ℝ (Fin n)) : W :=
  ∑ i, ∑ j, G y i j • fderiv ℝ (fun w => fderiv ℝ (F y) w (EuclideanSpace.single j 1)) z
    (EuclideanSpace.single i 1)

/-- A linear map on the vectors is determined by its values at the coordinate vectors. -/
theorem map_eq_sum_single (L : EuclideanSpace ℝ (Fin n) →L[ℝ] W) (z : EuclideanSpace ℝ (Fin n)) :
    L z = ∑ i, z i • L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z]
  simp

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- The form with a coordinate vector. -/
theorem pairing_single (g : Y → Fin n → Fin n → ℝ) (y : Y) (z : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : pairing g y z (EuclideanSpace.single j 1) = ∑ a, g y a j * z a := by
  simp [pairing]

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- The derivative of the form with a fixed second vector. -/
theorem hasFDerivAt_pairing (g : Y → Fin n → Fin n → ℝ) (y : Y)
    (z v : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun w => pairing g y w v) z ∧
      ∀ u, fderiv ℝ (fun w => pairing g y w v) z u = pairing g y u v := by
  have h : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => ∑ i, ∑ j, g y i j * w i * v j)
      (∑ i, ∑ j, v j • g y i j • EuclideanSpace.proj (𝕜 := ℝ) i) z :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul (g y i j)).mul_const (v j)
  refine ⟨h.differentiableAt, fun u => ?_⟩
  rw [show fderiv ℝ (fun w => pairing g y w v) z = _ from h.fderiv]
  simp only [pairing, sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

namespace IsFrozenMetric

/-- The inverse applied to the covector of a vector gives the vector back. -/
theorem sum_inv_mul_pairing (hg : IsFrozenMetric U g G) {y : Y} (hy : y ∈ U)
    (z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ∑ i, G y j i * pairing g y z (EuclideanSpace.single i 1) = z j := by
  simp only [pairing_single, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ a, ∑ i, G y j i * (g y a i * z a) = ∑ a, (∑ i, G y j i * g y i a) * z a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [hg.symm y hy a i]; ring
    _ = z j := by simp [hg.inv y hy]

/-- The trace of the product of the inverse with the form is the dimension. -/
theorem sum_inv_mul (hg : IsFrozenMetric U g G) {y : Y} (hy : y ∈ U) :
    ∑ i, ∑ j, G y i j * g y i j = n := by
  calc ∑ i, ∑ j, G y i j * g y i j = ∑ i, ∑ j, G y i j * g y j i :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hg.symm y hy i j]
    _ = n := by simp [hg.inv y hy]

end IsFrozenMetric

/-- The Laplacian lowers the degree of a polynomial symbol by two. -/
theorem IsPolySymbol.laplace (hg : IsFrozenMetric U g G) {d : ℕ}
    {h : Y → EuclideanSpace ℝ (Fin n) → W} (hh : IsPolySymbol U d h) :
    IsPolySymbol U (d - 2) (Gauge.Symbol.laplace G h) := by
  refine IsPolySymbol.sum _ fun i _ => IsPolySymbol.sum _ fun j _ => ?_
  exact (((hh.deriv_snd (EuclideanSpace.single j 1)).deriv_snd (EuclideanSpace.single i 1)).smul
    (hg.smooth_inv i j))

/-- The Laplacian kills polynomial symbols of degree at most one. -/
theorem IsPolySymbol.laplace_eq_zero {d : ℕ} {h : Y → EuclideanSpace ℝ (Fin n) → W}
    (hh : IsPolySymbol U d h) (hd : d ≤ 1) {y : Y} (hy : y ∈ U) (z : EuclideanSpace ℝ (Fin n)) :
    Gauge.Symbol.laplace G h y z = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have h0 := hh.deriv_snd (EuclideanSpace.single j 1)
  rw [show d - 1 = 0 by omega] at h0
  rw [h0.fderiv_snd_eq_zero hy]
  simp

/-- The Laplacian lowers the degree of a symbol by two. -/
theorem IsSymbol.laplace (hg : IsFrozenMetric U g G) {m : ℤ}
    {F : Y → EuclideanSpace ℝ (Fin n) → W} (hF : IsSymbol U g m F) :
    IsSymbol U g (m - 2) (Gauge.Symbol.laplace G F) := by
  refine IsSymbol.sum _ fun i _ => IsSymbol.sum _ fun j _ => ?_
  rw [show m - 2 = m - 1 - 1 by ring]
  exact (((hF.deriv_snd hg (EuclideanSpace.single j 1)).deriv_snd hg
    (EuclideanSpace.single i 1)).smul (hg.smooth_inv i j))

/-- The Laplacian of a difference of symbols. -/
theorem IsSymbol.laplace_sub (hg : IsFrozenMetric U g G) {m : ℤ}
    {F F' : Y → EuclideanSpace ℝ (Fin n) → W} (hF : IsSymbol U g m F) (hF' : IsSymbol U g m F')
    {y : Y} (hy : y ∈ U) {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    Gauge.Symbol.laplace G (fun y z => F y z - F' y z) y z =
      Gauge.Symbol.laplace G F y z - Gauge.Symbol.laplace G F' y z := by
  simp only [Gauge.Symbol.laplace, ← Finset.sum_sub_distrib, ← smul_sub]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [Filter.EventuallyEq.fderiv_eq (f := fun w => fderiv ℝ (F y) w (EuclideanSpace.single j 1) -
      fderiv ℝ (F' y) w (EuclideanSpace.single j 1))
    (Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hz) fun w hw => by
      rw [fderiv_fun_sub (hF.differentiableAt_snd hg hy hw) (hF'.differentiableAt_snd hg hy hw)]
      rfl)]
  rw [fderiv_fun_sub ((hF.deriv_snd hg _).differentiableAt_snd hg hy hz)
    ((hF'.deriv_snd hg _).differentiableAt_snd hg hy hz)]
  rfl

/-- **The Laplacian of a power of the radius times a polynomial symbol.** -/
theorem laplace_radius_zpow_smul (hg : IsFrozenMetric U g G) {d : ℕ}
    {h : Y → EuclideanSpace ℝ (Fin n) → W} (hh : IsPolySymbol U d h) (M : ℤ) {y : Y} (hy : y ∈ U)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    laplace G (fun y z => radius g y z ^ M • h y z) y z =
      ((M : ℝ) * (M + n - 2 + 2 * d) * radius g y z ^ (M - 2)) • h y z +
        radius g y z ^ M • laplace G h y z := by
  set r := radius g y
  set e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i 1
  set b : Fin n → ℝ := fun j => pairing g y z (e j)
  have hd1 : ∀ w, w ≠ 0 → ∀ j, fderiv ℝ (fun w => r w ^ M • h y w) w (e j) =
      r w ^ M • fderiv ℝ (h y) w (e j) +
        ((M : ℝ) * r w ^ (M - 2) * pairing g y w (e j)) • h y w := fun w hw j => by
    rw [fderiv_fun_smul (hg.fderiv_radius_zpow hy hw M).1 (hh.differentiableAt_snd hy w)]
    simp only [r, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      (hg.fderiv_radius_zpow hy hw M).2]
  have hd2 : ∀ i j, fderiv ℝ (fun w => fderiv ℝ (fun w => r w ^ M • h y w) w (e j)) z (e i) =
      r z ^ M • fderiv ℝ (fun w => fderiv ℝ (h y) w (e j)) z (e i) +
        ((M : ℝ) * r z ^ (M - 2) * b i) • fderiv ℝ (h y) z (e j) +
        ((M : ℝ) * r z ^ (M - 2) * b j) • fderiv ℝ (h y) z (e i) +
        ((M : ℝ) * ((M - 2) * r z ^ (M - 2 - 2) * b i * b j + r z ^ (M - 2) * g y i j)) •
          h y z := fun i j => by
    obtain ⟨hp, hp'⟩ := hasFDerivAt_pairing g y z (e j)
    obtain ⟨hr, hr'⟩ := hg.fderiv_radius_zpow hy hz M
    obtain ⟨hs, hs'⟩ := hg.fderiv_radius_zpow hy hz (M - 2)
    have hdh := (hh.deriv_snd (e j)).differentiableAt_snd hy z
    have hprod : HasFDerivAt (fun w => r w ^ M • fderiv ℝ (h y) w (e j) +
        ((M : ℝ) * r w ^ (M - 2) * pairing g y w (e j)) • h y w) _ z :=
      (hr.hasFDerivAt.smul hdh.hasFDerivAt).add
        (((hs.hasFDerivAt.const_mul (M : ℝ)).mul hp.hasFDerivAt).smul
          (hh.differentiableAt_snd hy z).hasFDerivAt)
    rw [Filter.EventuallyEq.fderiv_eq
      (Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hz)
        fun w hw => hd1 w hw j), hprod.fderiv]
    simp only [r, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, hr',
      hs', hp', b, Pi.mul_apply]
    rw [show pairing g y (e i) (e j) = g y i j by simp [e, pairing_single]]
    push_cast
    module
  have t1 : ∑ i, ∑ j, G y i j * (b i * b j) = pairing g y z z := by
    have : ∀ i, ∑ j, G y i j * (b i * b j) = b i * z i := fun i => by
      rw [← hg.sum_inv_mul_pairing hy z i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl fun i _ => this i]
    simp only [b, e, pairing_single, Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  have t3 : ∑ i, ∑ j, (G y i j * b j) • fderiv ℝ (h y) z (e i) = (d : ℝ) • h y z := by
    simp only [← Finset.sum_smul, b, e, hg.sum_inv_mul_pairing hy, ← map_eq_sum_single,
      hh.fderiv_apply_self hy]
  have t4 : ∑ i, ∑ j, (G y i j * b i) • fderiv ℝ (h y) z (e j) = (d : ℝ) • h y z := by
    rw [Finset.sum_comm, ← t3]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hg.symm_inv y hy j i]
  have hsq : r z ^ (M - 2 - 2) * pairing g y z z = r z ^ (M - 2) := by
    rw [← hg.radius_sq hy, ← zpow_natCast, ← zpow_add₀ (hg.radius_pos hy hz).ne']
    norm_num
    rfl
  calc laplace G (fun y z => radius g y z ^ M • h y z) y z
      = ∑ i, ∑ j, G y i j • (r z ^ M • fderiv ℝ (fun w => fderiv ℝ (h y) w (e j)) z (e i) +
        ((M : ℝ) * r z ^ (M - 2) * b i) • fderiv ℝ (h y) z (e j) +
        ((M : ℝ) * r z ^ (M - 2) * b j) • fderiv ℝ (h y) z (e i) +
        ((M : ℝ) * ((M - 2) * r z ^ (M - 2 - 2) * b i * b j + r z ^ (M - 2) * g y i j)) •
          h y z) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          congrArg _ (hd2 i j)
    _ = r z ^ M • laplace G h y z +
        ((M : ℝ) * r z ^ (M - 2)) • (∑ i, ∑ j, (G y i j * b i) • fderiv ℝ (h y) z (e j)) +
        ((M : ℝ) * r z ^ (M - 2)) • (∑ i, ∑ j, (G y i j * b j) • fderiv ℝ (h y) z (e i)) +
        ((M : ℝ) * (M - 2) * r z ^ (M - 2 - 2) * (∑ i, ∑ j, G y i j * (b i * b j)) +
          (M : ℝ) * r z ^ (M - 2) * (∑ i, ∑ j, G y i j * g y i j)) • h y z := by
        simp only [laplace, e, Finset.smul_sum, Finset.mul_sum, add_smul, Finset.sum_smul,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by module
    _ = _ := by
      rw [t1, t3, t4, hg.sum_inv_mul hy, mul_assoc _ (r z ^ (M - 2 - 2)), hsq]
      module

/-- **The Laplacian has a right inverse on symbols of degree `m > -n`.** -/
theorem IsSymbol.exists_laplace_eq (hg : IsFrozenMetric U g G) {m : ℤ} (hm : -(n : ℤ) < m)
    {F : Y → EuclideanSpace ℝ (Fin n) → W} (hF : IsSymbol U g m F) :
    ∃ P : Y → EuclideanSpace ℝ (Fin n) → W, IsSymbol U g (m + 2) P ∧
      ∀ y ∈ U, ∀ z, z ≠ 0 → Gauge.Symbol.laplace G P y z = F y z := by
  induction hF with
  | zero => exact ⟨fun _ _ => 0, .zero, fun y _ z _ => by simp [Gauge.Symbol.laplace]⟩
  | @term N d h hh hN hd =>
    induction d using Nat.strong_induction_on generalizing N h with
    | _ d ih =>
      set c : ℝ := (((N : ℝ) + 2) * (N + n + 2 * d))⁻¹ with hc
      have hc0 : ((N : ℝ) + 2) * (N + n + 2 * d) ≠ 0 := by
        obtain ⟨k, rfl⟩ := hN
        refine mul_ne_zero ?_ ?_
        · exact_mod_cast (by omega : 2 * k + 1 + 2 ≠ 0)
        · exact_mod_cast (by omega : 2 * k + 1 + (n : ℤ) + 2 * (d : ℤ) ≠ 0)
      have hch : IsPolySymbol U d (fun y z => c • h y z) := hh.smul contDiffOn_const
      have hQ : IsSymbol U g (m + 2)
          (fun y z => radius g y z ^ (N + 2) • c • h y z) :=
        .term hch (hN.add_even even_two) (by omega)
      have hval : ∀ y ∈ U, ∀ z, z ≠ 0 →
          Gauge.Symbol.laplace G (fun y z => radius g y z ^ (N + 2) • c • h y z) y z =
            radius g y z ^ N • h y z +
              radius g y z ^ (N + 2) • Gauge.Symbol.laplace G (fun y z => c • h y z) y z := by
        intro y hy z hz
        rw [laplace_radius_zpow_smul hg hch (N + 2) hy hz, add_sub_cancel_right, smul_smul]
        congr 2
        push_cast
        calc ((N : ℝ) + 2) * ((N : ℝ) + 2 + n - 2 + 2 * d) * radius g y z ^ N * c
            = radius g y z ^ N * (((N : ℝ) + 2) * (N + n + 2 * d) * c) := by ring
          _ = radius g y z ^ N := by rw [hc, mul_inv_cancel₀ hc0, mul_one]
      by_cases h2 : d ≤ 1
      · exact ⟨_, hQ, fun y hy z hz => by
          rw [hval y hy z hz, hch.laplace_eq_zero h2 hy]; simp⟩
      · obtain ⟨P, hP, hP'⟩ := ih (d - 2) (by omega) (hch.laplace hg) (hN.add_even even_two)
          (by omega)
        exact ⟨_, hQ.sub hP, fun y hy z hz => by
          rw [hQ.laplace_sub hg hP hy hz, hval y hy z hz, hP' y hy z hz, add_sub_cancel_right]⟩
  | @add F F' _ _ ih ih' =>
    obtain ⟨P, hP, hP'⟩ := ih
    obtain ⟨Q, hQ, hQ'⟩ := ih'
    refine ⟨fun y z => P y z - -Q y z, hP.sub hQ.neg, fun y hy z hz => ?_⟩
    have hnQ : Gauge.Symbol.laplace G (fun y z => -Q y z) y z = -F' y z := by
      simp only [← hQ' y hy z hz, Gauge.Symbol.laplace, fderiv_fun_neg, neg_apply, smul_neg,
        Finset.sum_neg_distrib]
    rw [hP.laplace_sub hg hQ.neg hy hz, hP' y hy z hz, hnQ, sub_neg_eq_add]
  | @congr F F' _ he ih =>
    obtain ⟨P, hP, hP'⟩ := ih
    exact ⟨P, hP, fun y hy z hz => (hP' y hy z hz).trans (he y hy z hz)⟩

end Gauge.Symbol
