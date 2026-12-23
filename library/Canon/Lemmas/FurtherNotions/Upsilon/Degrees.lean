/-
The degrees of the non-torsion classes of the modified knot Floer homology.
-/
import Canon.Lemmas.KnotFloer.Upsilon.Function
import Canon.Lemmas.FurtherNotions.Upsilon.Modified

/-!
# The degrees of the non-torsion classes of the modified knot Floer homology

For `t = m / n` the `t`-modified knot Floer complex may be taken over the polynomials in
`v ^ (1 / n)`, for real `t` it is over the long power series in `v`.  The greatest degree of a
homogeneous class of its homology that no power of `v` kills is the value at `t` of the function of
the levels of `CFK^∞`.

## Main definitions

* `FurtherNotions.Upsilon.rationalNonTorsionDegrees δ M A m n`: for `t = m / n`, the degrees of the
  homogeneous classes that no power of `v` kills, over the polynomials.

## Main results

* `FurtherNotions.Upsilon.PathLaws.isFunctionOfComplex_iff`: the function of the levels is `Υ` of the
  complex.
* `FurtherNotions.Upsilon.PathLaws.isFunctionOfComplex_iff_rational`: the same through rational `t`.
-/

open HeegaardFloer KnotFloer FurtherNotions.IsUpsilonOfComplex
open scoped Manifold ContDiff NNReal Polynomial

noncomputable section

namespace FurtherNotions.Upsilon

/-- Continuous functions that agree at the rational numbers are equal. -/
theorem eq_of_forall_rat {f g : Set.Icc (0 : ℝ) 2 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ (t : Set.Icc (0 : ℝ) 2) (m n : ℕ), 0 < n → (t : ℝ) = m / n → f t = g t) : f = g := by
  funext t
  have ht := t.2.1
  have hle : ∀ n : ℕ, (⌊(t : ℝ) * n⌋₊ : ℝ) / n ≤ t := fun n =>
    div_le_of_le_mul₀ n.cast_nonneg ht (Nat.floor_le (by positivity))
  let s : ℕ → Set.Icc (0 : ℝ) 2 := fun n =>
    ⟨(⌊(t : ℝ) * n⌋₊ : ℝ) / n, by positivity, (hle n).trans t.2.2⟩
  have hs : Filter.Tendsto s Filter.atTop (nhds t) := tendsto_subtype_rng.2
    ((tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop)
  refine tendsto_nhds_unique ((hf.tendsto t).comp hs) (((hg.tendsto t).comp hs).congr' ?_)
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  exact (h (s n) _ n hn rfl).symm

section Complex

variable {G : Type*} (δ : Module.End (MvPolynomial (Fin 2) (ZMod 2))
  (G →₀ MvPolynomial (Fin 2) (ZMod 2))) (M : G → ℤ) (A : G → ℚ)

/-- The degrees of the homogeneous classes of the homology of the `t`-modified complex that no power
of `v` kills, for `t = m / n`, over the polynomials in `X = v ^ (1 / n)`.  A cycle is homogeneous of
degree `g` if `M(x) - t A(x) - α = g` for every term `v ^ α x` of it, and a power of `v` kills its
class if it makes the cycle a boundary. -/
def rationalNonTorsionDegrees (m n : ℕ) : Set ℝ :=
  {g | ∃ c : G →₀ (ZMod 2)[X], (∀ x, ∀ k ∈ (c x).support, M x - m / n * A x - k / n = g) ∧
    substitute δ (Polynomial.X ^ (2 * n - m)) (Polynomial.X ^ m) c = 0 ∧
    ∀ i : ℕ, (Polynomial.X ^ n : (ZMod 2)[X]) ^ i • c ∉
      LinearMap.range (substitute δ (Polynomial.X ^ (2 * n - m)) (Polynomial.X ^ m))}

variable {δ M A}

/-- The degrees for `t = m / n`, read in the ring of series of the polynomials in `v ^ (1 / n)`. -/
theorem rationalNonTorsionDegrees_eq {m n : ℕ} (hn : 0 < n) (hm : m ≤ 2 * n) :
    rationalNonTorsionDegrees δ M A m n = {g | ∃ c,
      IsHomogeneous (.polynomial n hn) (fun x => M x - (m / n : ℝ) * A x) g c ∧
      substitute δ ((SeriesRing.polynomial n hn).v (2 - m / n))
        ((SeriesRing.polynomial n hn).v (m / n)) c = 0 ∧
      ∀ i : ℕ, (SeriesRing.polynomial n hn).v i • c ∉ LinearMap.range
        (substitute δ ((SeriesRing.polynomial n hn).v (2 - m / n))
          ((SeriesRing.polynomial n hn).v (m / n)))} := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1 : (2 - m / n : ℝ) = (2 * n - m : ℕ) / n := by
    rw [Nat.cast_sub hm]
    field_simp
    push_cast
    ring
  have h2 : ∀ i : ℕ, (i : ℝ) = (n * i : ℕ) / n := fun i => by
    push_cast
    field_simp
  ext g
  refine exists_congr fun c => and_congr ?_ ?_
  · refine forall_congr' fun x => ⟨fun h α hα => ?_, fun h k hk => ?_⟩
    · obtain ⟨k, rfl⟩ := SeriesRing.mem_exponents_polynomial.1
        (of_not_not fun h => hα ((SeriesRing.polynomial n hn).coeff_eq_zero _ _ h))
      rw [SeriesRing.polynomial_coeff] at hα
      exact h k (Polynomial.mem_support_iff.2 hα)
    · refine h (k / n) ?_
      rw [SeriesRing.polynomial_coeff]
      exact Polynomial.mem_support_iff.1 hk
  · rw [h1, SeriesRing.polynomial_v, SeriesRing.polynomial_v]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    rw [h2, SeriesRing.polynomial_v, pow_mul]

/-- The degrees for real `t`, read in the ring of series of the long power series. -/
theorem nonTorsionDegrees_eq (t : Set.Icc (0 : ℝ) 2) :
    nonTorsionDegrees δ M A t = {g | ∃ c,
      IsHomogeneous .longPowerSeries (fun x => M x - t * A x) g c ∧
      substitute δ (SeriesRing.longPowerSeries.v (2 - t)) (SeriesRing.longPowerSeries.v t) c = 0 ∧
      ∀ i : ℕ, SeriesRing.longPowerSeries.v i • c ∉ LinearMap.range (substitute δ
        (SeriesRing.longPowerSeries.v (2 - t)) (SeriesRing.longPowerSeries.v t))} := by
  have h1 : SeriesRing.longPowerSeries.v (2 - t) =
      HahnSeries.single ⟨2 - t, sub_nonneg.2 t.2.2⟩ 1 := SeriesRing.longPowerSeries_v ⟨2 - t, _⟩
  have h2 : SeriesRing.longPowerSeries.v t = HahnSeries.single ⟨t, t.2.1⟩ 1 :=
    SeriesRing.longPowerSeries_v ⟨t, _⟩
  rw [h1, h2]
  ext g
  refine exists_congr fun c => and_congr ?_ (and_congr_right fun _ => ?_)
  · refine forall_congr' fun x => ⟨fun h α hα => ?_, fun h α hα => ?_⟩
    · have h0 := SeriesRing.mem_exponents_longPowerSeries.1
        (of_not_not fun h => hα (SeriesRing.longPowerSeries.coeff_eq_zero _ _ h))
      lift α to ℝ≥0 using h0
      rw [SeriesRing.longPowerSeries_coeff] at hα
      exact h α hα
    · refine h α ?_
      rw [SeriesRing.longPowerSeries_coeff]
      exact hα
  · refine ⟨fun h i => ?_, fun h β hβ => ?_⟩
    · rw [← NNReal.coe_natCast, SeriesRing.longPowerSeries_v]
      exact h i
    · obtain ⟨i, hi⟩ := exists_nat_ge β
      refine h i ?_
      rw [← NNReal.coe_natCast, SeriesRing.longPowerSeries_v,
        show HahnSeries.single (i : ℝ≥0) (1 : ZMod 2) =
          HahnSeries.single (i - β) 1 * HahnSeries.single β 1 by
            rw [HahnSeries.single_mul_single, tsub_add_cancel_of_le hi, one_mul], mul_smul]
      exact Submodule.smul_mem _ _ hβ

end Complex

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {M : ↥(torus a ∩ torus b) → ℤ} {A : ↥(torus a ∩ torus b) → Fin 1 → ℚ}
  {f : Set.Icc (0 : ℝ) 2 → ℝ}

/-- The function of the levels of the complex of a path is `Υ` of the complex. -/
theorem PathLaws.isFunctionOfComplex_iff (hp : PathLaws a b w z J M A) :
    IsUpsilon.IsFunctionOfComplex (minusDifferential a b (fun _ : Fin 1 => w) J) M A f ↔
      IsUpsilonOfComplex (minusDifferential a b ![w, z] J) M (fun x => A x 0) f := by
  refine forall_congr' fun t => ?_
  rw [nonTorsionDegrees_eq]
  exact hp.isLeast_hasClassBelow_iff_isGreatest t.2.1 t.2.2
    (fun _ _ h => SeriesRing.mem_exponents_longPowerSeries.2 h) (f t)

/-- The function of the levels of the complex of a path, through rational `t`. -/
theorem PathLaws.isFunctionOfComplex_iff_rational (hp : PathLaws a b w z J M A) :
    IsUpsilon.IsFunctionOfComplex (minusDifferential a b (fun _ : Fin 1 => w) J) M A f ↔
      Continuous f ∧ ∀ (t : Set.Icc (0 : ℝ) 2) (m n : ℕ), 0 < n → (t : ℝ) = m / n →
        IsGreatest (rationalNonTorsionDegrees (minusDifferential a b ![w, z] J) M (fun x => A x 0)
          m n) (f t) := by
  have := hp.finite
  have key : ∀ (t : Set.Icc (0 : ℝ) 2) (m n : ℕ), 0 < n → (t : ℝ) = m / n → ∀ g : ℝ,
      (IsLeast {s | IsUpsilon.HasClassBelow (minusDifferential a b (fun _ : Fin 1 => w) J) M A t s}
        (-g / 2) ↔ IsGreatest (rationalNonTorsionDegrees (minusDifferential a b ![w, z] J) M
          (fun x => A x 0) m n) g) := fun t m n hn ht g => by
    have hm : m ≤ 2 * n := by
      have h1 := t.2.2
      rw [ht, div_le_iff₀ (by positivity)] at h1
      exact_mod_cast h1
    rw [rationalNonTorsionDegrees_eq hn hm, ← ht]
    refine hp.isLeast_hasClassBelow_iff_isGreatest t.2.1 t.2.2 (fun i j h => ?_) g
    have h1 : (i + j * t : ℝ) = (i * n + j * m : ℤ) / n := by
      rw [ht]
      push_cast
      field_simp
    rw [h1, le_div_iff₀ (by positivity), zero_mul, Int.cast_nonneg_iff] at h
    rw [h1, ← Int.toNat_of_nonneg h]
    exact SeriesRing.mem_exponents_polynomial.2 ⟨_, rfl⟩
  refine ⟨fun h => ⟨h.mem_piecewiseLinearFunctions.1, fun t m n hn ht =>
    (key t m n hn ht _).1 (h t)⟩, fun ⟨hf, h⟩ => ?_⟩
  obtain ⟨c, hc, hdc⟩ := ((key ⟨0, by simp⟩ 0 1 one_pos (by simp) _).2
    (h ⟨0, by simp⟩ 0 1 one_pos (by simp))).1
  obtain ⟨f₀, hf₀, -⟩ := IsUpsilon.existsUnique_isFunctionOfComplex A
    ⟨c, Finsupp.supported_mono (fun _ he => he.1) hc, hdc⟩
  rwa [eq_of_forall_rat hf hf₀.mem_piecewiseLinearFunctions.1 fun t m n hn ht => by
    have := ((key t m n hn ht _).2 (h t m n hn ht)).unique (hf₀ t)
    linarith]

end FurtherNotions.Upsilon
