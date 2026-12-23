/-
The complex volumes at the Galois conjugates and the printed formula for them.
-/
import Canon.Lemmas.KnotResurgence.GaloisSeries
import Canon.Lemmas.KnotResurgence.Proofs.ComplexVolume
import Canon.FurtherNotions.GaloisSeries
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Dilogarithm.Rogers

/-!
# The printed volumes and series at the Galois conjugates

The formulas of Dimofte and Garoufalidis, taken at the conjugates `σ` of a solution themselves, have
the complex conjugates of the volumes `V(σ)` as values, and their series are those of `Φ_σ(-τ)` with
complex conjugate coefficients: the mirror image of a manifold has the complex conjugate shapes.  At
the complete hyperbolic structure the imaginary part of `V(σ)` is the volume.

## Main results

* `Supplements.isComplexVolumeLift_iff_printed`
* `Supplements.IsComplexVolumeLift.im_eq_volume`
* `FurtherNotions.isNormalisedGaloisFamily_iff_printed`
-/

noncomputable section

open Complex Finset

open scoped ComplexConjugate Real

namespace NeumannZagierDatum

/-- The branch of the dilogarithm in the leading exponent commutes with complex conjugation, up to
multiples of `4 π²`. -/
theorem exists_conj_branch {z Z Z'' : ℂ} (hZ : exp Z = z) (hZ'' : exp Z'' = 1 - 1 / z) :
    ∃ n : ℤ, conj (dilog (1 / z) + (Z'' - log (1 - 1 / z)) * Z) =
      dilog (1 / conj z) + (conj Z'' - log (1 - 1 / conj z)) * conj Z - 4 * π ^ 2 * n := by
  have hc : 1 / conj z = conj (1 / z) := by rw [map_div₀, map_one]
  by_cases h : 1 - 1 / z ∈ slitPlane
  · refine ⟨0, ?_⟩
    rw [hc, VolumeConjecture.Expansion.dilog_conj h,
      show 1 - conj (1 / z) = conj (1 - 1 / z) by rw [map_sub, map_one],
      log_conj _ (slitPlane_arg_ne_pi h)]
    simp
  obtain ⟨x, hx⟩ : ∃ x : ℝ, 1 / z = x := by
    refine ⟨(1 / z).re, Complex.ext rfl ?_⟩
    by_contra h0
    exact h (mem_slitPlane_iff.2 (.inr (by simpa using h0)))
  have hx1 : 1 < x := by
    refine lt_of_le_of_ne (not_lt.1 fun h1 => h ?_) fun h1 => exp_ne_zero Z'' ?_
    · rw [hx, mem_slitPlane_iff]
      left
      simpa using h1
    · rw [hZ'', hx, ← h1, ofReal_one, sub_self]
  have hx0 : 0 < x := one_pos.trans hx1
  have hlog : conj (log (1 - x)) = log (1 - x) - 2 * π * I := by
    have harg : (1 - x : ℂ).arg = π := by
      rw [← ofReal_one, ← ofReal_sub, arg_ofReal_of_neg (sub_neg.2 hx1)]
    rw [log, harg, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]
    ring
  have hdil : conj (dilog x) = dilog x + 2 * π * I * Real.log x := by
    have h1 := FurtherTheory.QuadType.blochWigner_ofReal x
    rw [blochWigner, ← ofReal_one, ← ofReal_sub, arg_ofReal_of_neg (sub_neg.2 hx1), norm_real,
      Real.norm_of_nonneg hx0.le] at h1
    refine Complex.ext (by simp) ?_
    simp only [conj_im, add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
      im_ofNat]
    linear_combination -2 * h1
  obtain ⟨n, hn⟩ : ∃ n : ℤ, conj Z = -Real.log x + n * (2 * π * I) := by
    refine exp_eq_exp_iff_exists_int.1 ?_
    rw [exp_conj, hZ, exp_neg, ← ofReal_exp, Real.exp_log hx0, ← hx, one_div, inv_inv]
    refine conj_eq_iff_im.2 ?_
    rw [← one_div_one_div z, hx, ← ofReal_one, ← ofReal_div, ofReal_im]
  refine ⟨n, ?_⟩
  rw [hc, hx, conj_ofReal, map_add, map_mul, map_sub, hlog, hdil]
  linear_combination 2 * π * I * hn + 4 * π ^ 2 * n * I_sq

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι}

/-- Conjugating twice changes nothing. -/
theorem conjugate_conj_conjugate (σ : ℂ →+* ℂ) :
    (D.conjugate ((starRingEnd ℂ).comp σ)).conjugate (starRingEnd ℂ) = D.conjugate σ := by
  simp [conjugate]

/-- **The leading exponents at the complex conjugate shapes** are the complex conjugates, up to one
multiple of `π² / 6` and multiples of `4 π²`. -/
theorem IsLeadingValue.exists_conj {m : ℤ} {V : ℂ} (h : D.IsLeadingValue m V) :
    ∃ k : ℤ, (D.conjugate (starRingEnd ℂ)).IsLeadingValue (m + 12 * D.f ⬝ᵥ D.f'')
      (conj V + 4 * π ^ 2 * k) := by
  obtain ⟨Z, Z'', hZ, hA, rfl⟩ := h
  choose n hn using fun j => exists_conj_branch (hZ j).1 (hZ j).2
  have he (j : ι) : exp (conj (Z'' j)) = 1 - 1 / conj (D.z j) := by
    rw [exp_conj, (hZ j).2, map_sub, map_div₀, map_one]
  choose k hk using fun j => exp_eq_exp_iff_exists_int.1
    ((he j).trans (exp_log (by rw [← he j]; exact exp_ne_zero _)).symm)
  have h2 (n : ℤ) : exp (2 * π * I * n) = 1 := by
    rw [mul_comm, exp_int_mul_two_pi_mul_I]
  refine ⟨∑ j, (n j - D.f j * k j), fun j => conj (Z j) + 2 * π * I * D.f j,
    fun j => conj (Z'' j) + 2 * π * I * D.f'' j, fun j => ⟨?_, ?_⟩, fun i => ?_, ?_⟩
  · rw [exp_add, h2, mul_one, exp_conj, (hZ j).1]
    rfl
  · rw [exp_add, h2, mul_one, he]
    rfl
  · have h1 := congrArg conj (hA i)
    have h3 := congrArg (Int.cast : ℤ → ℂ) (congrFun D.flattening i)
    simp only [map_sum, map_add, map_mul, map_intCast, conj_ofReal, conj_I] at h1
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Int.cast_add, Int.cast_sum,
      Int.cast_mul, ← sum_add_distrib] at h3
    calc _ = ∑ j, ((D.A i j : ℂ) * conj (Z j) + D.B i j * conj (Z'' j)) +
          2 * π * I * ∑ j, ((D.A i j : ℂ) * D.f j + D.B i j * D.f'' j) := by
          rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun j _ => by simp only [conjugate]; ring
      _ = _ := by
          rw [h1, h3]
          simp only [conjugate]
          ring
  · have key (j : ι) : conj (dilog (1 / D.z j) + (Z'' j - log (1 - 1 / D.z j)) * Z j -
          (Z j - π * I * D.f j) * (Z'' j + π * I * D.f'' j) / 2) =
        dilog (1 / conj (D.z j)) + (conj (Z'' j) + 2 * π * I * D.f'' j -
            log (1 - 1 / conj (D.z j))) * (conj (Z j) + 2 * π * I * D.f j) -
          (conj (Z j) + 2 * π * I * D.f j - π * I * D.f j) *
            (conj (Z'' j) + 2 * π * I * D.f'' j + π * I * D.f'' j) / 2 +
          (2 * π ^ 2 * (D.f j * D.f'' j : ℤ) - 4 * π ^ 2 * (n j - D.f j * k j : ℤ)) := by
      rw [map_sub, hn]
      simp only [map_div₀, map_mul, map_sub, map_add, map_intCast, conj_ofReal, conj_I, map_ofNat]
      push_cast
      linear_combination -2 * π * I * D.f j * hk j -
        (4 * π ^ 2 * D.f j * k j + 2 * π ^ 2 * D.f j * D.f'' j) * I_sq
    have hs : ∑ j, (2 * (π : ℂ) ^ 2 * (D.f j * D.f'' j : ℤ) - 4 * π ^ 2 * (n j - D.f j * k j : ℤ)) =
        2 * (π : ℂ) ^ 2 * (D.f ⬝ᵥ D.f'' : ℤ) -
          4 * (π : ℂ) ^ 2 * ((∑ j, (n j - D.f j * k j) : ℤ) : ℂ) := by
      rw [dotProduct, Int.cast_sum, Int.cast_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    rw [map_add, map_sum, map_mul, map_intCast, conj_ofReal, sum_congr rfl fun j _ => key j,
      sum_add_distrib, hs]
    simp only [conjugate]
    push_cast
    ring

end NeumannZagierDatum

open NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Supplements

/-- **The printed formula for the volumes**: `V` gives the complex volumes at the Galois conjugates
of a solution exactly when the complex conjugates of its values are, up to multiples of `4 π²` and
one multiple of `π² / 6` for all, those of the formula of Dimofte and Garoufalidis at these
conjugates themselves. -/
theorem isComplexVolumeLift_iff_printed (D : NeumannZagierDatum ι) (V : D.galoisOrbit → ℂ) :
    IsComplexVolumeLift D V ↔ ∃ m : ℤ, ∀ (p : D.galoisOrbit) (σ : ℂ →+* ℂ),
      (∀ t, (p : ι → ℂ) t = σ (D.z t)) →
        ∃ k : ℤ, (D.conjugate σ).IsLeadingValue m (conj (V p) + 4 * π ^ 2 * k) := by
  have key {m : ℤ} {V : ℂ} {σ : ℂ →+* ℂ} {k : ℤ}
      (h : (D.conjugate ((starRingEnd ℂ).comp σ)).IsLeadingValue m (V + 4 * π ^ 2 * k)) :
      ∃ k : ℤ, (D.conjugate σ).IsLeadingValue (m + 12 * D.f ⬝ᵥ D.f'')
        (conj V + 4 * π ^ 2 * k) := by
    obtain ⟨l, hl⟩ := h.exists_conj
    rw [conjugate_conj_conjugate] at hl
    have e : conj V + 4 * π ^ 2 * ((k + l : ℤ) : ℂ) =
        conj (V + 4 * π ^ 2 * k) + 4 * π ^ 2 * l := by
      simp only [map_add, map_mul, map_pow, map_ofNat, conj_ofReal, map_intCast, Int.cast_add]
      ring
    exact ⟨k + l, e ▸ hl⟩
  constructor <;> rintro ⟨m, h⟩ <;> refine ⟨m + 12 * D.f ⬝ᵥ D.f'', fun p σ hσ => ?_⟩
  · obtain ⟨k, hk⟩ := h p ((starRingEnd ℂ).comp σ) fun t => congrArg conj (hσ t)
    exact key hk
  · obtain ⟨k, hk⟩ := h p ((starRingEnd ℂ).comp σ) fun t => by
      rw [RingHom.comp_apply, ← hσ, conj_conj]
    simpa only [conj_conj] using key hk

open Hyperbolic in
/-- **The volume of the complete structure**: at the shapes of the complete hyperbolic structure of
an ideal triangulation the imaginary part of the complex volume is the volume of the manifold. -/
theorem IsComplexVolumeLift.im_eq_volume {M : Type*} [TopologicalSpace M]
    {T : TuraevViro.GluedTetrahedra M} [DecidableEq T.Tet] {D : NeumannZagierDatum T.Tet}
    {V : D.galoisOrbit → ℂ} (h : IsComplexVolumeLift D V) (p : D.galoisOrbit)
    (hp : T.IsGeometricShape p) (S : CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ) :
    (V p).im = S.volume.toReal := by
  obtain ⟨m, h⟩ := (isComplexVolumeLift_iff_printed D V).1 h
  obtain ⟨σ, hσ⟩ := p.2
  obtain ⟨k, hk⟩ := h p σ hσ
  have := IsComplexVolume.im_eq_neg_volume (D := D.conjugate σ) ⟨m, hk⟩
    (by rwa [show (D.conjugate σ).z = p from funext fun t => (hσ t).symm]) S
  rw [add_im, conj_im, show (4 * π ^ 2 * k : ℂ) = ((4 * π ^ 2 * k : ℝ) : ℂ) by push_cast; rfl,
    ofReal_im, add_zero] at this
  exact neg_injective this

end Supplements

namespace FurtherNotions

/-- A series is a multiple of another one exactly when this holds at `-τ` with complex conjugate
coefficients. -/
theorem rescale_map_conj_eq_iff {f g : PowerSeries ℂ} {c : ℂ} :
    PowerSeries.rescale (-1) (f.map (starRingEnd ℂ)) =
        conj c • PowerSeries.rescale (2 * π * I) (g.map (starRingEnd ℂ)) ↔
      f = c • PowerSeries.rescale (2 * π * I) g := by
  simp only [PowerSeries.ext_iff]
  refine forall_congr' fun k => ?_
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_map, map_smul, smul_eq_mul]
  have h1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  have h2 : conj ((2 * π * I : ℂ) ^ k) = (-1) ^ k * (2 * π * I) ^ k := by
    rw [map_pow, ← mul_pow, map_mul, map_mul, conj_I, conj_ofReal, map_ofNat]
    ring
  rw [← (starRingEnd ℂ).injective.eq_iff (a := PowerSeries.coeff k f), map_mul, map_mul, h2]
  constructor <;> intro h
  · linear_combination (-1) ^ k * h - conj (PowerSeries.coeff k f) * h1
  · linear_combination (-1) ^ k * h +
      conj c * (2 * π * I) ^ k * conj (PowerSeries.coeff k g) * h1

/-- **The printed formulas for the series**: `F` is the family of the normalised series `Φ_σ(τ)` at
the Galois conjugates of a solution exactly when the series `Φ_σ(-τ)` with complex conjugate
coefficients are those that the formulas of Dimofte and Garoufalidis give at these conjugates
themselves. -/
theorem isNormalisedGaloisFamily_iff_printed (D : NeumannZagierDatum ι) (ε : ℤˣ)
    (F : Resurgence.ExponentialFamily D.galoisOrbit) :
    IsNormalisedGaloisFamily D ε F ↔ D.B.det ≠ 0 ∧ ∃ m n : ℤ,
      ∀ (p : D.galoisOrbit) (σ : ℂ →+* ℂ), (∀ t, (p : ι → ℂ) t = σ (D.z t)) →
        (∃ k : ℤ, (D.conjugate σ).IsLeadingValue m (conj (F.action p) + 4 * π ^ 2 * k)) ∧
        ∃ c : ℂ, c ^ 2 * (-2 * I * (ε : ℤ) * (D.conjugate σ).oneLoop) = 1 ∧
          PowerSeries.rescale (-1) ((F.series p).map (starRingEnd ℂ)) =
            c • PowerSeries.rescale (2 * π * I) ((D.conjugate σ).normalisedSeries n) := by
  have key {σ : ℂ →+* ℂ} {n : ℤ} {f : PowerSeries ℂ} :
      (∃ c : ℂ, c ^ 2 * (2 * I * (ε : ℤ) *
          (D.conjugate ((starRingEnd ℂ).comp σ)).oneLoop) = 1 ∧
        f = c • PowerSeries.rescale (2 * π * I)
          ((D.conjugate ((starRingEnd ℂ).comp σ)).normalisedSeries n)) ↔
      ∃ c : ℂ, c ^ 2 * (-2 * I * (ε : ℤ) * (D.conjugate σ).oneLoop) = 1 ∧
        PowerSeries.rescale (-1) (f.map (starRingEnd ℂ)) =
          c • PowerSeries.rescale (2 * π * I) ((D.conjugate σ).normalisedSeries n) := by
    have h1 (c : ℂ) :
        c ^ 2 * (2 * I * (ε : ℤ) * (D.conjugate ((starRingEnd ℂ).comp σ)).oneLoop) = 1 ↔
          conj c ^ 2 * (-2 * I * (ε : ℤ) * (D.conjugate σ).oneLoop) = 1 := by
      rw [← (starRingEnd ℂ).injective.eq_iff, ConjugateSeries.oneLoop_conjugate,
        ConjugateSeries.oneLoop_conjugate]
      simp [map_ofNat (starRingEnd ℂ) 2]
    have hn : ((D.conjugate ((starRingEnd ℂ).comp σ)).normalisedSeries n).map (starRingEnd ℂ) =
        (D.conjugate σ).normalisedSeries n := by
      rw [← normalisedSeries_conjugate_eq_map, conjugate_conj_conjugate]
    refine ⟨fun ⟨c, hc, hs⟩ => ⟨conj c, (h1 c).1 hc, ?_⟩,
      fun ⟨c, hc, hs⟩ => ⟨conj c, (h1 _).2 (by rwa [conj_conj]), ?_⟩⟩
    · rw [← hn, rescale_map_conj_eq_iff, hs]
    · rw [← rescale_map_conj_eq_iff, hn, conj_conj, hs]
  constructor
  · rintro ⟨hB, hV, n, h⟩
    obtain ⟨m, hm⟩ := (Supplements.isComplexVolumeLift_iff_printed D _).1 hV
    exact ⟨hB, m, n, fun p σ hσ => ⟨hm p σ hσ, key.1 (h p _ fun t => congrArg conj (hσ t))⟩⟩
  · rintro ⟨hB, m, n, h⟩
    refine ⟨hB, (Supplements.isComplexVolumeLift_iff_printed D _).2
      ⟨m, fun p σ hσ => (h p σ hσ).1⟩, n, fun p σ hσ => ?_⟩
    have := key.2 (h p ((starRingEnd ℂ).comp σ) fun t => by
      rw [RingHom.comp_apply, ← hσ, conj_conj]).2
    rwa [show (starRingEnd ℂ).comp ((starRingEnd ℂ).comp σ) = σ from
      RingHom.ext fun z => conj_conj _] at this

end FurtherNotions

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
