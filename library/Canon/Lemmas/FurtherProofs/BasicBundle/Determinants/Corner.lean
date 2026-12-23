/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Determinants.Truncation
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.Twist

/-!
# Resolutions of the corners of words of loops

The corner of the product of a word of unipotent matrices of Laurent series has a free resolution,
whose determinant is that of the word.

## Main results

* `BasicBundle.Theta.exists_res_corner`.
-/

noncomputable section

open PowerSeries

namespace BasicBundle.Theta

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The coefficients of a vector of power series in the degrees below `n`. -/
def lowCoefficients (n : ℕ) : (ι → R⟦X⟧) →ₗ[R] ι × Fin n → R :=
  LinearMap.pi fun k => coeff (k.2 : ℕ) ∘ₗ LinearMap.proj k.1

variable [Fintype ι] [DecidableEq ι]

/-- The vector of power series with given coefficients in the degrees below `n`. -/
def ofLowCoefficients (n : ℕ) : (ι × Fin n → R) →ₗ[R] ι → R⟦X⟧ :=
  Fintype.linearCombination R fun k => Pi.single k.1 (X ^ (k.2 : ℕ))

theorem ofLowCoefficients_single {n : ℕ} (k : ι × Fin n) :
    ofLowCoefficients n (Pi.single k 1) = (Pi.single k.1 (X ^ (k.2 : ℕ)) : ι → R⟦X⟧) := by
  rw [ofLowCoefficients, Fintype.linearCombination_apply_single, one_smul]

theorem lowCoefficients_comp (n : ℕ) :
    lowCoefficients n ∘ₗ ofLowCoefficients n = (LinearMap.id : (ι × Fin n → R) →ₗ[R] _) := by
  refine LinearMap.pi_ext' fun k => LinearMap.ext_ring (funext fun l => ?_)
  change coeff (l.2 : ℕ) (ofLowCoefficients n (Pi.single k 1) l.1) = (Pi.single k 1 : _ → R) l
  rw [ofLowCoefficients_single, Pi.single_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  · rw [coeff_X_pow, if_pos (by rw [h2])]
  · rw [coeff_X_pow, if_neg fun h => h2 (Prod.ext h1 (Fin.ext h))]
  · exact absurd (by rw [h2]) h1
  · exact map_zero _

variable [Algebra ℂ R] {q : ℕ → ℂ⟦X⟧} {p : ℕ} {w : List (Matrix ι ι (LaurentSeries R))ˣ}

/-- **The corner of a word has a resolution** with the determinant of the word. -/
theorem exists_res_corner
    (hw : ∀ a ∈ w, ∀ i j, ((-p : ℤ) : WithTop ℤ) ≤ (((a⁻¹ : (Matrix ι ι (LaurentSeries R))ˣ) :
      Matrix ι ι (LaurentSeries R)) i j).orderTop)
    (hw' : ∀ a ∈ w, ∃ wt : ι → ℕ, ∀ i j, (((a⁻¹ : (Matrix ι ι (LaurentSeries R))ˣ) :
      Matrix ι ι (LaurentSeries R)) - 1) i j ≠ 0 → wt j < wt i) {d : R}
    (hd : HasDet (twistedCorner q p w) d) :
    ∃ b : DetCohomology.Res (corner q ((w.prod : (Matrix ι ι (LaurentSeries R))ˣ) :
      Matrix ι ι (LaurentSeries R))), b.1.cx.squareDet = d := by
  obtain ⟨N, hN⟩ := hd
  have hβ : Function.Bijective (wordTwist q p w) :=
    (Module.End.isUnit_iff _).1 (isUnit_wordTwist p hw')
  have hT (v : ι → R⟦X⟧) (hv : lowCoefficients (max N (w.length * p)) v = 0) :
      twistedCorner q p w v = v :=
    twistedCorner_apply hw fun i => HahnSeries.le_orderTop_iff_forall.2 fun k hk => by
      rw [laurentVector, PowerSeries.coeff_coe]
      split_ifs with h
      · rfl
      · have h1 : k < w.length * p := by exact_mod_cast hk
        exact congrFun hv (i, ⟨k.natAbs, by omega⟩)
  obtain ⟨b, hb⟩ := DetCohomology.exists_res_of_finite
    (corner q ((w.prod : (Matrix ι ι (LaurentSeries R))ˣ) : Matrix ι ι (LaurentSeries R))) hβ
    (lowCoefficients_comp (max N (w.length * p))) hT
  refine ⟨b, hb.trans ((congrArg Matrix.det ?_).trans (hN _ (le_max_left N (w.length * p))))⟩
  refine Matrix.ext fun k l => ?_
  rw [LinearMap.toMatrix'_apply]
  exact congrArg (fun v => coeff (k.2 : ℕ) (twistedCorner q p w v k.1)) (ofLowCoefficients_single l)

end BasicBundle.Theta
