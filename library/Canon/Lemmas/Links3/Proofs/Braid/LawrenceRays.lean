import Canon.Lemmas.Braid.Homological.Conf.RayExchange
import Canon.Lemmas.Braid.Homological.Conf.RayFunctional
import Canon.Published3.Braid.LawrenceRays

/-!
# Classes and functionals of the rays below the punctures

`Braid.Config.rayClass` sends the homology of Lawrence's covering space to the homology of
`(ℝ^k, ℝ^k ∖ 0)`, through the coordinates whose zero set is a lift of the product of the rays below
`k` punctures; `Braid.Config.rayFunctional` is the pairing with the translates of this lift at
`q = u`, `t = -u⁻¹`.  The official notions are the pairing with values in the Laurent polynomials
(`Published3.LawrenceCover.rayPairing`) and its value at `q = u`, `t = -u⁻¹`
(`Published3.LawrenceCover.rayFunctional`).

They agree for punctures in increasing order, integral coefficients and the standard orientation.
-/

open Braid AlgebraicTopology

namespace Published3.Links.LawrenceRays

variable {m k : ℕ}

/-- Below the real axis, and to the right of the imaginary one, the branch `lowerLog` of the
logarithm is the principal one. -/
theorem lowerLog_eq_log {z : ℂ} (h : z.im < 0 ∨ 0 < z.re) :
    LKCover.lowerLog z = Complex.log z := by
  have h0 : z ≠ 0 := fun hz => by simp [hz] at h
  rw [LKCover.lowerLog, Complex.log_mul Complex.I_ne_zero h0, Complex.log_I]
  · push_cast
    ring
  · have hπ := Real.pi_pos
    rw [Complex.arg_I]
    rcases h with h | h
    · have h1 := Complex.neg_pi_lt_arg z
      have h2 := Complex.arg_neg_iff.2 h
      constructor <;> linarith
    · have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h))
      constructor <;> linarith

/-- The official coordinates at the rays restrict to those of `Braid.Config.raySlots`. -/
theorem restricts_rays (J : Fin k ↪o Fin m) :
    (Config.raySlots J J.injective).Restricts (LawrenceCover.rays J) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsub : ∀ i, (Config.raySlots J J.injective).slot i ⊆ (LawrenceCover.rays J).slot i :=
    fun i z hz => ⟨(lt_div_iff₀ hm).2 (hz.2.trans (by norm_num)), hz.1⟩
  refine ⟨hsub, fun i z hz => Finset.sum_congr rfl fun p hp => lowerLog_eq_log (Or.inl ?_),
    fun i j h z hz w hw => congrArg (2 * ·) (lowerLog_eq_log (Or.inr ?_))⟩
  · rw [Complex.sub_im, LawrenceCover.im_eq_zero_of_mem hp, sub_zero]
    exact hz.1
  · rw [Complex.sub_re, sub_pos]
    exact LawrenceCover.re_lt_re_of_mem_strip (J.strictMono h) (hsub i hz) (hsub j hw)

/-- Both give the same class of degree `k`. -/
theorem localClass_rays (J : Fin k ↪o Fin m) :
    (LawrenceCover.rays J).toSlotData.chart.localClass ℤ k =
      (Config.raySlots J J.injective).toSlotData.chart.localClass ℤ k := by
  refine (Config.PlanarSlots.localClass_eq_of_restricts ℤ (restricts_rays J) (fun i z hz => rfl)
    (fun i z hz h0 => ⟨hz.2, ?_⟩) k).symm
  have h1 : (z.1 : ℂ).re - standardCoord m (J i) = 0 := h0
  rw [h1, abs_zero, zero_mul]
  norm_num

/-- The official pairing is the one of the coordinates `Braid.Config.raySlots`. -/
theorem rayPairing_eq (J : Fin k ↪o Fin m)
    (y : (singularChainComplexB ℤ (LawrenceCover (standardPunctures m) k)).homology k) :
    LawrenceCover.rayPairing J y = (Config.raySlots J J.injective).toSlotData.chart.pairing ℤ
      (PlatDisc.orientationFunctional k)
        (Config.raySlots J J.injective).toSlotData.translatesLocallyFinite y := by
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  show PlatDisc.orientationFunctional k _ = PlatDisc.orientationFunctional k _
  rw [localClass_rays J]

/-- The orientation of `ℝ^k` determines a class of degree `k` by its value. -/
theorem orientationFunctional_injective (k : ℕ) :
    Function.Injective (PlatDisc.orientationFunctional k) :=
  (Classical.choose (PlatDisc.exists_orientationFunctional k)).injective

/-- **The classes of the rays.**  The coefficient of the official pairing at a covering
transformation `g` is the value of the class of the rays on the translate by `g⁻¹`. -/
theorem coeff_rayPairing (J : Fin k ↪o Fin m)
    (y : (singularChainComplexB ℤ (LawrenceCover (standardPunctures m) k)).homology k)
    (g : Multiplicative (Fin 2 → ℤ)) :
    (LawrenceCover.rayPairing J y).coeff g = PlatDisc.orientationFunctional k
      ((Config.rayClass ℤ J J.injective).hom ((HomologicalComplex.homologyMap (singularChainMap ℤ
        (ZeroSetChart.smulMap g⁻¹ : C(LawrenceCover (standardPunctures m) k,
          LawrenceCover (standardPunctures m) k))) k).hom y)) := by
  rw [rayPairing_eq]
  rfl

/-- The class of the rays takes the value `z` on `y` exactly when the coefficient of the official
pairing at the trivial covering transformation is the value of the orientation on `z`. -/
theorem rayClass_eq_iff (J : Fin k ↪o Fin m)
    (y : (singularChainComplexB ℤ (LawrenceCover (standardPunctures m) k)).homology k) (z) :
    (Config.rayClass ℤ J J.injective).hom y = z ↔
      (LawrenceCover.rayPairing J y).coeff 1 = PlatDisc.orientationFunctional k z := by
  have e : (ZeroSetChart.smulMap (1 : Multiplicative (Fin 2 → ℤ))⁻¹ :
      C(LawrenceCover (standardPunctures m) k, LawrenceCover (standardPunctures m) k)) = .id _ := by
    ext x
    simp [ZeroSetChart.smulMap]
  rw [coeff_rayPairing, (orientationFunctional_injective k).eq_iff, e, singularChainMap_id,
    HomologicalComplex.homologyMap_id]
  rfl

/-- **The functional of a set of punctures** is the official one. -/
theorem rayFunctional_eq {R : Type*} [CommRing R] (u : Rˣ) (S : Finset (Fin m))
    (y : (singularChainComplexB ℤ (LawrenceCover (standardPunctures m) k)).homology k) :
    Config.rayFunctional u (PlatDisc.orientationFunctional k) S y =
      LawrenceCover.rayFunctional u S y := by
  rw [Config.rayFunctional, LawrenceCover.rayFunctional]
  split_ifs with h
  · rw [LinearMap.comp_apply, rayPairing_eq]
    rfl
  · rfl

end Published3.Links.LawrenceRays
