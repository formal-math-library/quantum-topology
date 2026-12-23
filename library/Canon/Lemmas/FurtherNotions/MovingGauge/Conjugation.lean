/-
Gauge transformations which depend on the time, on the classes of sections over the cylinder.
-/
import Canon.Lemmas.GaugeAnalysis.InstantonChain.GaugeFraming

/-!
# Conjugation by moving unit quaternions

Conjugation by a measurable field of unit quaternions over `ℝ × S³` is an automorphism of the
classes of sections that keeps the weighted norms of the metrics.  If such fields converge
pointwise, then so do the conjugates of each square integrable section.

## Main definitions

* `FurtherNotions.MovingGauge.IsConjInvariant`: pointwise norms which conjugation keeps.
* `FurtherNotions.MovingGauge.pathConj`: paths of pairs conjugated at each time.
* `FurtherNotions.MovingGauge.IsUnitPath`: measurable fields of unit quaternions.
* `FurtherNotions.MovingGauge.IsUnitPath.conj`: **conjugation** on classes.

## Main results

* `FurtherNotions.MovingGauge.IsUnitPath.normSq_conj`: the weighted norms.
* `FurtherNotions.MovingGauge.tendsto_conj`: **strong convergence**.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology NNReal ENNReal
open MeasureTheory Filter Metric SingularInstanton

noncomputable section

namespace FurtherNotions.MovingGauge

variable {ε : ℝ}

/-- The value `v` conjugated by the quaternion `q`. -/
def conjValue (q : ℍ[ℝ]) (v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) :=
  (star q * v.1 * q, fun a => star q * v.2 a * q)

theorem continuous_conjValue : Continuous (Function.uncurry conjValue) := by
  unfold conjValue Function.uncurry
  fun_prop

theorem conjValue_add (q : ℍ[ℝ]) (v w : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    conjValue q (v + w) = conjValue q v + conjValue q w := by
  simp [conjValue, mul_add, add_mul, Prod.ext_iff, funext_iff]

theorem conjValue_smul (q : ℍ[ℝ]) (c : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    conjValue q (c • v) = c • conjValue q v := by
  simp [conjValue, Prod.ext_iff, funext_iff]

@[simp]
theorem conjValue_zero (q : ℍ[ℝ]) : conjValue q 0 = 0 := by
  simp [conjValue, Prod.ext_iff, funext_iff]

theorem conjValue_star_conjValue {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    conjValue (star q) (conjValue q v) = v := by
  have h0 : q ≠ 0 := fun h => by simp [h] at hq
  have h1 : q * star q = 1 := by
    rw [← GaugeAnalysis.InstantonChain.inv_eq_star hq]
    exact mul_inv_cancel₀ h0
  have h2 (x : ℍ[ℝ]) : q * (star q * x * q) * star q = x := by
    rw [mul_assoc (star q), ← mul_assoc q, h1, one_mul, mul_assoc, h1, mul_one]
  simp [conjValue, h2]

theorem valueForm_conjValue {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (G : Gram) (x : ℍ[ℝ])
    (v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) : valueForm G x (conjValue q v) = valueForm G x v := by
  have h := SingularInstanton.inner_conj hq
  simp only [GaugeAnalysis.InstantonChain.inv_eq_star hq] at h
  simp [valueForm, conjValue, h, hq]

theorem valueInner_conjValue {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (v w : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    valueInner v (conjValue q w) = valueInner (conjValue (star q) v) w := by
  have h := SingularInstanton.inner_conj_right hq
  simp only [GaugeAnalysis.InstantonChain.inv_eq_star hq] at h
  simp [valueInner, conjValue, h]

/-- The pointwise norm `N` does not change when the value is conjugated by a unit quaternion. -/
def IsConjInvariant (N : PairPath → ℝ → ℍ[ℝ] → ℝ) : Prop :=
  ∀ ⦃q : ℍ[ℝ]⦄ ⦃u w : PairPath⦄ ⦃p : ℝ × EuclideanSpace ℝ (Fin 4)⦄, ‖q‖ = 1 →
    valueAt w p = conjValue q (valueAt u p) →
      N w p.1 (toQuaternion p.2) = N u p.1 (toQuaternion p.2)

theorem isConjInvariant_pairNorm (G : Gram) : IsConjInvariant fun u t => pairNorm G (u t) :=
  fun _ u _ p hq h => congrArg Real.sqrt ((congrArg (valueForm G (toQuaternion p.2)) h).trans
    (valueForm_conjValue hq G _ (valueAt u p)))

/-- Conjugation of a path of pairs by a path of functions. -/
def pathConj (k : ℝ → ℍ[ℝ] → ℍ[ℝ]) (u : PairPath) : PairPath := fun t => gaugeConj (k t) u t

/-- A measurable field of unit quaternions over the cylinder. -/
structure IsUnitPath (k : ℝ → ℍ[ℝ] → ℍ[ℝ]) : Prop where
  norm_eq_one (t : ℝ) (x : ℍ[ℝ]) : ‖k t x‖ = 1
  aestronglyMeasurable : AEStronglyMeasurable
    (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => k p.1 (toQuaternion p.2)) cylinderMeasure

namespace IsUnitPath

variable {k : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hk : IsUnitPath k)
include hk

theorem valueAt_pathConj (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)) :
    valueAt (pathConj k u) p = conjValue (k p.1 (toQuaternion p.2)) (valueAt u p) := by
  simp [valueAt, pathConj, gaugeConj, conjValue,
    GaugeAnalysis.InstantonChain.inv_eq_star (hk.norm_eq_one _ _)]

protected theorem star : IsUnitPath fun t x => star (k t x) where
  norm_eq_one t x := (norm_star _).trans (hk.norm_eq_one t x)
  aestronglyMeasurable := hk.aestronglyMeasurable.star

omit hk in
/-- Conjugation on classes, as a map. -/
private def conjFun (hk : IsUnitPath k) (u : SectionClass) : SectionClass :=
  AEEqFun.comp₂ conjValue continuous_conjValue (AEEqFun.mk _ hk.aestronglyMeasurable) u

private theorem coeFn_conjFun (u : SectionClass) : conjFun hk u =ᵐ[cylinderMeasure] fun p =>
    conjValue (k p.1 (toQuaternion p.2)) (u p) := by
  filter_upwards [AEEqFun.coeFn_comp₂ conjValue continuous_conjValue
    (AEEqFun.mk _ hk.aestronglyMeasurable) u, AEEqFun.coeFn_mk _ hk.aestronglyMeasurable]
    with p h1 h2
  rw [conjFun, h1, h2]

/-- **Conjugation** by a field of unit quaternions is an automorphism of the classes of sections. -/
def conj : SectionClass ≃ₗ[ℝ] SectionClass where
  toFun := conjFun hk
  map_add' u v := AEEqFun.ext <| by
    filter_upwards [coeFn_conjFun hk (u + v), AEEqFun.coeFn_add u v, coeFn_conjFun hk u,
      coeFn_conjFun hk v, AEEqFun.coeFn_add (conjFun hk u) (conjFun hk v)] with p h1 h2 h3 h4 h5
    rw [h1, h2, h5, Pi.add_apply, Pi.add_apply, h3, h4, conjValue_add]
  map_smul' c u := AEEqFun.ext <| by
    filter_upwards [coeFn_conjFun hk (c • u), AEEqFun.coeFn_smul c u, coeFn_conjFun hk u,
      AEEqFun.coeFn_smul c (conjFun hk u)] with p h1 h2 h3 h4
    rw [h1, h2, RingHom.id_apply, h4, Pi.smul_apply, Pi.smul_apply, h3, conjValue_smul]
  invFun := conjFun hk.star
  left_inv u := AEEqFun.ext <| by
    filter_upwards [coeFn_conjFun hk.star (conjFun hk u), coeFn_conjFun hk u] with p h1 h2
    rw [h1, h2, conjValue_star_conjValue (hk.norm_eq_one _ _)]
  right_inv u := AEEqFun.ext <| by
    filter_upwards [coeFn_conjFun hk (conjFun hk.star u), coeFn_conjFun hk.star u] with p h1 h2
    have h3 := conjValue_star_conjValue (hk.star.norm_eq_one p.1 (toQuaternion p.2)) (u p)
    rw [star_star] at h3
    rw [h1, h2, h3]

theorem coeFn_conj (u : SectionClass) : hk.conj u =ᵐ[cylinderMeasure] fun p =>
    conjValue (k p.1 (toQuaternion p.2)) (u p) := coeFn_conjFun hk u

theorem conj_symm : hk.conj.symm = hk.star.conj :=
  LinearEquiv.ext fun _ => rfl

variable {S : SobolevData} {N : PairPath → ℝ → ℍ[ℝ] → ℝ}

/-- Conjugation keeps the pointwise norm. -/
theorem energy_conj (hN : IsConjInvariant N) (u : SectionClass) :
    S.energy N (ofClass (hk.conj u)) =ᵐ[cylinderMeasure] S.energy N (ofClass u) := by
  filter_upwards [hk.coeFn_conj u] with p hp
  have h1 : N (ofClass (hk.conj u)) p.1 (toQuaternion p.2) = N (ofClass u) p.1 (toQuaternion p.2) :=
    hN (hk.norm_eq_one _ _) (by rw [valueAt_ofClass, valueAt_ofClass, hp])
  simp only [SobolevData.energy, h1]

/-- Conjugation keeps the weighted norms. -/
theorem normSq_conj (hN : IsConjInvariant N) (u : SectionClass) :
    S.normSq N ε (hk.conj u) = S.normSq N ε u := by
  rw [SobolevData.normSq_eq, SobolevData.normSq_eq]
  exact lintegral_congr_ae ((hk.energy_conj (S := S) hN u).mono fun p hp => by simp only [hp])

/-- Conjugation keeps the square integrable sections. -/
theorem conj_mem (hN : IsConjInvariant N) {u : SectionClass} (hu : u ∈ S.squareIntegrable N ε) :
    hk.conj u ∈ S.squareIntegrable N ε := by
  refine ⟨?_, (hk.normSq_conj hN u).trans_lt hu.2⟩
  filter_upwards [hu.1, hk.coeFn_conj u] with p h1 h2
  have h3 {x : ℍ[ℝ]} (hx : x.re = 0) := GaugeAnalysis.InstantonChain.re_conj_eq_zero
    (k p.1 (toQuaternion p.2)) hx
  simp only [GaugeAnalysis.InstantonChain.inv_eq_star (hk.norm_eq_one _ _)] at h3
  rw [h2]
  exact ⟨h3 h1.1, fun a => h3 (h1.2.1 a), fun h => by rw [h1.2.2 h, conjValue_zero]⟩

/-- The integral against a section of a conjugate. -/
theorem integralAgainst_pathConj (η u : PairPath) : integralAgainst η (pathConj k u) =
    integralAgainst (pathConj (fun t x => star (k t x)) η) u := by
  rw [integralAgainst_eq, integralAgainst_eq]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [hk.valueAt_pathConj, hk.star.valueAt_pathConj,
    valueInner_conjValue (hk.norm_eq_one _ _)]

end IsUnitPath

/-- **Strong convergence.**  If fields of unit quaternions converge pointwise, then so do the
conjugates of each square integrable section, in the weighted norm. -/
theorem tendsto_conj {S : SobolevData} {N : PairPath → ℝ → ℍ[ℝ] → ℝ} (hN : S.IsQuadratic N)
    (hN' : IsConjInvariant N) {k : ℕ → ℝ → ℍ[ℝ] → ℍ[ℝ]} {l : ℝ → ℍ[ℝ] → ℍ[ℝ]}
    (hk : ∀ i, IsUnitPath (k i)) (hl : IsUnitPath l)
    (h : ∀ t, ∀ x ∈ S.slice t, Tendsto (fun i => k i t x) atTop (𝓝 (l t x))) {u : SectionClass}
    (hu : u ∈ S.squareIntegrable N ε) :
    Tendsto (fun i => S.normSq N ε ((hk i).conj u - hl.conj u)) atTop (𝓝 0) := by
  have hs {j : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hj : IsUnitPath j) : S.IsSupported (hj.conj u) :=
    SobolevData.isSupported_of_mem (hj.conj_mem hN' hu)
  have hm (i : ℕ) : AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      ENNReal.ofReal (Real.exp (2 * ε * p.1) *
        S.energy N (ofClass ((hk i).conj u - hl.conj u)) p)) cylinderMeasure :=
    ((by fun_prop : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      Real.exp (2 * ε * p.1)).aemeasurable.mul
        (hN.aemeasurable _ ((hs (hk i)).sub (hs hl)))).ennreal_ofReal
  simp only [SobolevData.normSq_eq]
  have h2 : Tendsto (fun i => ∫⁻ p, ENNReal.ofReal (Real.exp (2 * ε * p.1) *
      S.energy N (ofClass ((hk i).conj u - hl.conj u)) p) ∂cylinderMeasure) atTop
        (𝓝 (∫⁻ _, 0 ∂cylinderMeasure)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun p => 4 * ENNReal.ofReal
      (Real.exp (2 * ε * p.1) * S.energy N (ofClass u) p)) hm (fun i => ?_) ?_ ?_
    · filter_upwards [hN.energy_add_smul ((hk i).conj u) (hl.conj u) (-1),
        hN.energy_eq_zero ((hs (hk i)).sub (hs hl)),
        (hk i).energy_conj (S := S) hN' u,
        hl.energy_conj (S := S) hN' u] with p h1 h2 h3 h4
      by_cases hp : toQuaternion p.2 ∈ S.slice p.1
      · have h5 := hN.add_le (ofClass ((hk i).conj u)) ((-1 : ℝ) • ofClass (hl.conj u)) p hp
        rw [hN.smul _ _ _ hp, ← h1, h3, h4] at h5
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul zero_le_four,
          show (hk i).conj u - hl.conj u = (hk i).conj u + (-1 : ℝ) • hl.conj u by module]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_le_mul_of_nonneg_left h5 (Real.exp_pos (2 * ε * p.1)).le]
      · rw [h2 hp]
        simp
    · rw [lintegral_const_mul' _ _ (by norm_num), ← SobolevData.normSq_eq]
      exact ENNReal.mul_ne_top (by norm_num) hu.2.ne
    · filter_upwards [ae_all_iff.2 fun i => AEEqFun.coeFn_sub ((hk i).conj u) (hl.conj u),
        ae_all_iff.2 fun i => (hk i).coeFn_conj u, hl.coeFn_conj u,
        ae_all_iff.2 fun i => hN.energy_eq_zero ((hs (hk i)).sub (hs hl))] with p h1 h2 h3 h4
      by_cases hp : toQuaternion p.2 ∈ S.slice p.1
      · obtain ⟨_, -, C, hC⟩ := hN.bounds {(p.1, toQuaternion p.2)} isCompact_singleton
          (by rintro _ rfl; exact hp)
        have h5 (i : ℕ) : valueAt (ofClass ((hk i).conj u - hl.conj u)) p =
            conjValue (k i p.1 (toQuaternion p.2)) (u p) -
              conjValue (l p.1 (toQuaternion p.2)) (u p) := by
          rw [valueAt_ofClass, h1, Pi.sub_apply, h2, h3]
        have h6 : Tendsto (fun i => valueAt (ofClass ((hk i).conj u - hl.conj u)) p) atTop
            (𝓝 0) := by
          simp only [h5]
          have h7 := (continuous_conjValue.tendsto _).comp
            ((h p.1 _ hp).prodMk_nhds (tendsto_const_nhds (x := u p)))
          simpa [Function.comp_def] using h7.sub_const (conjValue (l p.1 (toQuaternion p.2)) (u p))
        have h7 : Tendsto (fun i => S.energy N (ofClass ((hk i).conj u - hl.conj u)) p) atTop
            (𝓝 0) := by
          refine squeeze_zero (fun i => hN.nonneg _ _ hp) (fun i => (hC _ p rfl).2) ?_
          simpa using (h6.norm.pow 2).const_mul C
        simpa using ENNReal.tendsto_ofReal (h7.const_mul (Real.exp (2 * ε * p.1)))
      · simp [h4 _ hp]
  rwa [lintegral_zero] at h2

end FurtherNotions.MovingGauge
