/-
The derivative of a perturbation vanishes where the perturbation does.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.GaugeDirection
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Pairing

/-!
# The derivative of a perturbation off its support

The derivative of a perturbation vanishes where the perturbation does.  If the perturbation is a
slice term on a product end, multiplied by a function of the time which vanishes before the time
`t₀`, then the derivative vanishes before this time.

## Main results

* `FurtherProofs.PropertyP.Perturbation.deriv_eq_zero_of_forall_mem_support`: the derivative on an
  open set.
* `FurtherProofs.PropertyP.Perturbation.IsEndTerm.deriv_eq_zero`: slice terms on a product end.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {P : Perturbation (I := I) e q}
  {A a : Fin 4 → M → ℍ[ℝ]}

/-- **The derivative of a perturbation** vanishes on an open set if it vanishes on the part of it
in the support of the perturbation. -/
theorem deriv_eq_zero_of_forall_mem_support (he : IsLocalFrameOn I E ∞ e univ)
    (hA : IsConnection I q A) (ha : IsConnection I q a) {O : Set M} (hO : IsOpen O) {i : Fin 3}
    (h : ∀ x ∈ O, x ∈ P.support → P.deriv A a i x = 0) {x : M} (hx : x ∈ O) :
    P.deriv A a i x = 0 := by
  have := isOpenPosMeasure_frameVolume he
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  obtain ⟨L, hL, hL'⟩ := P.exists_isCompact hK
  have hac : Continuous (formSize a) := continuous_finsetSum _ fun i _ => (ha i).1.continuous.enorm
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn (f := fun y => ∑ i, ‖a i y‖)
    (continuous_finsetSum _ fun i _ => (ha i).1.continuous.norm).continuousOn
  have hLC : ∀ y, L.indicator (formSize a) y ≤ (C.toNNReal : ℝ≥0∞) := fun y => by
    by_cases hy : y ∈ L
    · rw [indicator_of_mem hy, formSize, ← ENNReal.ofReal]
      refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC y hy)))
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
      exact Finset.sum_congr rfl fun i _ => (ofReal_norm _).symm
    · rw [indicator_of_notMem hy]
      exact zero_le
  have h1 : ∀ᵐ y ∂frameVolume e, y ∈ K → P.majorant.toFun (formSize a) y ≠ ⊤ := by
    filter_upwards [P.majorant.ae_ne_top (hac.measurable.indicator hL.isClosed.measurableSet) hLC]
      with y hy hyK
    rwa [hL' _ (L.indicator (formSize a)) (fun z hz => (indicator_of_mem hz _).symm) hyK]
  have h2 : ∀ y, y ∉ P.support → P.majorant.toFun (formSize a) y ≠ ⊤ → P.deriv A a i y = 0 :=
    fun y hy hyt => by
      have h3 : ∀ t : ℝ≥0, 0 < t → ‖P.deriv A a i y‖ₑ ≤
          t * P.majorant.toFun (formSize a) y ^ 2 := fun t ht => by
        have hta : IsConnection I q ((t : ℝ) • a) :=
          ha.fun_smul (φ := fun _ => t) contMDiff_const fun _ _ => rfl
        have h4 := (Finset.single_le_sum (f := fun i => ‖(P.toFun (A + (t : ℝ) • a) - P.toFun A -
          P.deriv A ((t : ℝ) • a)) i y‖ₑ) (fun _ _ => zero_le) (Finset.mem_univ i)).trans
          (P.formSize_sub_le y hA hta)
        have h5 : formSize ((t : ℝ) • a) = fun z => t * formSize a z := funext fun z => by
          simp [formSize, Finset.mul_sum, enorm_smul]
        rw [h5, P.majorant.smul t hac.measurable, P.deriv_smul _ hA ha] at h4
        simp only [Pi.sub_apply, Pi.smul_apply, P.eq_zero i hy, sub_self, zero_sub, enorm_neg,
          enorm_smul] at h4
        rw [mul_pow, sq (t : ℝ≥0∞), mul_assoc, Real.enorm_eq_ofReal t.coe_nonneg,
          ENNReal.ofReal_coe_nnreal] at h4
        exact (ENNReal.mul_le_mul_iff_right (by simpa using ht.ne') ENNReal.coe_ne_top).1 h4
      have h4 : Tendsto (fun t : ℝ≥0 => t * P.majorant.toFun (formSize a) y ^ 2) (𝓝[>] 0)
          (𝓝 0) := by
        have h5 := (ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.2 (tendsto_id (α := ℝ≥0)
          (x := 𝓝 0))) (Or.inr (ENNReal.pow_ne_top (n := 2) hyt))).mono_left
            (nhdsWithin_le_nhds (s := Ioi 0))
        rwa [ENNReal.coe_zero, zero_mul] at h5
      exact enorm_eq_zero.1 (nonpos_iff_eq_zero.1
        (ge_of_tendsto h4 (eventually_nhdsWithin_of_forall h3)))
  have hU : IsOpen (interior K ∩ O) := isOpen_interior.inter hO
  have h3 : EqOn (P.deriv A a i) 0 (interior K ∩ O) := by
    refine Measure.eqOn_open_of_ae_eq (μ := frameVolume e) ?_ hU
      (P.contMDiff_deriv i hA ha).continuous.continuousOn continuousOn_const
    refine (ae_restrict_iff' hU.measurableSet).2 ?_
    filter_upwards [h1] with y hy hy'
    exact (em (y ∈ P.support)).elim (h y hy'.2) fun h => h2 y h (hy (interior_subset hy'.1))
  exact h3 ⟨mem_interior_iff_mem_nhds.2 hxK, hx⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [MulAction G N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {hf : IsLocalFrameOn J E' ∞ f univ} {S : SliceTerm hf q} {ρ : ℝ → ℝ}

omit [BoundarylessManifold I M] [T2Space M] in
/-- The derivative of a slice term on a product end vanishes where the function of the time does. -/
theorem IsEndTerm.deriv_eq_zero_of_eq_zero (hP : P.IsEndTerm S τ R j ρ)
    (h : IsProductEnd G f e τ R j) (hA : IsConnection I q A) (ha : IsConnection I q a) {x : M}
    (hx : 0 < τ x) (hρ : ρ (τ x) = 0) (i : Fin 3) : P.deriv A a i x = 0 := by
  obtain ⟨⟨t, y⟩, hp, rfl⟩ := j.image_source_eq_target.superset (h.target_eq.superset hx)
  rw [h.source_eq] at hp
  have ht : 0 < t := hp.1
  rw [h.height (t, y) ht] at hρ
  have h1 := sum_norm_selfDualTurn_sq (h.turn_mem y) fun k => P.deriv A a k (j (t, y))
  simp only [hP.deriv_eq _ y hA ha ht, hρ, zero_smul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero] at h1
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h1.symm i (Finset.mem_univ i)))

/-- **The derivative of a slice term on a product end** vanishes before the time `t₀`. -/
theorem IsEndTerm.deriv_eq_zero (hP : P.IsEndTerm S τ R j ρ) (h : IsProductEnd G f e τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (hτ : Continuous τ) (hP0 : P.support ⊆ {x | 0 < τ x})
    {t₀ : ℝ} (hρ : ∀ t < t₀, ρ t = 0) (hA : IsConnection I q A) (ha : IsConnection I q a) {x : M}
    (hx : τ x < t₀) (i : Fin 3) : P.deriv A a i x = 0 :=
  deriv_eq_zero_of_forall_mem_support he hA ha (O := {x | τ x < t₀}) (isOpen_lt hτ continuous_const)
    (fun _ hx hxP => hP.deriv_eq_zero_of_eq_zero h hA ha (hP0 hxP) (hρ _ hx) i) hx

end FurtherProofs.PropertyP.Perturbation
