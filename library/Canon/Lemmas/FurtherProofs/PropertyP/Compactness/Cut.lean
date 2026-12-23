/-
Connections which are changed on a closed set so that little energy is left there.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.LocalGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution

/-!
# Cutting energy off

A connection `A` is changed to `A'`, up to a gauge transformation only on a closed set `Z`, so that
little energy is left on `Z` and the error of the perturbed equation of anti-self-duality grows only
little.  The exponent `12 / 5` is one for which the estimates in a slice for the gauge group work.

## Main definition

* `FurtherProofs.PropertyP.IsCut he P A A' Z η`: the change from `A` to `A'` on the set `Z`.

## Main results

* `FurtherProofs.PropertyP.IsCut.of_norm_le`: a change behind a time.
* `FurtherProofs.PropertyP.IsCut.energyDensity_eq`: the energy off the set.
* `FurtherProofs.PropertyP.IsCut.trans`: changes one after the other.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {A A' A'' : Fin 4 → M → ℍ[ℝ]} {Z Z' : Set M} {η η' : ℝ≥0∞}

/-- The connection `A'` is a transform of `A` off the closed set `Z`, it has energy at most `η` on
`Z`, and the error of the equation on any set is at most the old one off `Z` plus `η`. -/
structure IsCut (he : IsLocalFrameOn I E ∞ e univ) (P : Perturbation (I := I) e q)
    (A A' : Fin 4 → M → ℍ[ℝ]) (Z : Set M) (η : ℝ≥0∞) : Prop where
  isConnection : IsConnection I q A'
  isClosed : IsClosed Z
  exists_gauge : ∃ u : M → ℍ[ℝ], IsTwisted q u ∧ ∀ x ∉ Z, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧
    ‖u x‖ = 1 ∧ ∀ i, A' i x = gaugeTransform e u A i x
  lintegral_le : ∫⁻ x in Z, ENNReal.ofReal (energyDensity he A' x) ∂frameVolume e ≤ η
  eLpNorm_restrict_le : ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), ∀ S : Set M,
    eLpNorm (selfDualForm (selfDualCurvature he A' + P.toFun A')) p ((frameVolume e).restrict S) ≤
      eLpNorm (selfDualForm (selfDualCurvature he A + P.toFun A)) p
        ((frameVolume e).restrict (S \ Z)) + η

/-- Norms on unions. -/
theorem eLpNorm_restrict_union_le {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (f : X → V) (S T : Set X) :
    eLpNorm f p (μ.restrict (S ∪ T)) ≤
      eLpNorm f p (μ.restrict S) + eLpNorm f p (μ.restrict T) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp1 : 1 ≤ p.toReal := (ENNReal.toReal_mono hp' hp).trans_eq' ENNReal.toReal_one.symm
  refine (eLpNorm_mono_measure f (Measure.restrict_union_le S T)).trans ?_
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp', lintegral_add_measure]
  exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity) ((div_le_one (by linarith)).2 hp1)

/-- Norms on parts of a space of a function which is changed on a set. -/
theorem eLpNorm_restrict_le_add {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} {Z : Set X} {f f' : X → V} {g : X → ℝ≥0∞} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hZ : MeasurableSet Z) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (h : ∀ x, ‖f' x‖ₑ ≤ ‖Zᶜ.indicator f x‖ₑ + g x) (S : Set X) :
    eLpNorm f' p (μ.restrict S) ≤ eLpNorm f p (μ.restrict (S \ Z)) + eLpNorm g p μ := by
  refine (eLpNorm_mono_enorm (g := fun x => ‖Zᶜ.indicator f x‖ₑ + g x) h).trans ?_
  refine (eLpNorm_add_le (hf.indicator hZ.compl).restrict.enorm.aestronglyMeasurable hg.restrict
    hp).trans (add_le_add (le_of_eq ?_) (eLpNorm_mono_measure _ Measure.restrict_le_self))
  rw [eLpNorm_enorm, eLpNorm_indicator_eq_eLpNorm_restrict hZ.compl,
    Measure.restrict_restrict hZ.compl, inter_comm, sdiff_eq]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- Gauge transformations near a point act from the right. -/
theorem gaugeTransform_mul_apply {u v : M → ℍ[ℝ]} {x : M} (hu : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) u x)
    (hv : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) v x) (hu0 : u x ≠ 0) (A : Fin 4 → M → ℍ[ℝ]) (i : Fin 4) :
    gaugeTransform e (u * v) A i x = gaugeTransform e v (gaugeTransform e u A) i x := by
  have h : frameDeriv e i (u * v) x = u x * frameDeriv e i v x + frameDeriv e i u x * v x :=
    frameDeriv_fun_mul e i hu hv
  have h1 : (u x)⁻¹ * (u x * frameDeriv e i v x) = frameDeriv e i v x := by
    rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
  simp only [gaugeTransform, Pi.mul_apply, h, mul_inv_rev, mul_add, add_mul]
  rw [mul_assoc (v x)⁻¹ (u x)⁻¹ (u x * _), h1]
  noncomm_ring

namespace IsCut

theorem refl (hA : IsConnection I q A) (hq : ∀ g, q g ≠ 0) : IsCut he P A A ∅ 0 where
  isConnection := hA
  isClosed := isClosed_empty
  exists_gauge := ⟨1, fun g x => by simp [hq g], fun x _ => ⟨contMDiff_const x, norm_one,
    fun i => by rw [gaugeTransform_one]⟩⟩
  lintegral_le := by simp
  eLpNorm_restrict_le _ _ _ := by rw [sdiff_empty, add_zero]

theorem mono (h : IsCut he P A A' Z η) (hη : η ≤ η') : IsCut he P A A' Z η' :=
  { h with
    lintegral_le := h.lintegral_le.trans hη
    eLpNorm_restrict_le := fun p hp S =>
      (h.eLpNorm_restrict_le p hp S).trans (add_le_add le_rfl hη) }

/-- **The error of the equation** grows only little. -/
theorem eLpNorm_le (h : IsCut he P A A' Z η) (p : ℝ≥0∞) (hp : p ∈ ({2, 12 / 5} : Set ℝ≥0∞)) :
    eLpNorm (selfDualForm (selfDualCurvature he A' + P.toFun A')) p (frameVolume e) ≤
      eLpNorm (selfDualForm (selfDualCurvature he A + P.toFun A)) p (frameVolume e) + η := by
  have h1 := h.eLpNorm_restrict_le p hp univ
  rw [Measure.restrict_univ] at h1
  exact h1.trans (add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self) le_rfl)

/-- **A change behind the time `c`.**  If the new energy and the new error of the equation behind
this time are bounded, and vanish off a set of finite volume, then little of them is left. -/
theorem of_norm_le {τ : M → ℝ} {c : ℝ} (hτ : Continuous τ) (hq : ∀ g, q g ≠ 0)
    (hA : IsConnection I q A) (hA' : IsConnection I q A')
    (h0 : ∀ x, τ x < c → ∀ i, A' i x = A i x)
    (h1 : ∀ x, τ x < c → selfDualForm (selfDualCurvature he A' + P.toFun A') x =
      selfDualForm (selfDualCurvature he A + P.toFun A) x)
    {S : Set M} (hS : MeasurableSet S) {W δ δ' : ℝ} (hW : 1 ≤ W)
    (hSW : frameVolume e S ≤ ENNReal.ofReal W) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (h2 : ∀ x, c ≤ τ x → energyDensity he A' x ≤ S.indicator (fun _ => δ) x)
    (h3 : ∀ x, c ≤ τ x → ‖selfDualForm (selfDualCurvature he A' + P.toFun A') x‖ ≤
      S.indicator (fun _ => δ') x) :
    IsCut he P A A' {x | c ≤ τ x} (ENNReal.ofReal ((δ + δ') * W)) where
  isConnection := hA'
  isClosed := isClosed_le continuous_const hτ
  exists_gauge := ⟨1, fun g x => by simp [hq g], fun x hx => ⟨contMDiff_const x, norm_one,
    fun i => by rw [gaugeTransform_one, h0 x (not_le.1 hx)]⟩⟩
  lintegral_le := by
    refine (setLIntegral_mono' (g := S.indicator fun _ => ENNReal.ofReal δ)
      (isClosed_le continuous_const hτ).measurableSet fun x hx => ?_).trans ?_
    · refine (ENNReal.ofReal_le_ofReal (h2 x hx)).trans_eq ?_
      by_cases hx : x ∈ S <;> simp [hx]
    · refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [lintegral_indicator_const hS]
      refine (mul_le_mul_right hSW _).trans ?_
      rw [← ENNReal.ofReal_mul hδ]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  eLpNorm_restrict_le p hp T := by
    have hf : AEStronglyMeasurable (selfDualForm (selfDualCurvature he A + P.toFun A))
        (frameVolume e) := by
      have hF := fun i j => (contMDiff_curvature he (fun i => (hA i).1) i j).continuous
      exact (continuous_selfDualForm fun i => ((hF _ _).add (hF _ _)).add
        (P.contMDiff i hA).continuous).aestronglyMeasurable
    have hp1 : 1 ≤ p ∧ p ≠ ⊤ := by
      rcases hp with rfl | rfl
      · exact ⟨one_le_two, ENNReal.ofNat_ne_top⟩
      · refine ⟨?_, (ENNReal.div_lt_top ENNReal.ofNat_ne_top (by norm_num)).ne⟩
        rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
        norm_num
    have h5 : frameVolume e S ^ (1 / p.toReal) ≤ ENNReal.ofReal W := by
      have h6 : 1 ≤ p.toReal := (ENNReal.toReal_mono hp1.2 hp1.1).trans_eq' ENNReal.toReal_one.symm
      refine (ENNReal.rpow_le_rpow hSW (by positivity)).trans ?_
      exact (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hW)
        ((div_le_one (by linarith)).2 h6)).trans_eq (ENNReal.rpow_one _)
    refine (eLpNorm_restrict_le_add hp1.1 (isClosed_le continuous_const hτ).measurableSet hf
      (g := S.indicator fun _ => ENNReal.ofReal δ')
      (aestronglyMeasurable_const.indicator hS) (fun x => ?_) T).trans (add_le_add le_rfl ?_)
    · rcases lt_or_ge (τ x) c with hx | hx
      · rw [h1 x hx, indicator_of_mem (not_le.2 hx)]
        exact le_self_add
      · refine le_add_left ?_
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal (h3 x hx)).trans_eq ?_
        by_cases hx : x ∈ S <;> simp [hx]
    · rw [eLpNorm_indicator_const hS (zero_lt_one.trans_le hp1.1).ne' hp1.2, enorm_eq_self]
      refine (mul_le_mul_right h5 _).trans ?_
      rw [← ENNReal.ofReal_mul hδ']
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

variable [BoundarylessManifold I M] [T2Space M]

/-- The curvature off the set. -/
theorem exists_curvature_eq (h : IsCut he P A A' Z η)
    (hA : IsConnection I q A) {x : M} (hx : x ∉ Z) :
    ∃ v : ℍ[ℝ], ‖v‖ = 1 ∧ ∀ i j, curvature he A' i j x = v⁻¹ * curvature he A i j x * v := by
  obtain ⟨u, -, hu⟩ := h.exists_gauge
  refine ⟨u x, (hu x hx).2.1, fun i j => ?_⟩
  rw [← curvature_gaugeTransform_of_contMDiffOn he h.isClosed.isOpen_compl
    (fun y hy => (hu y hy).1.contMDiffWithinAt) (fun y hy => (hu y hy).2.1) hx (fun i => (hA i).1)]
  exact curvature_congr he (fun k => Filter.eventually_of_mem (h.isClosed.isOpen_compl.mem_nhds hx)
    fun y hy => (hu y hy).2.2 k) i j

/-- **The energy off the set** does not change. -/
theorem energyDensity_eq (h : IsCut he P A A' Z η)
    (hA : IsConnection I q A) {x : M} (hx : x ∉ Z) :
    energyDensity he A' x = energyDensity he A x := by
  obtain ⟨v, hv, h1⟩ := h.exists_curvature_eq hA hx
  simp [energyDensity, h1, hv]

theorem norm_selfDualCurvature_eq (h : IsCut he P A A' Z η)
    (hA : IsConnection I q A) {x : M} (hx : x ∉ Z) (i : Fin 3) :
    ‖selfDualCurvature he A' i x‖ = ‖selfDualCurvature he A i x‖ := by
  obtain ⟨v, hv, h1⟩ := h.exists_curvature_eq hA hx
  simp [selfDualCurvature, selfDual, h1, ← add_mul, ← mul_add, hv]

/-- **Changes one after the other.** -/
theorem trans (h : IsCut he P A A' Z η) (h' : IsCut he P A' A'' Z' η')
    (hq : ∀ g, q g ≠ 0) : IsCut he P A A'' (Z ∪ Z') (η + η') where
  isConnection := h'.isConnection
  isClosed := h.isClosed.union h'.isClosed
  exists_gauge := by
    obtain ⟨u, hut, hu⟩ := h.exists_gauge
    obtain ⟨v, hvt, hv⟩ := h'.exists_gauge
    refine ⟨u * v, hut.mul hq hvt, fun x hx => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hu x fun hx' => hx (.inl hx')
    obtain ⟨h4, h5, h6⟩ := hv x fun hx' => hx (.inr hx')
    refine ⟨contDiff_mul.contMDiff.contMDiffAt.comp x (h1.prodMk_space h4),
      by rw [Pi.mul_apply, norm_mul, h2, h5, one_mul], fun i => ?_⟩
    rw [gaugeTransform_mul_apply (h1.mdifferentiableAt (by simp)) (h4.mdifferentiableAt (by simp))
      (norm_ne_zero_iff.1 (h2 ▸ one_ne_zero)), h6, gaugeTransform, gaugeTransform, h3]
  lintegral_le := by
    have hA' := h.isConnection
    rw [union_comm, ← union_sdiff_self]
    refine (lintegral_union_le _ _ _).trans ((add_le_add h'.lintegral_le ?_).trans_eq
      (add_comm η' η))
    rw [setLIntegral_congr_fun (h.isClosed.measurableSet.diff h'.isClosed.measurableSet)
      fun x hx => congrArg ENNReal.ofReal (h'.energyDensity_eq hA' hx.2)]
    exact (lintegral_mono_set sdiff_subset).trans h.lintegral_le
  eLpNorm_restrict_le p hp S := (h'.eLpNorm_restrict_le p hp S).trans
    ((add_le_add (h.eLpNorm_restrict_le p hp _) le_rfl).trans_eq
      (by rw [sdiff_sdiff, union_comm, add_assoc]))

end IsCut

end FurtherProofs.PropertyP
