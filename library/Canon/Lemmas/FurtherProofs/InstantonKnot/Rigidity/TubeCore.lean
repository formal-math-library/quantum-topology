/-
The part of a flat tube near the axis.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CirclePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeSections

/-!
# Near the axis of a flat tube

The term of the parallel circles in a flat tube lives on a shell about the axis, and it depends on
the connection on this shell only.  So the connection near the axis does not matter for it.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.disjoint_core_shell`: the part near the axis and the
  shell.
* `FurtherProofs.InstantonKnot.FlatTube.circleTerm_congr`: the term depends on the connection on
  the shell only.
* `FurtherProofs.InstantonKnot.FlatTube.curvature_eq_zero`: flat connections near a point.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.FlatTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {ℓ c σ ρ R r : ℝ} (U : FlatTube T ℓ c σ ρ)
  {F : QuaternionBundle T} {A A' : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

/-- The part of the tube near the axis does not meet the shell. -/
theorem disjoint_core_shell (hσ : σ < 0) (hr : r < R / 2) (hR0 : 0 < R) (hR : R < ρ) :
    Disjoint (U.core r) (U.shell R) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨v, hv, rfl⟩ h
  have hv' : ‖v.2‖ < R / 2 := hv.trans_lt hr
  exact hv'.not_ge ((U.map_mem_shell_iff ⟨hσ.trans_le (norm_nonneg _), by linarith⟩
    (by linarith) hR).1 h).1

variable [CompleteSpace E]

/-- **The term of the parallel circles** depends on the connection on the shell only. -/
theorem circleTerm_congr (hσ : σ < R / 2) (hR : R < ρ) (h : ∀ x ∈ U.shell R, A x = A' x) :
    U.circleTerm F R r A = U.circleTerm F R r A' := by
  refine indicator_congr fun x hx => ?_
  have h1 : U.holonomy F A x = U.holonomy F A' x := by
    obtain ⟨v, hv, rfl⟩ := hx
    have hv' : v ∈ tubeDomain σ ρ := ⟨hσ.trans_le hv.1, hv.2.trans_lt hR⟩
    have h2 : F.alongCurve U.gauge A (fun s => U.map (v.1 + s, v.2)) =
        F.alongCurve U.gauge A' fun s => U.map (v.1 + s, v.2) := funext fun s => by
      rw [QuaternionBundle.alongCurve, QuaternionBundle.alongCurve,
        h _ ⟨(v.1 + s, v.2), hv, rfl⟩]
    rw [U.holonomy_map hv', U.holonomy_map hv', h2]
  simp only [h1]

/-- The term of the parallel circles is a two-form, without a component of degree zero. -/
theorem circleTerm_apply_zero (hσ : σ < R / 2) (hR : R < ρ) (x : M) :
    U.circleTerm F R r A x 0 = 0 := by
  by_cases hx : x ∈ U.shell R
  · have hk : x ∈ T.source U.gauge := by
      obtain ⟨v, hv, rfl⟩ := hx
      exact U.map_mem ⟨hσ.trans_le hv.1, hv.2.trans_lt hR⟩
    refine (F.turn U.gauge x).map_eq_zero_iff.1 ((F.isParallel_values_proj.turn hk _).trans ?_)
    rw [circleTerm, MetricBundle.ofGauge, indicator_of_mem hx,
      LinearIsometryEquiv.apply_symm_apply]
    rfl
  · rw [circleTerm, MetricBundle.ofGauge, indicator_of_notMem hx, PiLp.zero_apply]

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

/-- **A connection is flat** at a point near which it is constant in the gauge of the tube, with one
direction as the values. -/
theorem curvature_eq_zero (hc : c ≠ 0) {v : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ tubeDomain σ ρ) (hA : F.IsConnection A) {b : Fin 4 → ℝ} {q : ℍ[ℝ]}
    (h : ∀ᶠ w in 𝓝 v, ∀ (hw : w ∈ tubeDomain σ ρ) i,
      F.localForm U.gauge A i ⟨U.map w, U.map_mem hw⟩ = b i • q) (i j : Fin 4) :
    F.curvature A i j (U.map v) = 0 := by
  classical
  let β (i : Fin 4) (w : ℝ × EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
    if hw : w ∈ tubeDomain σ ρ then c • F.localForm U.gauge A i ⟨U.map w, U.map_mem hw⟩ else 0
  have h1 (i : Fin 4) : β i =ᶠ[𝓝 v] fun _ => c • b i • q := by
    filter_upwards [h, (isOpen_tubeDomain σ ρ).mem_nhds hv] with w hw hw'
    simp only [β, dif_pos hw', hw hw']
  let x : T.piece U.gauge := ⟨U.map v, U.map_mem hv⟩
  have h2 (i j : Fin 4) : PropertyP.curvature (T.isLocalFrameOn_gaugeFrame U.gauge)
      (F.localForm U.gauge A) i j x = 0 := by
    have h3 := U.curvature_localForm hA.1 hv (b := β) (fun i w hw => dif_pos hw) i j
    rw [(h1 i).fderiv_eq, (h1 j).fderiv_eq, (h1 i).self_of_nhds, (h1 j).self_of_nhds] at h3
    simpa [hc, Ring.lie_def, smul_smul, mul_comm, mul_left_comm] using h3
  have h3 := PropertyP.two_mul_energyDensity (T.isLocalFrameOn_gaugeFrame U.gauge)
    (F.localForm U.gauge A) x
  rw [QuaternionBundle.energyDensity_localForm (hA.1.isDiffAt _), F.two_mul_energyDensity] at h3
  simp only [h2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at h3
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    sq_nonneg _).1 h3 i (Finset.mem_univ i)
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h4 j (Finset.mem_univ j)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)

end FurtherProofs.InstantonKnot.FlatTube
