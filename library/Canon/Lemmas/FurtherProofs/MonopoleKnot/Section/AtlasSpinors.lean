/-
Integrals of the spinors of pairs against the tests of a phase atlas.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.AtlasCurve
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Integrals of spinors from a phase atlas

A gauge transformation multiplies the spinors of a phase atlas by a constant.  So it multiplies
their integrals by the same constant, the character of the atlas.

## Main definitions

* `FurtherProofs.MonopoleKnot.PhaseAtlas.character`: the character.
* `FurtherProofs.MonopoleKnot.PhaseAtlas.spinors`: the integrals.

## Main results

* `FurtherProofs.MonopoleKnot.PhaseAtlas.spinors_gaugeField`: gauge transformations multiply the
  integrals by the character.
* `FurtherProofs.MonopoleKnot.PhaseAtlas.exists_norm_spinors_le`: the integrals are bounded.
* `FurtherProofs.MonopoleKnot.PhaseAtlas.exists_spinors_eq`: every complex number is such an
  integral of a pair whose spinor does not vanish.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate
open MeasureTheory Set Manifold MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

namespace PhaseAtlas

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (P : PhaseAtlas e)

/-- The constant by which a gauge transformation multiplies the spinors. -/
def character (g : Y → ℂ) : ℂ :=
  Classical.epsilon fun c => ∀ k, HasConstant e (P.weight k) (P.phase k) g c

theorem hasConstant_character {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) (k : Fin P.card) :
    HasConstant e (P.weight k) (P.phase k) g (P.character g) :=
  Classical.epsilon_spec (P.exists_constant g hg) k

theorem norm_character [Nonempty Y] {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) : ‖P.character g‖ = 1 := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨k, hk⟩ := P.exists_weight_ne_zero y
  simpa [hg.2, Complex.norm_exp_ofReal_mul_I] using
    (congrArg norm (P.hasConstant_character hg k y hk)).symm

variable (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The integrals of the spinors against `U`. -/
def spinors (U : Y → Fin P.card → ℍ[ℝ]) (x : MonopoleFloer.Field Y) : ℂ :=
  ⟨∑ k, P.spinor he u k (fun y => U y k) x,
    ∑ k, P.spinor he u k (fun y => spinorSMul (direction he u y) Complex.I (U y k)) x⟩

variable [CompactSpace Y] {he u}
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0)

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
include hu in
/-- Products of continuous spinors with a number are continuous. -/
theorem continuous_spinorSMul {U : Y → ℍ[ℝ]} (hU : Continuous U) (w : ℂ) :
    Continuous fun y => spinorSMul (direction he u y) w (U y) := by
  have hn := (contMDiff_direction he u hu.1 hu.2).continuous
  simp only [spinorSMul]
  exact hU.mul (continuous_const.sub ((imQCLM.continuous.comp hn).const_smul w.im))

include hu

/-- The integrals of the spinors, multiplied by a number. -/
theorem sum_spinor_eq {U : Y → Fin P.card → ℍ[ℝ]} (hU : Continuous U) (w : ℂ)
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    ∑ k, P.spinor he u k (fun y => spinorSMul (direction he u y) w (U y k)) x =
      (conj w * P.spinors he u U x).re := by
  have hn := contMDiff_direction he u hu.1 hu.2
  have h0 (k : Fin P.card) : P.spinor he u k (fun _ => 0) x = 0 := by simp [spinor]
  have h3 : (conj w * P.spinors he u U x).re =
      ∑ k, (w.re * P.spinor he u k (fun y => U y k) x + w.im * P.spinor he u k
        (fun y => spinorSMul (direction he u y) Complex.I (U y k)) x) := by
    simp [spinors, Finset.mul_sum, Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans h3.symm
  have hk : Continuous fun y => U y k := (continuous_apply k).comp hU
  have h1 := P.spinor_add_smul he hn k (continuous_const (y := 0)) hk w.re hx
  have h2 := P.spinor_add_smul he hn k ((continuous_const (y := 0)).add (hk.const_smul w.re))
    (continuous_spinorSMul (he := he) hu hk Complex.I) w.im hx
  rw [h0, zero_add] at h1
  rw [← h1]
  refine (congrArg (P.spinor he u k · x) (funext fun y => ?_)).trans h2
  simp [spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul, ← sub_eq_add_neg]

/-- The sum of all integrals, with the spinors multiplied by a number. -/
theorem total_eq {v : Y → P.Test} (hv : Continuous v) (w : ℂ) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) :
    P.total he u v w x =
      P.total he u v 0 x + (conj w * P.spinors he u (fun y => (v y).2.1) x).re := by
  have h0 (k : Fin P.card) : P.spinor he u k
      (fun y => spinorSMul (direction he u y) 0 ((v y).2.1 k)) x = 0 := by simp [spinor, spinorSMul]
  rw [← P.sum_spinor_eq hu (by fun_prop) w hx, total, total, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [h0]; ring

/-- **A gauge transformation multiplies the integrals of the spinors** by its constant. -/
theorem spinors_gaugeField {U : Y → Fin P.card → ℍ[ℝ]} (hU : Continuous U)
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    P.spinors he u U (gaugeField he u g x) = P.character g * P.spinors he u U x := by
  have hn := contMDiff_direction he u hu.1 hu.2
  have hv : Continuous fun y => ((0, U y, 0) : P.Test) := by fun_prop
  have h (w : ℂ) : (conj w * P.spinors he u U (gaugeField he u g x)).re =
      (conj w * (P.character g * P.spinors he u U x)).re := by
    have h1 (w) := P.total_gaugeField he hu hg (P.hasConstant_character hg)
      (fun y => (0, U y, 0)) w hx
    have h2 := h1 w
    rw [P.total_eq hu hv w (isSmoothField_gaugeField hn hg hx), h1, zero_mul,
      P.total_eq hu hv (w * conj (P.character g)) hx] at h2
    simpa [mul_assoc] using add_left_cancel h2
  refine Complex.ext (by simpa using h 1) ?_
  simpa using h Complex.I

/-- The integrals of the spinors are linear in the function against which they are taken. -/
theorem spinors_add_smul {U U' : Y → Fin P.card → ℍ[ℝ]} (hU : Continuous U) (hU' : Continuous U')
    (r : ℝ) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    P.spinors he u (fun y => U y + r • U' y) x = P.spinors he u U x + r * P.spinors he u U' x := by
  have hn := contMDiff_direction he u hu.1 hu.2
  have h (k) {U : Y → Fin P.card → ℍ[ℝ]} (hU : Continuous U) : Continuous fun y => U y k :=
    (continuous_apply k).comp hU
  have h1 (k) := P.spinor_add_smul he hn k (h k hU) (h k hU') r hx
  have h2 (k) := P.spinor_add_smul he hn k (continuous_spinorSMul (he := he) hu (h k hU) Complex.I)
    (continuous_spinorSMul (he := he) hu (h k hU') Complex.I) r hx
  simp only [← spinorSMul_smul, ← spinorSMul_add] at h2
  refine Complex.ext ?_ ?_
  · simp [spinors, Finset.mul_sum, ← Finset.sum_add_distrib, h1]
  · simp [spinors, Finset.mul_sum, ← Finset.sum_add_distrib, h2]

/-- The integrals against multiples. -/
theorem spinors_spinorSMul {U : Y → Fin P.card → ℍ[ℝ]} (hU : Continuous U) (w : ℂ)
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    P.spinors he u (fun y k => spinorSMul (direction he u y) w (U y k)) x =
      conj w * P.spinors he u U x := by
  have hn := fun y => direction_sq_add_sq_add_sq he u (hu.2 y)
  refine Complex.ext (P.sum_spinor_eq hu hU w hx) ?_
  have h := P.sum_spinor_eq (he := he) hu hU (w * Complex.I) hx
  simp only [← spinorSMul_spinorSMul (hn _)] at h
  refine h.trans ?_
  simp
  exact rfl

/-- **The integrals of the spinors are bounded** by the tests and the spinor. -/
theorem exists_norm_spinors_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : C(Y, Fin P.card → ℍ[ℝ]))
    {x : MonopoleFloer.Field Y}, IsSmoothField x →
      ‖P.spinors he u U x‖ ≤ C * (∫ y, ‖x.2 y‖ ∂frameVolume e) * ‖U‖ := by
  have hn := fun y => direction_sq_add_sq_add_sq he u (hu.2 y)
  have := isLocallyFiniteMeasure_frameVolume he
  choose C hC using fun k => isCompact_univ.exists_bound_of_continuousOn
    (P.contMDiff_weight k).continuous.continuousOn
  have h1 {w : ℂ} (hw : ‖w‖ = 1) (U : C(Y, Fin P.card → ℍ[ℝ])) {x : MonopoleFloer.Field Y}
      (hx : IsSmoothField x) :
      |∑ k, P.spinor he u k (fun y => spinorSMul (direction he u y) w (U y k)) x| ≤
        (∑ k, |C k|) * (∫ y, ‖x.2 y‖ ∂frameVolume e) * ‖U‖ := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [mul_right_comm, ← integral_const_mul]
    have h2 : Integrable (fun y => ‖x.2 y‖) (frameVolume e) :=
      hx.2.continuous.norm.integrable_of_hasCompactSupport (.of_compactSpace _)
    change ‖P.spinor he u k _ x‖ ≤ _
    refine norm_integral_le_of_norm_le (h2.const_mul _) (ae_of_all _ fun y => ?_)
    rw [norm_mul, mul_assoc]
    refine mul_le_mul ((hC k y trivial).trans (le_abs_self _)) ((norm_inner_le_norm _ _).trans ?_)
      (norm_nonneg _) (abs_nonneg _)
    have h3 : ‖P.factor k x.1 y‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [norm_spinorSMul (hn y) hw, norm_spinorSMul (hn y) h3]
    exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (U y) k).trans (U.norm_coe_le_norm y))
      (norm_nonneg _)
  refine ⟨2 * ∑ k, |C k|, by positivity, fun U x hx => ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h2 := h1 norm_one U hx
  have h3 (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) : spinorSMul n 1 ψ = ψ := by simp [spinorSMul]
  simp only [h3] at h2
  rw [two_mul, add_mul, add_mul]
  exact add_le_add h2 (h1 Complex.norm_I U hx)

/-- The integrals depend continuously on the function against which they are taken. -/
theorem exists_clm_spinors {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    ∃ L : C(Y, Fin P.card → ℍ[ℝ]) →L[ℝ] ℂ, ∀ U : C(Y, Fin P.card → ℍ[ℝ]),
      L U = P.spinors he u U x := by
  have h0 : P.spinors he u (fun _ => 0) x = 0 := by
    simp [spinors, spinor, spinorSMul, Complex.ext_iff]
  obtain ⟨C, -, hC⟩ := P.exists_norm_spinors_le (he := he) hu
  let L : C(Y, Fin P.card → ℍ[ℝ]) →ₗ[ℝ] ℂ :=
    { toFun U := P.spinors he u U x
      map_add' U U' := by
        have h3 := P.spinors_add_smul (he := he) hu U.continuous U'.continuous 1 hx
        simp only [one_smul, Complex.ofReal_one, one_mul] at h3
        exact h3
      map_smul' r U := by
        have h3 := P.spinors_add_smul (he := he) hu (continuous_const (y := 0)) U.continuous r hx
        simp only [zero_add, h0] at h3
        exact h3 }
  exact ⟨L.mkContinuous _ fun U => hC U hx, fun U => rfl⟩

/-- The integrals of a spinor that is not zero do not all vanish. -/
theorem exists_spinors_ne_zero (V : DenseCurve Y P.Test) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (h0 : x.2 ≠ 0) :
    ∃ n, P.spinors he u (fun y => (V.seq n y).2.1) x ≠ 0 := by
  by_contra! h
  have h1 := (P.exists_eq_gaugeField_of_seq he hu V hx hx (a := -1) (by simp) fun n => by
    rw [P.total_eq hu (V.contMDiff_seq n).continuous _ hx,
      P.total_eq hu (V.contMDiff_seq n).continuous 1 hx, h]
    simp).2 rfl h0
  norm_num [Complex.ext_iff] at h1

variable [T2Space Y]

/-- **The integrals of a spinor that is not zero take all values.** -/
theorem exists_spinors_eq {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (h0 : x.2 ≠ 0)
    (z : ℂ) : ∃ U : C(Y, Fin P.card → ℍ[ℝ]), P.spinors he u U x = z := by
  obtain ⟨V⟩ := nonempty_denseCurve Y P.Test
  obtain ⟨n, hn⟩ := P.exists_spinors_ne_zero hu V hx h0
  have hU : Continuous fun y => (V.seq n y).2.1 := by
    have := (V.contMDiff_seq n).continuous
    fun_prop
  refine ⟨⟨fun y k => spinorSMul (direction he u y)
    (conj (z / P.spinors he u (fun y => (V.seq n y).2.1) x)) ((V.seq n y).2.1 k),
    continuous_pi fun k => continuous_spinorSMul hu ((continuous_apply k).comp hU) _⟩, ?_⟩
  refine (P.spinors_spinorSMul hu hU _ hx).trans ?_
  rw [Complex.conj_conj, div_mul_cancel₀ _ hn]

end PhaseAtlas

end FurtherProofs.MonopoleKnot
