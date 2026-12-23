/-
Anti-self-dual connections of least energy on the product of a surface and a plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Solution
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Bianchi

/-!
# Anti-self-dual connections of least energy

On a closed four-manifold which is locally the product of a surface and a flat plane the energy of
an anti-self-dual connection is at least the square of the mean of its curvature on the surfaces.
In the case of equality the curvature is constant and the connection is reducible.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsSurfaceTimesPlane.deriv_add_lie_eq_zero`: a constant
  curvature is parallel.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSurfaceTimesPlane.exists_parallel`: the case of
  equality.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {κ f : ℝ} {F : QuaternionBundle T} {A : M → FormSpace}

namespace MetricFrame.IsSurfaceTimesPlane

variable (hT : T.IsSurfaceTimesPlane κ) {k : T.Index} {x : M} (hk : x ∈ T.source k)
include hT hk

omit [FiniteDimensional ℝ E] hk in
/-- The multiples of the form `e 0 ∧ e 1 - e 2 ∧ e 3` are the same in all gauges. -/
theorem sum_turn_planeForm {W : Type*} [AddCommGroup W] [Module ℝ W] (f : ℝ) (x : T.piece k)
    (i j : Fin 4) (v : W) : ∑ p, ∑ q, (T.turn k x i p * T.turn k x j q) •
      (f * (planeForm 0 1 p q - planeForm 2 3 p q)) • v =
        (f * (planeForm 0 1 i j - planeForm 2 3 i j)) • v := by
  obtain ⟨a, b, hab, h⟩ := hT.exists_turn_eq x.2
  simp only [smul_smul, ← Finset.sum_smul, h]
  congr 1
  fin_cases i <;> fin_cases j <;> simp [planeForm, Fin.sum_univ_four, Matrix.single_apply] <;>
    grind

omit hk in
/-- The curvature on the first plane in a gauge. -/
theorem turn_curvature [BoundarylessManifold I M] {x : T.piece k} (hA : F.forms.IsDiffAt A x) :
    F.turn k x (F.curvature A 0 1 x) =
      PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) 0 1 x := by
  obtain ⟨a, b, hab, h⟩ := hT.exists_turn_eq x.2
  have h0 (i : Fin 4) : F.curvature A i i x = 0 := by
    linear_combination (norm := module) (1 / 2 : ℝ) • F.curvature_swap A i i x
  rw [← QuaternionBundle.sum_turn_curvature hA, h]
  simp [Fin.sum_univ_four, h0, F.curvature_swap A 1 0]
  linear_combination (norm := module) -hab • F.turn k x (F.curvature A 0 1 x)

omit [FiniteDimensional ℝ E] in
/-- The last two fields of the frame of a gauge are parallel. -/
theorem leviCivita_eq_zero (i : Fin 4) {j m : Fin 4} (h : 2 ≤ j ∨ 2 ≤ m) :
    T.leviCivita k i j m x = 0 := by
  have h1 (m : Fin 4) {j : Fin 4} (hj : 2 ≤ j) : T.leviCivita k i j m x = 0 := by
    simp [← T.sum_turn_mul_connection, hT.connection hk _ m hj]
  exact h.elim (h1 m) fun hm => by rw [T.leviCivita_swap, h1 j hm, neg_zero]

omit hk in
/-- **Sections whose multiple is the curvature are parallel**, by the identity of Bianchi. -/
theorem deriv_add_lie_eq_zero [BoundarylessManifold I M] (hA : F.forms.IsSmooth A) (hf : f ≠ 0)
    {σ : M → ℍ[ℝ]} (hσ : F.IsSmooth σ) (h : ∀ i j x,
      F.curvature A i j x = (f * (planeForm 0 1 i j - planeForm 2 3 i j)) • σ x) (i : Fin 4)
    (x : M) : F.deriv i σ x + ⁅A x i, σ x⁆ = 0 := by
  set k := T.index x
  set he := T.isLocalFrameOn_gaugeFrame k
  let y : T.piece k := ⟨x, T.mem_source_index x⟩
  let s : T.piece k → ℍ[ℝ] := fun y => F.read k σ y
  have hB (i : Fin 4) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (F.localForm k A i) := fun y =>
    QuaternionBundle.isSmoothAt_forms_iff.1 (hA.isSmoothAt y) i
  have hs (y : T.piece k) : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) s y :=
    (((hσ k).contMDiffAt ((T.isOpen_source k).mem_nhds y.2)).mdifferentiableAt (by simp)).comp y
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  have h1 (i j : Fin 4) : PropertyP.curvature he (F.localForm k A) i j =
      fun y => (f * (planeForm 0 1 i j - planeForm 2 3 i j)) • s y := funext fun y => by
    rw [← QuaternionBundle.sum_turn_curvature (hA.isDiffAt y)]
    simp only [h, map_smul]
    exact hT.sum_turn_planeForm f y i j _
  have h2 (c : ℝ) (i : Fin 4) : frameDeriv (T.gaugeFrame k) i (fun y => c • s y) y =
      c • frameDeriv (T.gaugeFrame k) i s y :=
    frameDeriv_clm_apply _ i (c • ContinuousLinearMap.id ℝ ℍ[ℝ]) (hs y)
  have h3 (i j m : Fin 4) : structureFunction he i j m y =
      T.leviCivita k i j m x - T.leviCivita k j i m x :=
    (T.structureFunction_gaugeFrame k i j m y).trans (T.leviCivita_sub k i j m x).symm
  have h4 (i : Fin 4) : frameDeriv (T.gaugeFrame k) i s y + ⁅F.localForm k A i y, s y⁆ = 0 := by
    have h5 := PropertyP.bianchi he hB i (if i < 2 then 2 else 0) (if i < 2 then 3 else 1) y
    have h6 := hT.leviCivita_eq_zero (T.mem_source_index x)
    have h7 (i j : Fin 4) : T.leviCivita (T.index x) i j j x = 0 :=
      self_eq_neg.1 (T.leviCivita_swap _ i j j x)
    simp only [h1, h2, h3, Fin.sum_univ_four, Ring.lie_def] at h5 ⊢
    refine (smul_eq_zero.1 ?_).resolve_left hf
    fin_cases i <;> simp [planeForm, h6, h7, k] at h5 ⊢
    · linear_combination (norm := module) -h5
    · linear_combination (norm := module) -h5
    · linear_combination (norm := module) h5
    · linear_combination (norm := module) h5
  have h8 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (F.read k σ) x :=
    (MetricBundle.isDiffAt_iff y.2).1 (hσ.isDiffAt x)
  have h9 : F.forms.turn k x (F.covForm A σ x) = 0 := PiLp.ext fun i =>
    (QuaternionBundle.forms_read_covForm A y.2 (hσ.isDiffAt x) i).trans
      ((congrArg (· + _) (MetricFrame.frameDeriv_gaugeFrame_eq (x := y) h8 i).symm).trans (h4 i))
  exact congrArg (fun v : FormSpace => v i) ((map_eq_zero_iff _ (F.forms.turn k x).injective).1 h9)

end MetricFrame.IsSurfaceTimesPlane

variable [BoundarylessManifold I M] [CompactSpace M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M]

/-- **Anti-self-dual connections of least energy.**  If the mean of the curvature on the first plane
is as large as the charge allows, the curvature is constant and parallel. -/
theorem MetricFrame.IsSurfaceTimesPlane.exists_parallel (hT : T.IsSurfaceTimesPlane κ)
    (hA : F.IsSolution 0 A) (hf : 0 < f)
    (h1 : f * T.volume.real univ ≤ ∫ x, ‖F.curvature A 0 1 x‖ ∂T.volume)
    (h2 : ∫ x, F.chargeDensity A x ∂T.volume ≤ f ^ 2 * T.volume.real univ) :
    ∃ σ : M → ℍ[ℝ], F.IsSmooth σ ∧ (∀ x, ‖σ x‖ = 1 ∧ (σ x).re = 0) ∧
      (∀ i x, F.deriv i σ x + ⁅A x i, σ x⁆ = 0) ∧
      ∀ i j x, F.curvature A i j x = (f * (planeForm 0 1 i j - planeForm 2 3 i j)) • σ x := by
  have hd (x : M) := hA.isConnection.1.isDiffAt x
  have h3 : F.IsSmooth (F.curvature A 0 1) := fun k x hx =>
    (contMDiffAt_subtype_iff.1 ((PropertyP.contMDiff_curvature (T.isLocalFrameOn_gaugeFrame k)
      (fun i y => QuaternionBundle.isSmoothAt_forms_iff.1 (hA.isConnection.1.isSmoothAt y) i) 0 1
        ⟨x, hx⟩).congr_of_eventuallyEq
          (.of_forall fun y => hT.turn_curvature (hd y)))).contMDiffWithinAt
  have h4 (i : Fin 3) (x : M) : F.curvature A (i + 1).succ (i + 2).succ x =
      -F.curvature A 0 i.succ x := by
    have h := hA.selfDualCurvature_add i x
    exact eq_neg_of_add_eq_zero_right ((add_zero _).symm.trans h)
  have h5 (x : M) : F.chargeDensity A x =
      ‖F.curvature A 0 1 x‖ ^ 2 + ‖F.curvature A 0 2 x‖ ^ 2 + ‖F.curvature A 0 3 x‖ ^ 2 := by
    simp only [QuaternionBundle.chargeDensity, h4, inner_neg_right, real_inner_self_eq_norm_sq,
      Finset.sum_neg_distrib, neg_neg, Fin.sum_univ_three]
    rfl
  have hc : Continuous (F.chargeDensity A) :=
    QuaternionBundle.continuous_chargeDensity hA.isConnection
  have hn : Continuous fun x => ‖F.curvature A 0 1 x‖ :=
    continuous_iff_continuousAt.2 fun x => (h3.isSmoothAt x).continuousAt_norm
  have h6 (x : M) : F.chargeDensity A x - 2 * f * ‖F.curvature A 0 1 x‖ + f ^ 2 =
      (‖F.curvature A 0 1 x‖ - f) ^ 2 + ‖F.curvature A 0 2 x‖ ^ 2 + ‖F.curvature A 0 3 x‖ ^ 2 := by
    rw [h5]
    ring
  have h7 (x : M) : F.chargeDensity A x - 2 * f * ‖F.curvature A 0 1 x‖ + f ^ 2 = 0 := by
    by_contra h
    have h8 := ((hc.sub (hn.const_mul (2 * f))).add continuous_const
      ).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := T.volume)
      (HasCompactSupport.of_compactSpace _) (fun x => (h6 x).ge.trans' (by positivity)) h
    have hi {g : M → ℝ} (hg : Continuous g) : Integrable g T.volume :=
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add' ((hi hc).sub (hi (hn.const_mul _))) (hi continuous_const),
      integral_sub' (hi hc) (hi (hn.const_mul _)), integral_const_mul, integral_const,
      smul_eq_mul] at h8
    nlinarith
  have h8 (x : M) : ‖F.curvature A 0 1 x‖ = f ∧ F.curvature A 0 2 x = 0 ∧
      F.curvature A 0 3 x = 0 := by
    have h := (h6 x).symm.trans (h7 x)
    have ha := sq_nonneg (‖F.curvature A 0 1 x‖ - f)
    have hb := sq_nonneg ‖F.curvature A 0 2 x‖
    have hc := sq_nonneg ‖F.curvature A 0 3 x‖
    exact ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)),
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)),
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))⟩
  have h9 : F.IsSmooth fun x => f⁻¹ • F.curvature A 0 1 x := h3.smul contMDiff_const
  have h10 (i j : Fin 4) (x : M) : F.curvature A i j x =
      (f * (planeForm 0 1 i j - planeForm 2 3 i j)) • f⁻¹ • F.curvature A 0 1 x := by
    have ha (i : Fin 4) : F.curvature A i i x = 0 := by
      linear_combination (norm := module) (1 / 2 : ℝ) • F.curvature_swap A i i x
    obtain ⟨-, hb, hc⟩ := h8 x
    have h12 : F.curvature A 1 2 x = 0 := (h4 2 x).trans (neg_eq_zero.2 hc)
    have h31 : F.curvature A 3 1 x = 0 := (h4 1 x).trans (neg_eq_zero.2 hb)
    have h23 : F.curvature A 2 3 x = -F.curvature A 0 1 x := h4 0 x
    have h13 := F.curvature_swap A 1 3 x
    have h10 := F.curvature_swap A 1 0 x
    have h20 := F.curvature_swap A 2 0 x
    have h21 := F.curvature_swap A 2 1 x
    have h30 := F.curvature_swap A 3 0 x
    have h32 := F.curvature_swap A 3 2 x
    fin_cases i <;> fin_cases j <;> simp [planeForm, hf.ne', *]
  refine ⟨_, h9, fun x => ⟨?_, ?_⟩, hT.deriv_add_lie_eq_zero hA.isConnection.1 hf.ne' h9 h10, h10⟩
  · rw [norm_smul, (h8 x).1, norm_inv, Real.norm_of_nonneg hf.le, inv_mul_cancel₀ hf.ne']
  · rw [Quaternion.re_smul, QuaternionBundle.re_curvature hA.isConnection.2 (hd x), smul_zero]

end FurtherProofs.InstantonKnot
