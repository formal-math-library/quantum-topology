/-
Connections which are cut off near an orbit of a framed four-manifold with symmetries.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.LocalGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChartPatch
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Filling

/-!
# Connections which are cut off near an orbit

A gauge of a connection which is defined off an orbit and a cut-off which vanishes near this orbit
give a new connection: the old one in this gauge, cut off.  Its curvature is that of the old one,
cut off, up to an error which lives near the orbit.

## Main definitions

* `FurtherProofs.PropertyP.IsHoleGauge I p ρ q X V`: the cut-off `X` and the gauge `V`.
* `FurtherProofs.PropertyP.cutTransform e X V A`: the new connection.
* `FurtherProofs.PropertyP.cutError he X V A`: the error of its curvature.

## Main results

* `FurtherProofs.PropertyP.IsFrameChart.exists_invariant_extension`: cut-offs from coordinates.
* `FurtherProofs.PropertyP.IsHoleGauge.isConnection`: the new connection is one.
* `FurtherProofs.PropertyP.IsHoleGauge.norm_curvature_cutTransform_le`: its curvature.
* `FurtherProofs.PropertyP.IsHoleGauge.eLpNorm_cutError_le`: the norms of the error.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Metric MeasureTheory Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

open Local

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

section Const

variable {χ : E₄ → ℝ} {v : E₄ → ℍ[ℝ]} {B : E₄ → E₄ →L[ℝ] ℍ[ℝ]} {y : E₄} {c : ℍ[ℝ]}

/-- A constant factor of the gauge conjugates the form which is cut off. -/
theorem filledForm_mul_const (h : χ y ≠ 0 → DifferentiableAt ℝ v y) :
    filledForm χ (fun x => v x * c) B y = gaugeForm (fun _ => c) (filledForm χ v B) y := by
  ext1 w
  by_cases h0 : χ y = 0
  · simp [filledForm, gaugeForm_apply, h0]
  · have h1 : fderiv ℝ (fun x => v x * c) y w = fderiv ℝ v y w * c := by
      rw [fderiv_mul_const' (h h0)]
      simp
    simp only [filledForm, gaugeForm_apply, smul_apply, h1, mul_inv_rev, fderiv_fun_const,
      Pi.zero_apply, zero_apply, mul_zero, add_zero]
    simp only [smul_add, mul_add, add_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]

/-- A constant factor of the gauge does not change the size of the error of the curvature. -/
theorem norm_fillingError_mul_const (hc : ‖c‖ = 1)
    (h : ∀ᶠ x in 𝓝 y, χ x ≠ 0 → DifferentiableAt ℝ v x)
    (hB : ContDiffAt ℝ ∞ (filledForm χ v B) y) (w w' : E₄) :
    ‖fillingError χ (fun x => v x * c) B w w' y‖ = ‖fillingError χ v B w w' y‖ := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by simp [hc])
  have h1 : filledForm χ (fun x => v x * c) B =ᶠ[𝓝 y] gaugeForm (fun _ => c) (filledForm χ v B) :=
    h.mono fun x hx => filledForm_mul_const hx
  have h2 : fillingError χ (fun x => v x * c) B w w' y = c⁻¹ * fillingError χ v B w w' y * c := by
    rw [fillingError, formCurvature, h1.fderiv_eq, h1.eq_of_nhds, ← formCurvature,
      formCurvature_gaugeForm contDiffAt_const hc0 (hB.of_le (by simp)), fillingError]
    simp only [mul_inv_rev, mul_sub, sub_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]
  rw [h2]
  simp [hc]

end Const

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {p : E₄ → M} {r : M → E₄} {R θ ρ : ℝ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Orbits are closed. -/
theorem IsTwist.isOpen_setOf_smul_ne [T1Space M] [Finite G] (ht : IsTwist e q) (z : M) :
    IsOpen {x | ∀ g : G, g • x ≠ z} :=
  isOpen_iff_mem_nhds.2 fun _ hx => eventually_all.2 fun g =>
    (ht.contMDiff_smul g).continuous.continuousAt.eventually_ne (hx g)

omit [FiniteDimensional ℝ E] in
/-- The translates of a closed ball in a chart are closed. -/
theorem IsFrameChart.eventually_smul_notMem [T2Space M] [Finite G] (h : IsFrameChart he p r R θ)
    (ht : IsTwist e q) (hρ : ρ < R) {x : M} (hx : ∀ g : G, g • x ∉ p '' closedBall 0 ρ) :
    ∀ᶠ z in 𝓝 x, ∀ g : G, g • z ∉ p '' closedBall 0 ρ :=
  eventually_all.2 fun g => (ht.contMDiff_smul g).continuous.continuousAt.eventually
    (((isCompact_closedBall _ _).image_of_continuousOn
      (h.contMDiffOn.continuousOn.mono (closedBall_subset_ball hρ))).isClosed.isOpen_compl.mem_nhds
        (hx g))

omit [FiniteDimensional ℝ E] in
/-- The translates of a ball about a point are neighbourhoods of its orbit. -/
theorem IsFrameChart.eventually_exists_eq_smul (h : IsFrameChart he p r R θ) (ht : IsTwist e q)
    (hρ : 0 < ρ) {x : M} {g : G} (hx : g • x = p 0) : ∀ᶠ z in 𝓝 x, ∃ y, ‖y‖ < ρ ∧ p y = g • z := by
  have hR : 0 < min R ρ := lt_min h.pos hρ
  have h1 : g • x ∈ p '' ball 0 (min R ρ) := hx ▸ mem_image_of_mem p (mem_ball_self hR)
  filter_upwards [(ht.contMDiff_smul g).continuous.continuousAt.eventually
    ((h.mono hR (min_le_left _ _)).isOpen_image.mem_nhds h1)] with z ⟨y, hy, hyz⟩
  exact ⟨y, (mem_ball_zero_iff.1 hy).trans_le (min_le_right _ _), hyz⟩

omit [FiniteDimensional ℝ E] in
/-- **Invariant functions from coordinates.**  A function on a small ball which is one near its
boundary extends to an invariant function which is one off the translates of the ball. -/
theorem IsFrameChart.exists_invariant_extension [T2Space M] [Finite G]
    (h : IsFrameChart he p r R θ) (ht : IsTwist e q)
    (hV : ∀ g : G, ∀ y ∈ p '' ball 0 R, g • y ∈ p '' ball 0 R → g = 1) (hρ : ρ < R) {χ : E₄ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (h1 : ∀ y, ρ ≤ ‖y‖ → χ y = 1) :
    ∃ X : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ X ∧ (∀ (g : G) x, X (g • x) = X x) ∧
      (∀ y ∈ ball 0 R, X (p y) = χ y) ∧ ∀ x, (∀ g : G, g • x ∉ p '' ball 0 ρ) → X x = 1 := by
  obtain ⟨F, hF, hF1, hFl⟩ := ht.exists_isTwisted_extension h.isOpen_image hV
    fun x => ((χ (r x) : ℝ) : ℍ[ℝ])
  have hre (g : G) (z : ℍ[ℝ]) : (q g * z * (q g)⁻¹).re = z.re := by
    rw [re_mul_comm, ← mul_assoc, inv_mul_cancel₀ (ht.ne_zero g), one_mul]
  set X : M → ℝ := fun x => (F x).re with hX
  have hloc (g : G) (x : M) (hx : g • x ∈ p '' ball 0 R) :
      X =ᶠ[𝓝 x] fun z => χ (r (g • z)) := by
    have h2 := hFl g⁻¹ _ hx
    rw [inv_smul_smul] at h2
    filter_upwards [h2] with z hz
    rw [hX]
    beta_reduce
    rw [hz, hre, Quaternion.re_coe, inv_inv]
  have hone (x : M) (hx : ∀ g : G, g • x ∉ p '' ball 0 ρ) : X x = 1 := by
    by_cases hxV : ∃ g : G, g • x ∈ p '' ball 0 R
    · obtain ⟨g, y, hy, hyx⟩ := hxV
      rw [(hloc g x (hyx ▸ mem_image_of_mem p hy)).eq_of_nhds, ← hyx, h.left_inv y hy]
      refine h1 y (not_lt.1 fun hlt => hx g (hyx ▸ mem_image_of_mem p ?_))
      rwa [mem_ball_zero_iff]
    · push Not at hxV
      rw [hX]
      beta_reduce
      rw [hF1 x hxV, Quaternion.re_one]
  refine ⟨X, fun x => ?_, fun g x => ?_, fun y hy => ?_, hone⟩
  · by_cases hxV : ∃ g : G, g • x ∈ p '' ball 0 R
    · obtain ⟨g, hg⟩ := hxV
      refine ContMDiffAt.congr_of_eventuallyEq ?_ (hloc g x hg)
      exact hχ.contMDiff.contMDiffAt.comp x (ContMDiffAt.comp x (h.contMDiffOn_inv.contMDiffAt
        (h.isOpen_image.mem_nhds hg)) (ht.contMDiff_smul g x))
    · push Not at hxV
      refine contMDiffAt_const (c := (1 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [h.eventually_smul_notMem ht hρ fun g hg =>
        hxV g (image_mono (closedBall_subset_ball hρ) hg)] with z hz
      exact hone z fun g hg => hz g (image_mono ball_subset_closedBall hg)
  · rw [hX]
    beta_reduce
    rw [hF, hre]
  · have h2 := (hloc 1 (p y) (by rw [one_smul]; exact mem_image_of_mem p hy)).eq_of_nhds
    rwa [one_smul, h.left_inv y hy] at h2

variable (I p ρ q) in
/-- The invariant function `X` vanishes near the orbit of `p 0` and is one off the translates of the
image of the ball of radius `ρ`, and `V` is a gauge off this orbit. -/
structure IsHoleGauge (X : M → ℝ) (V : M → ℍ[ℝ]) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ X
  smul (g : G) (x : M) : X (g • x) = X x
  mem_Icc (x : M) : X x ∈ Icc 0 1
  eq_zero (y : E₄) : ‖y‖ ≤ ρ / 2 → X (p y) = 0
  eq_one (x : M) : (∀ g : G, g • x ∉ p '' ball 0 ρ) → X x = 1
  isTwisted : IsTwisted q V
  contMDiffAt (x : M) : (∀ g : G, g • x ≠ p 0) → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ V x ∧ ‖V x‖ = 1

/-- The connection `A` in the gauge `V`, cut off by `X`. -/
def cutTransform (e : Fin 4 → (x : M) → TangentSpace I x) (X : M → ℝ) (V : M → ℍ[ℝ])
    (A : Fin 4 → M → ℍ[ℝ]) (i : Fin 4) (x : M) : ℍ[ℝ] :=
  X x • gaugeTransform e V A i x

/-- The difference between the curvature of `cutTransform e X V A` and the curvature of `A` in the
gauge `V`, cut off by `X`. -/
def cutError (he : IsLocalFrameOn I E ∞ e univ) (X : M → ℝ) (V : M → ℍ[ℝ])
    (A : Fin 4 → M → ℍ[ℝ]) (i j : Fin 4) (x : M) : ℍ[ℝ] :=
  curvature he (cutTransform e X V A) i j x - X x • ((V x)⁻¹ * curvature he A i j x * V x)

namespace IsHoleGauge

variable {X : M → ℝ} {V : M → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The gauge is smooth off the orbit. -/
theorem contMDiffOn (h : IsHoleGauge I p ρ q X V) :
    ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ V {x | ∀ g : G, g • x ≠ p 0} :=
  fun x hx => (h.contMDiffAt x hx).1.contMDiffWithinAt

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The norm of a vector in the gauge, cut off. -/
theorem norm_smul_conj (h : IsHoleGauge I p ρ q X V) (hρ : 0 < ρ) (z : ℍ[ℝ]) (x : M) :
    ‖X x • ((V x)⁻¹ * z * V x)‖ = X x * ‖z‖ := by
  by_cases hx : ∃ g : G, g • x = p 0
  · obtain ⟨g, hg⟩ := hx
    rw [← h.smul g x, hg, h.eq_zero 0 (by rw [norm_zero]; positivity), zero_smul, norm_zero,
      zero_mul]
  · push Not at hx
    rw [norm_smul, Real.norm_of_nonneg (h.mem_Icc x).1, norm_mul, norm_mul, norm_inv,
      (h.contMDiffAt x hx).2, inv_one, one_mul, mul_one]

omit [FiniteDimensional ℝ E] in
/-- **The curvature of the new connection** at every point. -/
theorem norm_curvature_cutTransform_le (h : IsHoleGauge I p ρ q X V) (hρ : 0 < ρ) (i j : Fin 4)
    (x : M) : ‖curvature he (cutTransform e X V A) i j x‖ ≤
      X x * ‖curvature he A i j x‖ + ‖cutError he X V A i j x‖ := by
  have h1 := norm_add_le (X x • ((V x)⁻¹ * curvature he A i j x * V x)) (cutError he X V A i j x)
  rwa [h.norm_smul_conj hρ, cutError, add_sub_cancel] at h1

omit [FiniteDimensional ℝ E] in
/-- The cut-off vanishes near the orbit. -/
theorem eventuallyEq_zero (h : IsHoleGauge I p ρ q X V) (ht : IsTwist e q)
    (hp : IsFrameChart he p r R θ) (hρ : 0 < ρ) {x : M} {g : G} (hx : g • x = p 0) :
    X =ᶠ[𝓝 x] fun _ => 0 :=
  (hp.eventually_exists_eq_smul ht (half_pos hρ) hx).mono fun z ⟨y, hy, hyz⟩ => by
    rw [← h.smul g z, ← hyz, h.eq_zero y hy.le]

/-- **The connection which is cut off** is a connection. -/
theorem isConnection [T2Space M] [SigmaCompactSpace M] [Finite G] (h : IsHoleGauge I p ρ q X V)
    (ht : IsTwist e q) (hp : IsFrameChart he p r R θ) (hρ : 0 < ρ) (hA : IsConnection I q A) :
    IsConnection I q (cutTransform e X V A) := by
  intro i
  have hO := ht.isOpen_setOf_smul_ne (p 0)
  have hX : tsupport X ⊆ {x | ∀ g : G, g • x ≠ p 0} := fun x hx g hg =>
    notMem_tsupport_iff_eventuallyEq.2 (h.eventuallyEq_zero ht hp hρ hg) hx
  refine ⟨contMDiff_smul_gaugeTransform he hO h.contMDiffOn (fun x hx => (h.contMDiffAt x hx).2)
    h.contMDiff hX (fun i => (hA i).1) i, fun x => ?_, fun g x => ?_⟩
  · by_cases hx : ∃ g : G, g • x = p 0
    · obtain ⟨g, hg⟩ := hx
      rw [cutTransform, (h.eventuallyEq_zero ht hp hρ hg).eq_of_nhds, zero_smul, Quaternion.re_zero]
    · push Not at hx
      rw [cutTransform, Quaternion.re_smul, re_gaugeTransform_of_contMDiffOn hO h.contMDiffOn
        (fun x hx => (h.contMDiffAt x hx).2) hx i ((hA i).2.1 x), smul_zero]
  · by_cases hx : ∃ g : G, g • x = p 0
    · obtain ⟨g', hg⟩ := hx
      rw [cutTransform, cutTransform, h.smul, (h.eventuallyEq_zero ht hp hρ hg).eq_of_nhds]
      simp
    · push Not at hx
      have h1 := ht.gaugeTransform_conj ((h.contMDiffAt x hx).1.mdifferentiableAt (by simp))
        (hA i).2.2 g
      have h2 : (fun y => q g * V (g⁻¹ • y) * (q g)⁻¹) = V := funext fun y => by
        rw [← h.isTwisted, smul_inv_smul]
      rw [h2] at h1
      rw [cutTransform, cutTransform, h.smul, h1, mul_smul_comm, smul_mul_assoc]

omit [FiniteDimensional ℝ E] in
/-- Off the translates of the ball the new connection is the old one in the gauge. -/
theorem eventuallyEq_one [T2Space M] [Finite G] (h : IsHoleGauge I p ρ q X V) (ht : IsTwist e q)
    (hp : IsFrameChart he p r R θ) (hρ : ρ < R) {x : M}
    (hx : ∀ g : G, g • x ∉ p '' closedBall 0 ρ) :
    X =ᶠ[𝓝 x] fun _ => 1 :=
  (hp.eventually_smul_notMem ht hρ hx).mono fun z hz => h.eq_one z fun g hg =>
    hz g (image_mono ball_subset_closedBall hg)

/-- The error of the curvature lives near the orbit. -/
theorem cutError_eq_zero [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Finite G]
    (h : IsHoleGauge I p ρ q X V) (ht : IsTwist e q) (hp : IsFrameChart he p r R θ) (hρ : 0 < ρ)
    (hρR : ρ < R) (hA : IsConnection I q A) {x : M} (hx : ∀ g : G, g • x ∉ p '' closedBall 0 ρ)
    (i j : Fin 4) : cutError he X V A i j x = 0 := by
  have h1 := h.eventuallyEq_one ht hp hρR hx
  have h2 (i : Fin 4) : cutTransform e X V A i =ᶠ[𝓝 x] gaugeTransform e V A i :=
    h1.mono fun y hy => by rw [cutTransform, hy, one_smul]
  rw [cutError, curvature_congr he h2, curvature_gaugeTransform_of_contMDiffOn he
    (ht.isOpen_setOf_smul_ne (p 0)) h.contMDiffOn (fun x hx => (h.contMDiffAt x hx).2)
      (fun g hg => hx g (hg ▸ mem_image_of_mem p (mem_closedBall_self hρ.le)))
        (fun i => (hA i).1), h1.eq_of_nhds, one_smul, sub_self]

/-- The error of the curvature is twisted. -/
theorem isTwisted_cutError [T2Space M] [SigmaCompactSpace M] [Finite G]
    (h : IsHoleGauge I p ρ q X V) (ht : IsTwist e q) (hp : IsFrameChart he p r R θ) (hρ : 0 < ρ)
    (hA : IsConnection I q A) (i j : Fin 4) : IsTwisted q (cutError he X V A i j) :=
  ((h.isConnection ht hp hρ hA).isTwisted_curvature ht i j).sub
    (((h.isTwisted.inv.mul ht.ne_zero (hA.isTwisted_curvature ht i j)).mul ht.ne_zero
      h.isTwisted).smul h.smul)

/-- The error of the curvature is continuous. -/
theorem continuous_cutError [T2Space M] [SigmaCompactSpace M] [Finite G]
    (h : IsHoleGauge I p ρ q X V) (ht : IsTwist e q) (hp : IsFrameChart he p r R θ) (hρ : 0 < ρ)
    (hA : IsConnection I q A) (i j : Fin 4) : Continuous (cutError he X V A i j) := by
  refine (contMDiff_curvature he (fun i => (h.isConnection ht hp hρ hA i).1) i j).continuous.sub ?_
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : ∃ g : G, g • x = p 0
  · obtain ⟨g, hg⟩ := hx
    refine continuousAt_const (y := (0 : ℍ[ℝ])) |>.congr_of_eventuallyEq ?_
    filter_upwards [h.eventuallyEq_zero ht hp hρ hg] with y hy
    rw [hy, zero_smul]
  · push Not at hx
    obtain ⟨h1, h2⟩ := h.contMDiffAt x hx
    exact h.contMDiff.continuous.continuousAt.smul (((h1.continuousAt.inv₀
      (norm_ne_zero_iff.1 (by simp [h2]))).mul
        (contMDiff_curvature he (fun i => (hA i).1) i j).continuous.continuousAt).mul
          h1.continuousAt)

/-- The new connection in coordinates. -/
theorem formPullback_cutTransform (h : IsHoleGauge I p ρ q X V) (hp : IsFrameChart he p r R θ)
    (hV : ∀ g : G, ∀ y ∈ p '' ball 0 R, g • y ∈ p '' ball 0 R → g = 1) (hρ : 0 < ρ) {y : E₄}
    (hy : y ∈ ball 0 R) : formPullback he p (cutTransform e X V A) y =
      filledForm (X ∘ p) (V ∘ p) (formPullback he p A) y := by
  have h1 : formPullback he p (cutTransform e X V A) y =
      X (p y) • formPullback he p (gaugeTransform e V A) y := by
    ext1 w
    simp only [formPullback_apply, cutTransform, smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [h1, filledForm, Function.comp_apply]
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [h.eq_zero 0 (by rw [norm_zero]; positivity), zero_smul, zero_smul]
  · have h2 (g : G) : g • p y ≠ p 0 := fun hg => by
      have h3 := hV g (p y) (mem_image_of_mem p hy)
        (hg ▸ mem_image_of_mem p (mem_ball_self hp.pos))
      rw [h3, one_smul] at hg
      exact hy0 (by rw [← hp.left_inv y hy, hg, hp.left_inv 0 (mem_ball_self hp.pos)])
    rw [formPullback_gaugeTransform ((hp.contMDiffOn.contMDiffAt
      (isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp))
        ((h.contMDiffAt _ h2).1.mdifferentiableAt (by simp))]

/-- The error of the curvature in coordinates. -/
theorem fillingError_eq_sum [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Finite G]
    (h : IsHoleGauge I p ρ q X V) (ht : IsTwist e q) (hp : IsFrameChart he p r R θ)
    (hV : ∀ g : G, ∀ y ∈ p '' ball 0 R, g • y ∈ p '' ball 0 R → g = 1) (hρ : 0 < ρ)
    (hA : IsConnection I q A) {y : E₄} (hy : y ∈ ball 0 R) (w w' : E₄) :
    fillingError (X ∘ p) (V ∘ p) (formPullback he p A) w w' y =
      ∑ i, ∑ j, (he.coeff i (p y) (mfderiv 𝓘(ℝ, E₄) I p y w) *
        he.coeff j (p y) (mfderiv 𝓘(ℝ, E₄) I p y w')) • cutError he X V A i j (p y) := by
  have h1 : filledForm (X ∘ p) (V ∘ p) (formPullback he p A) =ᶠ[𝓝 y]
      formPullback he p (cutTransform e X V A) := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact (h.formPullback_cutTransform hp hV hρ hz).symm
  rw [fillingError, formCurvature, h1.fderiv_eq, h1.eq_of_nhds, ← formCurvature,
    curvature_formPullback isOpen_ball hp.contMDiffOn
      (fun i => (h.isConnection ht hp hρ hA i).1) hy,
    curvature_formPullback isOpen_ball hp.contMDiffOn (fun i => (hA i).1) hy]
  simp only [cutError, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
    Finset.smul_sum, mul_smul_comm, smul_mul_assoc, Function.comp_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

end IsHoleGauge

theorem norm_components_le (w : E₄ →L[ℝ] ℍ[ℝ]) :
    ‖components w‖ ≤ ∑ i, ‖w (EuclideanSpace.single i 1)‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_components]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _

/-- A two-form in the frame is bounded by its components in coordinates. -/
theorem IsFrameChart.norm_le_sum (h : IsFrameChart he p r R θ) (hθ : θ ≤ 1 / 8) {y : E₄}
    (hy : y ∈ ball 0 R) (F : Fin 4 → Fin 4 → ℍ[ℝ]) (i j : Fin 4) : ‖F i j‖ ≤
      4 * ∑ k, ∑ l, ‖∑ i, ∑ j, (frameCoeff he p y i k * frameCoeff he p y j l) • F i j‖ := by
  have h1 (B : Fin 4 → ℍ[ℝ]) (i : Fin 4) :
      ‖B i‖ ≤ 2 * ∑ k, ‖∑ i, frameCoeff he p y i k • B i‖ := by
    refine (PiLp.norm_apply_le (toForm (fun i _ => B i) (p y)) i).trans
      ((h.norm_toForm_le hθ hy fun i _ => B i).trans ?_)
    exact mul_le_mul_of_nonneg_left (norm_components_le _) zero_le_two
  have h2 (k : Fin 4) : ‖∑ i, frameCoeff he p y i k • F i j‖ ≤
      2 * ∑ l, ‖∑ i, ∑ j, (frameCoeff he p y i k * frameCoeff he p y j l) • F i j‖ := by
    refine (h1 (fun j => ∑ i, frameCoeff he p y i k • F i j) j).trans_eq ?_
    simp only [Finset.smul_sum, smul_smul]
    congr 1
    exact Finset.sum_congr rfl fun l _ => congrArg _ (Finset.sum_comm.trans
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]))
  refine (h1 (fun i => F i j) i).trans ((mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ => h2 k) zero_le_two).trans_eq ?_)
  rw [← Finset.mul_sum]
  ring

section Volume

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Norms over the image of a set in an adapted chart. -/
theorem IsFrameChart.eLpNorm_image_le (h : IsFrameChart he p r R θ) {s : Set E₄}
    (hs : MeasurableSet s) (hsR : s ⊆ ball 0 R) {F : Type*} [NormedAddCommGroup F] {f : M → F}
    {k : ℝ≥0∞} (hk : 1 ≤ k) (hf : AEStronglyMeasurable f ((frameVolume e).restrict (p '' s))) :
    eLpNorm f k ((frameVolume e).restrict (p '' s)) ≤
      2 * eLpNorm (f ∘ p) k (volume.restrict s) := by
  obtain ⟨h1, h2⟩ := h.restrict_image_le hs hsR
  have hm : AEMeasurable p (volume.restrict s) :=
    (h.contMDiffOn.continuousOn.mono hsR).aemeasurable hs
  have h3 : AEStronglyMeasurable f ((volume.restrict s).map p) :=
    (hf.smul_measure 2).mono_measure h2
  have h4 : (2 : ℝ≥0∞) ^ (1 / k).toReal ≤ 2 := by
    have h5 : (1 / k).toReal ≤ 1 := by
      refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
      rw [ENNReal.ofReal_one, one_div]
      exact ENNReal.inv_le_one.2 hk
    refine (ENNReal.rpow_le_rpow_of_exponent_le one_le_two h5).trans_eq (ENNReal.rpow_one 2)
  refine (eLpNorm_mono_measure _ h1).trans ?_
  rw [← eLpNorm_map_measure h3 hm]
  refine (eLpNorm_smul_measure_le _ _ _ _).trans ?_
  rw [smul_eq_mul]
  gcongr

/-- **The error of the curvature** is bounded by its norm in coordinates. -/
theorem IsHoleGauge.eLpNorm_cutError_le [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    [Fintype G] {X : M → ℝ} {V : M → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]} (h : IsHoleGauge I p ρ q X V)
    (ht : IsTwist e q) (hp : IsFrameChart he p r R θ) (hρ : 0 < ρ) (hρR : ρ < R)
    (hA : IsConnection I q A) {f : Fin 4 → Fin 4 → E₄ → ℍ[ℝ]} {k δ : ℝ≥0∞} (hk : 1 ≤ k)
    (hk' : k ≠ ⊤) (hf : ∀ i j, AEStronglyMeasurable (f i j) (volume.restrict (ball 0 ρ)))
    (hle : ∀ i j, ∀ y ∈ ball 0 ρ, ‖cutError he X V A i j (p y)‖ ≤ 4 * ∑ a, ∑ b, ‖f a b y‖)
    (hδ : ∀ i j, eLpNorm (f i j) k (volume.restrict (ball 0 ρ)) ≤ δ) (i j : Fin 4) :
    eLpNorm (cutError he X V A i j) k (frameVolume e) ≤ Fintype.card G * (128 * δ) := by
  have hsub := closedBall_subset_ball (x := (0 : E₄)) hρR
  have hZ : IsCompact (p '' closedBall 0 ρ) := (isCompact_closedBall _ _).image_of_continuousOn
    (hp.contMDiffOn.continuousOn.mono hsub)
  have hsupp : Function.support (cutError he X V A i j) ⊆
      ⋃ g : G, (fun x => g • x) '' (p '' closedBall 0 ρ) := fun x hx => by
    by_contra h1
    refine hx (h.cutError_eq_zero ht hp hρ hρR hA (fun g hg => h1 ?_) i j)
    exact mem_iUnion.2 ⟨g⁻¹, _, hg, inv_smul_smul g x⟩
  have hae : (closedBall (0 : E₄) ρ : Set E₄) =ᵐ[volume] ball 0 ρ :=
    (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 ρ).le
        measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
  have h1 : eLpNorm (cutError he X V A i j ∘ p) k (volume.restrict (ball 0 ρ)) ≤ 64 * δ := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 4)
      (g := ∑ a : Fin 4 × Fin 4, fun y => ‖f a.1 a.2 y‖)
      (ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_) k).trans ?_
    · rw [Finset.sum_apply, Fintype.sum_prod_type, Real.norm_of_nonneg (by positivity)]
      exact hle i j y hy
    · rw [show (64 : ℝ≥0∞) = 4 * 16 by norm_num, mul_assoc, ENNReal.ofReal_ofNat]
      gcongr
      refine (eLpNorm_sum_le (fun a _ => (hf a.1 a.2).norm) hk).trans ?_
      simp only [eLpNorm_norm]
      refine (Finset.sum_le_sum fun a _ => hδ a.1 a.2).trans_eq ?_
      simp
  rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
  refine (ht.eLpNorm_iUnion_smul_le hZ.isClosed.measurableSet (fun g x _ => ?_) hk hk').trans ?_
  · rw [h.isTwisted_cutError ht hp hρ hA i j g x]
    simp [ht.norm_eq_one g]
  gcongr
  refine (hp.eLpNorm_image_le measurableSet_closedBall hsub hk
    (h.continuous_cutError ht hp hρ hA i j).aestronglyMeasurable).trans ?_
  rw [Measure.restrict_congr_set hae]
  refine (mul_le_mul_right h1 _).trans_eq ?_
  rw [← mul_assoc]
  norm_num

end Volume

end FurtherProofs.PropertyP
