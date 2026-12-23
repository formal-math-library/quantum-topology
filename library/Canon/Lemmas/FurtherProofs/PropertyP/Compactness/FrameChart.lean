/-
Charts of a framed manifold in which the frame is nearly the coordinate frame.
-/
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.Manifold.FrameVolumeImage
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.Lemmas.Manifold.FrameVolumeParametrisation
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback

/-!
# Charts adapted to a frame

Near each of its points a framed manifold has coordinates whose fields are nearly those of the
frame.  In them the components of a form, its norms and the volume are the flat ones up to factors
near one.

## Main definitions

* `FurtherProofs.PropertyP.IsFrameChart he p r R θ`: the parametrisation `p` of an open set by the
  ball of radius `R`, with inverse `r`.

## Main results

* `FurtherProofs.PropertyP.exists_isFrameChart`: such charts exist.
* `FurtherProofs.PropertyP.IsFrameChart.norm_formPullback_sub_le`,
  `FurtherProofs.PropertyP.IsFrameChart.norm_formCurvature_sub_le`: the components.
* `FurtherProofs.PropertyP.IsFrameChart.setLIntegral_image_le`: integrals.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Metric MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {e : Fin n → (x : M) → TangentSpace I x}

/-- The matrix of the differential of `p` against the coordinate fields and the frame. -/
def frameCoeff (he : IsLocalFrameOn I E ∞ e univ) (p : Space n → M) (y : Space n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    he.coeff i (p y) (mfderiv 𝓘(ℝ, Space n) I p y (EuclideanSpace.single j 1))

/-- The map `p` is a diffeomorphism from the ball of radius `R` to an open set, with inverse `r`,
which carries the coordinate fields to the frame up to the error `θ`. -/
structure IsFrameChart (he : IsLocalFrameOn I E ∞ e univ) (p : Space n → M) (r : M → Space n)
    (R θ : ℝ) : Prop where
  pos : 0 < R
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Space n) I ∞ p (ball 0 R)
  contMDiffOn_inv : ContMDiffOn I 𝓘(ℝ, Space n) ∞ r (p '' ball 0 R)
  isOpen_image : IsOpen (p '' ball 0 R)
  left_inv : ∀ y ∈ ball 0 R, r (p y) = y
  exists_subset_source : ∃ x, p '' ball 0 R ⊆ (chartAt H x).source
  abs_sub_le : ∀ y ∈ ball 0 R, ∀ i j,
    |frameCoeff he p y i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ θ
  abs_det_sub_le : ∀ y ∈ ball 0 R, |(frameCoeff he p y).det - 1| ≤ 1 / 2

omit [FiniteDimensional ℝ E] in
/-- The differential of a parametrisation, read in a chart. -/
theorem hasFDerivAt_extChartAt_of_mdifferentiableAt {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {g : P → M} {z : P} (hg : MDifferentiableAt 𝓘(ℝ, P) I g z) {c : M}
    (hz : g z ∈ (extChartAt I c).source) : HasFDerivAt (extChartAt I c ∘ g)
      ((tangentCoordChange I (g z) c (g z)).comp (mfderiv 𝓘(ℝ, P) I g z : P →L[ℝ] E)) z := by
  rw [extChartAt_source] at hz
  have h := hasMFDerivAt_extChartAt (I := I) hz
  rw [mfderiv_chartAt_eq_tangentCoordChange hz] at h
  exact (h.comp z hg.hasMFDerivAt).hasFDerivAt

/-- **Adapted charts exist.** -/
theorem exists_isFrameChart [BoundarylessManifold I M] (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M)
    {U : Set M} (hU : U ∈ 𝓝 x₀) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (p : Space n → M) (r : M → Space n) (R : ℝ),
      IsFrameChart he p r R θ ∧ p 0 = x₀ ∧ p '' ball 0 R ⊆ U := by
  set φ := extChartAt I x₀ with hφ
  let b : Module.Basis (Fin n) ℝ E := he.toBasisAt (mem_univ x₀)
  let L : Space n ≃L[ℝ] E := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.equiv b
    (Equiv.refl _)).toContinuousLinearEquiv
  have hL : ∀ i, L (EuclideanSpace.single i 1) = e i x₀ := fun i => by
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.equiv_apply i b (Equiv.refl _)
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h
    exact h.trans (he.toBasisAt_coe (mem_univ x₀) i)
  obtain ⟨U', hU'U, hU'o, hxU'⟩ := mem_nhds_iff.1 hU
  let p : Space n → M := fun y => φ.symm (φ x₀ + L y)
  let r : M → Space n := fun x => L.symm (φ x - φ x₀)
  let W : Set (Space n) := (fun y => φ x₀ + L y) ⁻¹' (φ.target ∩ φ.symm ⁻¹' U')
  have hshift : Continuous fun y => φ x₀ + L y := continuous_const.add L.continuous
  have hW : IsOpen W := ((continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
    (isOpen_extChartAt_target_of_boundaryless x₀) hU'o).preimage hshift
  have hp0 : p 0 = x₀ := by simp [p, hφ]
  have h0W : (0 : Space n) ∈ W := ⟨by simp [hφ], by simpa [hφ] using hxU'⟩
  have hpW : ContMDiffOn 𝓘(ℝ, Space n) I ∞ p W :=
    (contMDiffOn_extChartAt_symm x₀).comp (t := φ.target)
      (contDiff_const.add L.contDiff).contMDiff.contMDiffOn fun y hy => hy.1
  have hrp : ∀ y ∈ W, r (p y) = y := fun y hy => by
    simp only [r, p, φ.right_inv hy.1, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
  have hsrc : ∀ y ∈ W, p y ∈ φ.source := fun y hy => φ.map_target hy.1
  have hr : ContMDiffOn I 𝓘(ℝ, Space n) ∞ r φ.source := by
    rw [hφ, extChartAt_source]
    exact (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
      contMDiffOn_extChartAt
  -- the coefficients
  set a : Fin n → Fin n → Space n → ℝ := fun i j y => frameCoeff he p y i j with ha
  have hcont : ∀ i j, ContinuousAt (a i j) 0 := fun i j => by
    have h := (contDiffOn_formPullback (he := he) hW hpW
      (A := fun k _ => if k = i then (1 : ℍ[ℝ]) else 0) fun k => contMDiff_const).contDiffAt
        (hW.mem_nhds h0W)
    have h1 := (h.continuousAt.clm_apply (continuousAt_const (y := EuclideanSpace.single j 1)))
    have h2 : a i j = fun y => (formPullback he p (fun k _ => if k = i then (1 : ℍ[ℝ]) else 0) y
        (EuclideanSpace.single j 1)).re := funext fun y => by
      rw [formPullback_apply]
      simp [a, frameCoeff]
    rw [h2]
    exact Quaternion.continuous_re.continuousAt.comp h1
  have hval : ∀ i j, a i j 0 = (1 : Matrix (Fin n) (Fin n) ℝ) i j := fun i j => by
    rw [Matrix.one_apply]
    let D : Space n →L[ℝ] E :=
      (tangentCoordChange I (p 0) x₀ (p 0)).comp (mfderiv 𝓘(ℝ, Space n) I p 0)
    have h1 : HasFDerivAt (extChartAt I x₀ ∘ p) D 0 := hasFDerivAt_extChartAt_of_mdifferentiableAt
      ((hpW.contMDiffAt (hW.mem_nhds h0W)).mdifferentiableAt (by simp)) (hsrc 0 h0W)
    have h2 : HasFDerivAt (extChartAt I x₀ ∘ p) (L : Space n →L[ℝ] E) 0 := by
      refine (L.hasFDerivAt.const_add (φ x₀)).congr_of_eventuallyEq ?_
      filter_upwards [hW.mem_nhds h0W] with y hy
      exact φ.right_inv hy.1
    have h3 : D (EuclideanSpace.single j 1) = L (EuclideanSpace.single j 1) :=
      DFunLike.congr_fun (h1.unique h2) _
    have key : ∀ (x : M) (w : E), x = x₀ → tangentCoordChange I x x₀ x w = e j x₀ →
        he.coeff i x w = if i = j then 1 else 0 := by
      rintro x w rfl hw
      have h4 : w = e j x := (tangentCoordChange_self (mem_extChartAt_source x)).symm.trans hw
      subst h4
      have h5 := Manifold.ofFrame_apply_frame he (fun k _ => if k = i then (1 : ℝ) else 0) j x
      rw [Manifold.ofFrame_apply] at h5
      simpa [eq_comm] using h5
    exact key _ _ hp0 (h3.trans (hL j))
  have hdet : ContinuousAt (fun y => (frameCoeff he p y).det) 0 := by
    have h : ContinuousAt (frameCoeff he p) 0 := continuousAt_pi.2 fun i => continuousAt_pi.2
      fun j => hcont i j
    exact (continuous_id.matrix_det).continuousAt.comp h
  have hdet0 : (frameCoeff he p 0).det = 1 := by
    rw [show frameCoeff he p 0 = 1 from Matrix.ext hval, Matrix.det_one]
  have hev : ∀ᶠ y in 𝓝 (0 : Space n), y ∈ W ∧
      (∀ i j, |a i j y - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ θ) ∧
        |(frameCoeff he p y).det - 1| ≤ 1 / 2 := by
    refine (hW.eventually_mem h0W).and ((Filter.eventually_all.2 fun i => Filter.eventually_all.2
      fun j => ?_).and ?_)
    · have h := ((hcont i j).sub
        (continuousAt_const (y := (1 : Matrix (Fin n) (Fin n) ℝ) i j))).abs
      refine (h.eventually_lt_const (u := θ) ?_).mono fun y hy => hy.le
      simpa [hval] using hθ
    · have h := (hdet.sub (continuousAt_const (y := (1 : ℝ)))).abs
      refine (h.eventually_lt_const (u := 1 / 2) ?_).mono fun y hy => hy.le
      simp [hdet0]
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 hev
  have hsub : ball (0 : Space n) R ⊆ W := fun y hy => (hball hy).1
  have himage : p '' ball 0 R = φ.source ∩ r ⁻¹' ball 0 R := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hsrc y (hsub hy), by rwa [mem_preimage, hrp y (hsub hy)]⟩
    · rintro ⟨hx, hxr⟩
      refine ⟨r x, hxr, ?_⟩
      simp only [p, r, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel, φ.left_inv hx]
  refine ⟨p, r, R, ⟨hR, hpW.mono hsub, ?_, ?_, fun y hy => hrp y (hsub hy), ⟨x₀, ?_⟩,
    fun y hy => (hball hy).2.1, fun y hy => (hball hy).2.2⟩, hp0, ?_⟩
  · exact hr.mono (himage ▸ inter_subset_left)
  · rw [himage]
    exact hr.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_source x₀) isOpen_ball
  · rw [himage, hφ, extChartAt_source]
    exact inter_subset_left
  · rintro _ ⟨y, hy, rfl⟩
    exact hU'U (hsub hy).2

namespace IsFrameChart

variable {he : IsLocalFrameOn I E ∞ e univ} {p : Space n → M} {r : M → Space n} {R θ : ℝ}

omit [FiniteDimensional ℝ E] in
/-- A smaller ball. -/
theorem mono (h : IsFrameChart he p r R θ) {R' : ℝ} (hR' : 0 < R') (hR : R' ≤ R) :
    IsFrameChart he p r R' θ := by
  have hsub := ball_subset_ball (x := (0 : Space n)) hR
  have himage : p '' ball 0 R' = p '' ball 0 R ∩ r ⁻¹' ball 0 R' := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mem_image_of_mem p (hsub hy), by rwa [mem_preimage, h.left_inv y (hsub hy)]⟩
    · rintro ⟨⟨y, hy, rfl⟩, hyr⟩
      rw [mem_preimage, h.left_inv y hy] at hyr
      exact mem_image_of_mem p hyr
  obtain ⟨x, hx⟩ := h.exists_subset_source
  refine ⟨hR', h.contMDiffOn.mono hsub, h.contMDiffOn_inv.mono (image_mono hsub), ?_,
    fun y hy => h.left_inv y (hsub hy), ⟨x, (image_mono hsub).trans hx⟩,
    fun y hy => h.abs_sub_le y (hsub hy), fun y hy => h.abs_det_sub_le y (hsub hy)⟩
  rw [himage]
  exact h.contMDiffOn_inv.continuousOn.isOpen_inter_preimage h.isOpen_image isOpen_ball

omit [FiniteDimensional ℝ E] in
/-- A chart about another point. -/
theorem translate (h : IsFrameChart he p r R θ) {c : Space n} (hc : c ∈ ball 0 R) :
    IsFrameChart he (fun y => p (c + y)) (fun x => r x - c) (R - ‖c‖) θ := by
  have hmem : ∀ y ∈ ball (0 : Space n) (R - ‖c‖), c + y ∈ ball 0 R := fun y hy => by
    rw [mem_ball_zero_iff] at hy ⊢
    linarith [norm_add_le c y]
  have hsub : (fun y => p (c + y)) '' ball 0 (R - ‖c‖) ⊆ p '' ball 0 R := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_image_of_mem p (hmem y hy)
  have himage : (fun y => p (c + y)) '' ball 0 (R - ‖c‖) =
      p '' ball 0 R ∩ (fun x => r x - c) ⁻¹' ball 0 (R - ‖c‖) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mem_image_of_mem p (hmem y hy), by simpa [h.left_inv _ (hmem y hy)] using hy⟩
    · rintro ⟨⟨y, hy, rfl⟩, hyr⟩
      refine ⟨y - c, by simpa [h.left_inv y hy] using hyr, by simp⟩
  have hr : ContMDiffOn I 𝓘(ℝ, Space n) ∞ (fun x => r x - c) (p '' ball 0 R) :=
    (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn h.contMDiffOn_inv
  have hcoeff : ∀ y ∈ ball (0 : Space n) (R - ‖c‖),
      frameCoeff he (fun y => p (c + y)) y = frameCoeff he p (c + y) := fun y hy => by
    have h1 : HasMFDerivAt 𝓘(ℝ, Space n) 𝓘(ℝ, Space n) (fun y => c + y) y
        (ContinuousLinearMap.id ℝ (Space n)) := ((hasFDerivAt_id y).const_add c).hasMFDerivAt
    have h2 := ((h.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds
      (hmem y hy))).mdifferentiableAt (by simp)).hasMFDerivAt.comp y h1
    exact Matrix.ext fun i j => congrArg (he.coeff i (p (c + y)))
      (DFunLike.congr_fun h2.mfderiv (EuclideanSpace.single j 1))
  obtain ⟨x, hx⟩ := h.exists_subset_source
  refine ⟨by simpa using hc,
    h.contMDiffOn.comp (contDiff_const.add contDiff_id).contMDiff.contMDiffOn hmem, hr.mono hsub,
    ?_, fun y hy => by simp [h.left_inv _ (hmem y hy)], ⟨x, hsub.trans hx⟩,
    fun y hy => hcoeff y hy ▸ h.abs_sub_le _ (hmem y hy),
    fun y hy => hcoeff y hy ▸ h.abs_det_sub_le _ (hmem y hy)⟩
  rw [himage]
  exact hr.continuousOn.isOpen_inter_preimage h.isOpen_image isOpen_ball

/-- Sums with coefficients near those of a unit vector. -/
theorem norm_sum_smul_sub_le {κ V : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {c : κ → ℝ} {k : κ} {δ : ℝ} (hc : ∀ i, |c i - if i = k then 1 else 0| ≤ δ)
    (v : κ → V) : ‖∑ i, c i • v i - v k‖ ≤ δ * ∑ i, ‖v i‖ := by
  have h1 : ∑ i, c i • v i - v k = ∑ i, (c i - if i = k then 1 else 0) • v i := by
    simp [sub_smul]
  rw [h1, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)

/-- The components of a form in the coordinates and in the frame. -/
theorem norm_formPullback_sub_le (h : IsFrameChart he p r R θ) {y : Space n} (hy : y ∈ ball 0 R)
    (A : Fin n → M → ℍ[ℝ]) (j : Fin n) :
    ‖formPullback he p A y (EuclideanSpace.single j 1) - A j (p y)‖ ≤ θ * ∑ i, ‖A i (p y)‖ :=
  norm_sum_smul_sub_le (c := fun i => frameCoeff he p y i j)
    (fun i => by simpa only [Matrix.one_apply] using h.abs_sub_le y hy i j) fun i => A i (p y)

/-- The components of the curvature in the coordinates and in the frame. -/
theorem norm_formCurvature_sub_le [BoundarylessManifold I M] (h : IsFrameChart he p r R θ)
    (hθ : θ ≤ 1) {y : Space n} (hy : y ∈ ball 0 R) {A : Fin n → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (k l : Fin n) :
    ‖Local.formCurvature (formPullback he p A) y (EuclideanSpace.single k 1)
      (EuclideanSpace.single l 1) - curvature he A k l (p y)‖ ≤
        3 * θ * ∑ i, ∑ j, ‖curvature he A i j (p y)‖ := by
  rw [curvature_formPullback isOpen_ball h.contMDiffOn hA hy, ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  refine norm_sum_smul_sub_le (k := (k, l)) (c := fun q : Fin n × Fin n =>
    frameCoeff he p y q.1 k * frameCoeff he p y q.2 l) (fun q => ?_)
    fun q : Fin n × Fin n => curvature he A q.1 q.2 (p y)
  have h1 := h.abs_sub_le y hy q.1 k
  have h2 := h.abs_sub_le y hy q.2 l
  rw [Matrix.one_apply] at h1 h2
  set a := frameCoeff he p y q.1 k
  set b := frameCoeff he p y q.2 l
  have h3 : (if q = (k, l) then (1 : ℝ) else 0) =
      (if q.1 = k then 1 else 0) * if q.2 = l then 1 else 0 := by
    by_cases h6 : q.1 = k <;> by_cases h7 : q.2 = l <;> simp [Prod.ext_iff, h6, h7]
  rw [h3]
  have h0 : 0 ≤ θ := (abs_nonneg _).trans h1
  set a' : ℝ := if q.1 = k then 1 else 0 with ha'
  set b' : ℝ := if q.2 = l then 1 else 0 with hb'
  have h4 : |a'| ≤ 1 := by rw [ha']; split_ifs <;> simp
  have h5 : |b'| ≤ 1 := by rw [hb']; split_ifs <;> simp
  calc |a * b - a' * b'| = |(a - a') * (b - b') + (a - a') * b' + a' * (b - b')| := by
        congr 1
        ring
    _ ≤ |a - a'| * |b - b'| + |a - a'| * |b'| + |a'| * |b - b'| := by
        refine (abs_add_three _ _ _).trans (le_of_eq ?_)
        simp only [abs_mul]
    _ ≤ θ * θ + θ * 1 + 1 * θ := by gcongr
    _ ≤ 3 * θ := by nlinarith

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **The volume of the frame in an adapted chart.** -/
theorem frameVolume_image_le (h : IsFrameChart he p r R θ) {s : Set (Space n)}
    (hs : MeasurableSet s) (hsR : s ⊆ ball 0 R) :
    frameVolume e (p '' s) ≤ 2 * volume s ∧ volume s ≤ 2 * frameVolume e (p '' s) := by
  obtain ⟨x₀, hx₀⟩ := h.exists_subset_source
  have hinj : InjOn p s := fun y hy z hz hyz => by
    rw [← h.left_inv y (hsR hy), hyz, h.left_inv z (hsR hz)]
  have himage : p '' s = p '' ball 0 R ∩ r ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mem_image_of_mem p (hsR hy), by rwa [mem_preimage, h.left_inv y (hsR hy)]⟩
    · rintro ⟨⟨y, hy, rfl⟩, hyr⟩
      rw [mem_preimage, h.left_inv y hy] at hyr
      exact mem_image_of_mem p hyr
  have hms : MeasurableSet (p '' s) := by
    rw [himage, ← Subtype.image_preimage_coe]
    exact h.isOpen_image.measurableSet.subtype_image ((continuousOn_iff_continuous_domRestrict.1
      h.contMDiffOn_inv.continuousOn).measurable hs)
  have hsub : p '' s ⊆ (chartAt H x₀).source := (image_mono hsR).trans hx₀
  have hd : ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ, Space n) I p t := fun t ht =>
    (h.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (hsR ht))).mdifferentiableAt (by simp)
  -- the coordinate fields
  let e' : Fin n → (x : M) → TangentSpace I x := fun i x =>
    (show E from mfderiv 𝓘(ℝ, Space n) I p (r x) (EuclideanSpace.single i 1))
  have he' : ∀ t ∈ s, ∀ i, e' i (p t) = mfderiv 𝓘(ℝ, Space n) I p t (EuclideanSpace.single i 1) :=
    fun t ht i => congrArg (fun z => (show E from mfderiv 𝓘(ℝ, Space n) I p z
      (EuclideanSpace.single i 1))) (h.left_inv t (hsR ht))
  have hinv : ∀ t ∈ s, Function.Injective (mfderiv 𝓘(ℝ, Space n) I p t) := fun t ht => by
    have h1 : MDifferentiableAt I 𝓘(ℝ, Space n) r (p t) := (h.contMDiffOn_inv.contMDiffAt
      (h.isOpen_image.mem_nhds (mem_image_of_mem p (hsR ht)))).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp t h1 (hd t ht)
    have h3 : r ∘ p =ᶠ[𝓝 t] id := by
      filter_upwards [isOpen_ball.mem_nhds (hsR ht)] with y hy
      exact h.left_inv y hy
    rw [h3.mfderiv_eq, mfderiv_id] at h2
    exact Function.LeftInverse.injective (g := mfderiv I 𝓘(ℝ, Space n) r (p t)) fun v =>
      (DFunLike.congr_fun h2 v).symm
  -- the parametrisation by the model space
  let b : Module.Basis (Fin n) ℝ E := he.toBasisAt (mem_univ (p 0))
  let L : Space n ≃L[ℝ] E := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.equiv b
    (Equiv.refl _)).toContinuousLinearEquiv
  set f : E → M := p ∘ L.symm
  set S : Set E := L.symm ⁻¹' s
  have hfS : f '' S = p '' s := by rw [image_comp, image_preimage_eq _ L.symm.surjective]
  have hS : MeasurableSet S := hs.preimage L.symm.continuous.measurable
  have hfd : ∀ t ∈ S, HasMFDerivAt 𝓘(ℝ, E) I f t ((mfderiv 𝓘(ℝ, Space n) I p (L.symm t)).comp
      (L.symm : E →L[ℝ] Space n)) := fun t ht =>
    (hd _ ht).hasMFDerivAt.comp t L.symm.hasFDerivAt.hasMFDerivAt
  have hfi : InjOn f S := fun t ht u hu htu => L.symm.injective (hinj ht hu htu)
  have h1 : frameVolume e' (p '' s) = volume s := by
    have hμ := L.isAddHaarMeasure_map (volume : Measure (Space n))
    have hm (t : Set (Space n)) : volume.map L (L '' t) = volume t := by
      rw [← ContinuousLinearEquiv.coe_toHomeomorph, L.toHomeomorph.measurableEmbedding.map_apply,
        preimage_image_eq _ L.toHomeomorph.injective]
    have h2 : parallelepiped (fun i => L (EuclideanSpace.single i (1 : ℝ))) =
        L '' parallelepiped (EuclideanSpace.basisFun (Fin n) ℝ) := by
      have h := image_parallelepiped (L : Space n →ₗ[ℝ] E) (EuclideanSpace.basisFun (Fin n) ℝ)
      refine Eq.trans ?_ h.symm
      congr 1
      funext i
      simp
    rw [← hfS, frameVolume_image_of_mfderiv e' (fun i => L (EuclideanSpace.single i 1)) x₀ hS
      (hfS ▸ hms) hfi (hfS ▸ hsub) (fun t ht => (hfd t ht).mdifferentiableAt)
      (fun t ht => (hfd t ht).mfderiv ▸ (hinv _ ht).comp L.symm.injective)
      (fun t ht i => (he' _ ht i).trans ?_), frameVolume_vectorSpace_const (volume.map L), h2, hm,
      (EuclideanSpace.basisFun (Fin n) ℝ).volume_parallelepiped, inv_one, one_smul,
      ← hm s, L.image_eq_preimage_symm]
    rw [(hfd t ht).mfderiv]
    exact (congrArg (mfderiv 𝓘(ℝ, Space n) I p (L.symm t)) (L.symm_apply_apply _)).symm
  have h2 : ∀ t ∈ s, chartDensity e' x₀ (extChartAt I x₀ (p t)) =
      (ENNReal.ofReal |(frameCoeff he p t).det|)⁻¹ *
        chartDensity e x₀ (extChartAt I x₀ (p t)) := fun t ht => by
    have hpt : p t ∈ (extChartAt I x₀).source := by
      rw [extChartAt_source]
      exact hsub (mem_image_of_mem p ht)
    set A := (frameCoeff he p t).transpose with hA
    have hu : IsUnit A.det := by
      rw [hA, Matrix.det_transpose, isUnit_iff_ne_zero]
      intro h0
      have := h.abs_det_sub_le t (hsR ht)
      rw [h0] at this
      norm_num at this
    have h3 := chartDensity_matrix_smul he hu x₀ ((extChartAt I x₀).map_source hpt)
    rw [hA, Matrix.det_transpose, ← hA] at h3
    rw [← h3]
    have key : ∀ x, x = p t → ∀ i, e' i x = ∑ j, A i j • e j x := by
      rintro _ rfl i
      exact (he' t ht i).trans (eq_sum_coeff he _)
    simp only [chartDensity, key _ ((extChartAt I x₀).left_inv hpt)]
  have hdet : ∀ t ∈ s, ENNReal.ofReal |(frameCoeff he p t).det| ≤ 2 ∧
      (ENNReal.ofReal |(frameCoeff he p t).det|)⁻¹ ≤ 2 := fun t ht => by
    have h3 := abs_le.1 (h.abs_det_sub_le t (hsR ht))
    have h4 : 1 / 2 ≤ |(frameCoeff he p t).det| :=
      (by linarith [h3.1] : _ ≤ _).trans (le_abs_self _)
    have h5 : |(frameCoeff he p t).det| ≤ 2 := abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
    refine ⟨ENNReal.ofReal_le_of_le_toReal (by simpa using h5), ?_⟩
    rw [ENNReal.inv_le_iff_inv_le]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h4)
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]
    simp
  have hfd' : ∀ t ∈ S, MDifferentiableAt 𝓘(ℝ, E) I f t := fun t ht => (hfd t ht).mdifferentiableAt
  rw [← h1, ← hfS, frameVolume_image_eq_lintegral e x₀ hS (hfS ▸ hms) hfi (hfS ▸ hsub) hfd',
    frameVolume_image_eq_lintegral e' x₀ hS (hfS ▸ hms) hfi (hfS ▸ hsub) hfd',
    ← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp)]
  refine ⟨setLIntegral_mono' hS fun t ht => ?_, setLIntegral_mono' hS fun t ht => ?_⟩
  · have h3 : chartDensity e x₀ (extChartAt I x₀ (f t)) =
        ENNReal.ofReal |(frameCoeff he p (L.symm t)).det| *
          chartDensity e' x₀ (extChartAt I x₀ (f t)) := by
      refine Eq.trans ?_ (congrArg _ (h2 _ ht)).symm
      rw [ENNReal.mul_inv_cancel_left _ ENNReal.ofReal_ne_top]
      · rfl
      intro h0
      have := (hdet _ ht).2
      simp [h0] at this
    rw [h3, mul_left_comm]
    exact mul_le_mul' (hdet _ ht).1 le_rfl
  · rw [show chartDensity e' x₀ (extChartAt I x₀ (f t)) = _ from h2 _ ht, mul_left_comm]
    exact mul_le_mul' (hdet _ ht).2 le_rfl

/-- **The measures of the frame and of the coordinates.** -/
theorem restrict_image_le (h : IsFrameChart he p r R θ) {s : Set (Space n)} (hs : MeasurableSet s)
    (hsR : s ⊆ ball 0 R) :
    (frameVolume e).restrict (p '' s) ≤ (2 : ℝ≥0∞) • (volume.restrict s).map p ∧
      (volume.restrict s).map p ≤ (2 : ℝ≥0∞) • (frameVolume e).restrict (p '' s) := by
  have hc : ContinuousOn p s := h.contMDiffOn.continuousOn.mono hsR
  have hm : AEMeasurable p (volume.restrict s) := hc.aemeasurable hs
  have key : ∀ t, MeasurableSet t → MeasurableSet (s ∩ p ⁻¹' t) ∧
      (frameVolume e).restrict (p '' s) t = frameVolume e (p '' (s ∩ p ⁻¹' t)) ∧
        (volume.restrict s).map p t = volume (s ∩ p ⁻¹' t) := fun t ht => by
    refine ⟨?_, ?_, ?_⟩
    · rw [← Subtype.image_preimage_coe]
      exact hs.subtype_image ((continuousOn_iff_continuous_domRestrict.1 hc).measurable ht)
    · rw [Measure.restrict_apply ht, image_inter_preimage, inter_comm]
    · rw [Measure.map_apply_of_aemeasurable hm ht, Measure.restrict_apply' hs, inter_comm]
  refine ⟨Measure.le_iff.2 fun t ht => ?_, Measure.le_iff.2 fun t ht => ?_⟩ <;>
    obtain ⟨h1, h2, h3⟩ := key t ht <;>
    rw [Measure.smul_apply, smul_eq_mul, h2, h3]
  · exact (h.frameVolume_image_le h1 (inter_subset_left.trans hsR)).1
  · exact (h.frameVolume_image_le h1 (inter_subset_left.trans hsR)).2

/-- Lower integrals over the image of a set in the chart. -/
theorem setLIntegral_image_le (h : IsFrameChart he p r R θ) {s : Set (Space n)}
    (hs : MeasurableSet s) (hsR : s ⊆ ball 0 R) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in p '' s, f x ∂frameVolume e ≤ 2 * ∫⁻ y in s, f (p y) ∧
      ∫⁻ y in s, f (p y) ≤ 2 * ∫⁻ x in p '' s, f x ∂frameVolume e := by
  have hm : AEMeasurable p (volume.restrict s) :=
    (h.contMDiffOn.continuousOn.mono hsR).aemeasurable hs
  obtain ⟨h1, h2⟩ := h.restrict_image_le hs hsR
  rw [← lintegral_map' hf.aemeasurable hm, ← smul_eq_mul, ← smul_eq_mul,
    ← lintegral_smul_measure, ← lintegral_smul_measure]
  exact ⟨lintegral_mono' h1 le_rfl, lintegral_mono' h2 le_rfl⟩

end IsFrameChart

end FurtherProofs.PropertyP
