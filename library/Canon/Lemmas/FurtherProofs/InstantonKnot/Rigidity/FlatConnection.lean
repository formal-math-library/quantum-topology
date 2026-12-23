/-
The connection which is flat near a circle of latitude on the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.CurvatureSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CirclePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Frozen
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.RotationAxis
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubePotential

/-!
# The connection which is flat near a circle of latitude

The standard connection on the projective plane is changed in a thin tube about a circle of latitude
so that near the circle it is constant in the coordinates.  Its self-dual curvature is the term of
the parallel circles in the tube, with the opposite sign: the holonomies around them are not near
one, and their axis is that of the curvature.

## Main results

* `FurtherProofs.InstantonKnot.isConnection_latitudeConnection`: the change is smooth.
* `FurtherProofs.InstantonKnot.IsFrozen.potential_add_latitudeConnection`: the connection near the
  circle.
* `FurtherProofs.InstantonKnot.IsFrozen.holonomy_eq`,
  `FurtherProofs.InstantonKnot.exists_le_norm_holonomy`: the holonomies around the circles.
* `FurtherProofs.InstantonKnot.exists_selfDualCurvature_add_eq_zero`: the self-dual curvature.
-/

open scoped Manifold ContDiff Quaternion Topology Laplacian
open Set Manifold Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- A section which is given in a gauge vanishes off the set. -/
theorem MetricBundle.ofGauge_of_notMem {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : MetricBundle T V) (k : T.Index) {C : Set M} (g : M → V) {x : M} (hx : x ∉ C) :
    F.ofGauge k C g x = 0 :=
  indicator_of_notMem hx _

/-- A one-form which has imaginary values in a gauge has imaginary values. -/
theorem QuaternionBundle.re_ofGauge [CompleteSpace E] (F : QuaternionBundle T) (k : T.Index)
    (C : Set M) {g : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hg : ∀ x i, (g x i).re = 0) (x : M)
    (i : Fin n) : (F.forms.ofGauge k C g x i).re = 0 := by
  by_cases hx : x ∈ C
  · have h1 : F.forms.ofGauge k C g x i = (F.turn k x).symm (∑ j, T.turn k x j i • g x j) := by
      rw [MetricBundle.ofGauge, indicator_of_mem hx]
      rfl
    rw [h1, ← F.re_turn k x, LinearIsometryEquiv.apply_symm_apply, ← PropertyP.realPart_apply,
      map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, PropertyP.realPart_apply, hg, smul_zero]
  · rw [F.forms.ofGauge_of_notMem k g hx]
    rfl

/-- The potential in a gauge, for another metric. -/
theorem QuaternionBundle.sum_turn_potential_stretch (F : QuaternionBundle T) (G : T.Stretch)
    (k : T.Index) (x : M) (i : Fin n) : ∑ j, T.turn k x i j • (F.stretch G).potential k j x =
      ∑ j, G.turned k x i j • ∑ m, T.turn k x j m • F.potential k m x := by
  simp only [F.potential_stretch G, ← sum_mul_smul, G.turned_mul_turn]

end General

/-- The first imaginary unit. -/
private def unitI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The components of the first imaginary unit. -/
private theorem unitI_spec : unitI.re = 0 ∧ unitI.imI = 1 ∧ unitI.imJ = 0 ∧ unitI.imK = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The transport of a constant multiple of an imaginary unit. -/
private theorem transport_smul (a s : ℝ) : PropertyP.transport (fun _ => a • unitI) s =
    Real.cos (a * s) • (1 : ℍ[ℝ]) - Real.sin (a * s) • unitI := by
  have h0 : unitI * unitI = -1 := by ext <;> simp [unitI_spec]
  have h1 : PropertyP.IsImaginaryPath fun _ => a • unitI :=
    ⟨continuous_const, fun _ => by simp [unitI_spec]⟩
  have h2 (s : ℝ) :
      HasDerivAt (fun s => Real.cos (a * s) • (1 : ℍ[ℝ]) - Real.sin (a * s) • unitI)
        (-(a • unitI * (Real.cos (a * s) • (1 : ℍ[ℝ]) - Real.sin (a * s) • unitI))) s := by
    have h3 : HasDerivAt (fun s => a * s) a s := by simpa using (hasDerivAt_id s).const_mul a
    refine ((h3.cos.smul_const (1 : ℍ[ℝ])).sub (h3.sin.smul_const unitI)).congr_deriv ?_
    rw [mul_sub, smul_mul_smul_comm, smul_mul_smul_comm, h0, mul_one]
    module
  simpa using (h1.eq_transport_mul h2 s).symm

/-- The axis of a rotation about the first imaginary unit. -/
private theorem norm_im_eq_and_rotationAxis_eq {r θ : ℝ} {h : ℍ[ℝ]}
    (hh : h = Real.cos θ • (1 : ℍ[ℝ]) - Real.sin θ • unitI) (hθ : 0 < Real.sin θ) :
    ‖h.im‖ = Real.sin θ ∧ (0 < r → r ≤ Real.sin θ → rotationAxis r h = -unitI) := by
  have h0 : h.im = -(Real.sin θ • unitI) := by
    rw [hh]
    ext <;> simp [unitI_spec]
  have h1 {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ‖a • (1 : ℍ[ℝ]) + b • unitI‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def']
    simpa [unitI_spec] using h
  have h2 : ‖unitI‖ = 1 := by simpa using h1 (a := 0) (b := 1) (by simp)
  have h3 : ‖h.im‖ = Real.sin θ := by
    rw [h0, norm_neg, norm_smul, h2, mul_one, Real.norm_of_nonneg hθ.le]
  have h4 : ‖h‖ = 1 := by
    rw [hh, sub_eq_add_neg, ← neg_smul]
    exact h1 (by rw [neg_sq, Real.cos_sq_add_sin_sq])
  refine ⟨h3, fun hr hr' => ?_⟩
  rw [rotationAxis_eq h4 hr (hr'.trans_eq h3.symm), h3, h0, smul_neg, inv_smul_smul₀ hθ.ne']

/-- The term of the parallel circles cancels the self-dual curvature if it does so in the gauge. -/
private theorem FlatTube.selfDualCurvature_add_circleTerm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}
    {ℓ c σ ρ R r : ℝ} (U : FlatTube T ℓ c σ ρ) {F : QuaternionBundle T}
    {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hA : F.forms.IsSmooth A) (hR : 0 < R)
    {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tubeDomain σ ρ) {e : ℍ[ℝ]}
    (h : ∀ m, PropertyP.selfDualCurvature (T.isLocalFrameOn_gaugeFrame U.gauge)
      (F.localForm U.gauge A) m ⟨U.map v, U.map_mem hv⟩ =
        (if m = 0 then -Δ (tubePotential R) v.2 else 0) • e)
    (h' : ‖v.2‖ ≤ R → rotationAxis r (U.holonomy F A (U.map v)) = -e) (i : Fin 3) :
    F.selfDualCurvature A i (U.map v) + U.circleTerm F R r A (U.map v) i.succ = 0 := by
  set x := U.map v with hx
  have h1 : (U.coord x).2 = v.2 := (U.coord_map hv).2.2.1
  have h2 : F.values.read U.gauge (PropertyP.selfDualForm (F.selfDualCurvature A)) x =
      WithLp.toLp 2 (Pi.single 1 (-Δ (tubePotential R) v.2 • e)) := by
    refine (F.values_read_selfDualCurvature ⟨x, U.map_mem hv⟩ (hA.isDiffAt x)).trans ?_
    ext a : 1
    refine Fin.cases ?_ (fun m => (h m).trans ?_) a
    · simp [PropertyP.selfDualForm]
    · fin_cases m <;> simp
  have h3 : F.values.read U.gauge (U.circleTerm F R r A) x =
      WithLp.toLp 2 (Pi.single 1 (Δ (tubePotential R) v.2 • e)) := by
    refine (MetricBundle.read_ofGauge _ fun hx' => ?_).trans ?_
    · rw [h1, laplacian_tubePotential hR fun h => hx' ⟨v, h, rfl⟩]
      simp
    · rw [h1]
      by_cases h4 : ‖v.2‖ ≤ R
      · rw [h' h4, neg_smul_neg]
      · rw [laplacian_tubePotential hR fun h => h4 h.2]
        simp
  have h4 : F.values.turn U.gauge x (PropertyP.selfDualForm (F.selfDualCurvature A) x +
      U.circleTerm F R r A x) = 0 := by
    refine (map_add (F.values.turn U.gauge x) _ _).trans ((congrArg₂ (· + ·) h2 h3).trans ?_)
    rw [← WithLp.toLp_add, ← Pi.single_add, neg_smul, neg_add_cancel]
    simp
  have h5 := (F.values.turn U.gauge x).map_eq_zero_iff.1 h4
  exact congrArg (fun a : PropertyP.FormSpace => a i.succ) h5

variable {t R r : ℝ} {y : EuclideanSpace ℝ (Fin 3)} {x : ProjectivePlane}

/-- The scale of the tube is positive. -/
private theorem latitudeScale_pos (ht : t ∈ Ioo 0 1) : 0 < latitudeScale t :=
  mul_pos (mul_pos four_pos ht.1) (sub_pos.2 ht.2)

/-- The first derivatives of the function are smooth. -/
private theorem contDiff_fderiv_tubePotential (R : ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ fun y => fderiv ℝ (tubePotential R) y (EuclideanSpace.single i 1) :=
  ((contDiff_tubePotential R).fderiv_right (by simp)).clm_apply contDiff_const

/-- The change of the connection is smooth. -/
theorem contDiff_tubeForm (t R : ℝ) : ContDiff ℝ ∞ (tubeForm t R) := by
  have h := contDiff_fderiv_tubePotential R
  refine contDiff_piLp' 2 fun i => ?_
  have h1 : ContDiff ℝ ∞ fun y => (![fderiv ℝ (tubePotential R) y (EuclideanSpace.single 0 1), 0,
      fderiv ℝ (tubePotential R) y (EuclideanSpace.single 2 1),
      -fderiv ℝ (tubePotential R) y (EuclideanSpace.single 1 1)] : Fin 4 → ℝ) i := by
    fin_cases i
    exacts [h 0, contDiff_const, h 2, (h 1).neg]
  exact (contDiff_const.mul h1).smul contDiff_const

/-- The change of the connection vanishes off the tube. -/
theorem tubeForm_eq_zero (t : ℝ) (hR : 0 < R) (hy : R < ‖y‖) : tubeForm t R y = 0 := by
  have h : tubePotential R =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      using tubePotential_eq_zero hR hz.le
  ext i : 1
  rw [tubeForm, h.fderiv_eq]
  fin_cases i <;> simp <;> rfl

/-- **The connection which is flat near a circle of latitude** is a smooth connection. -/
theorem isConnection_latitudeConnection {G : latitudeFrame.Stretch} (ht : t ∈ Ioo 0 1)
    (hR : R ∈ Ioo 0 (1 / 32)) :
    (latitudeBundle.stretch G).IsConnection (latitudeConnection G t R) := by
  refine ⟨MetricBundle.isSmooth_ofGauge _ (isClosed_latitudeTube ht (by linarith [hR.2]))
    inter_subset_left ((contDiff_tubeForm t R).contMDiff.comp_contMDiffOn
      (contMDiffOn_latitudeCoord t)) fun x hx hx' =>
        tubeForm_eq_zero t hR.1 (not_le.1 fun h => hx' ⟨hx, h⟩),
    QuaternionBundle.re_ofGauge _ _ _ fun x i => ?_⟩
  simp [tubeForm]

/-- The derivatives of the function near the axis. -/
theorem fderiv_tubePotential (hR : 0 < R) (hy : ‖y‖ ≤ R / 2) (i : Fin 3) :
    fderiv ℝ (tubePotential R) y (EuclideanSpace.single i 1) =
      (![y 0, -(y 1 / 2), -(y 2 / 2)] : Fin 3 → ℝ) i := by
  have hp (j : Fin 3) := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    (x := y)
  have h1 := (((hp 0).pow 2).mul_const (1 / 2)).sub
    ((((hp 1).pow 2).add ((hp 2).pow 2)).mul_const (1 / 4))
  have h2 := ((contDiff_tubePotential R).differentiable (by simp) y).hasFDerivAt
  have h3 : UniqueDiffWithinAt ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R / 2)) y :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ (by positivity)]
      exact Metric.nonempty_ball.2 (by positivity)) y (mem_closedBall_zero_iff.2 hy)
  have h4 := h3.eq h2.hasFDerivWithinAt (h1.hasFDerivWithinAt.congr (fun z hz => ?_) ?_)
  · rw [h4]
    fin_cases i <;> simp <;> ring
  · rw [tubePotential_eq hR (mem_closedBall_zero_iff.1 hz)]
    simp
    ring
  · rw [tubePotential_eq hR hy]
    simp
    ring

/-- The flattened connection in the coordinates, divided by the imaginary unit. -/
private def tubeRate (t R : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  let l := latitudeScale t
  let w (i : Fin 3) : ℝ := fderiv ℝ (tubePotential R) y (EuclideanSpace.single i 1)
  ![t - l * (y 0 - w 0), 0, l * (y 2 / 2 + w 2), -(l * (y 1 / 2 + w 1))]

/-- The second derivatives of the function. -/
private def tubeHess (R : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  fderiv ℝ (fderiv ℝ (tubePotential R)) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The second derivatives are symmetric. -/
private theorem tubeHess_swap (R : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    tubeHess R y i j = tubeHess R y j i :=
  (contDiff_tubePotential R).contDiffAt.isSymmSndFDerivAt (by simp [ENat.LEInfty.out]) _ _

/-- The Laplacian is the sum of the second derivatives. -/
private theorem laplacian_eq_sum_tubeHess (R : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    Δ (tubePotential R) y = ∑ i, tubeHess R y i i := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [iteratedFDeriv_two_apply, tubeHess]

/-- The derivative of a first derivative. -/
private theorem hasFDerivAt_fderiv_tubePotential (R : ℝ) (y : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    HasFDerivAt (fun z => fderiv ℝ (tubePotential R) z (EuclideanSpace.single i 1))
      ((fderiv ℝ (fderiv ℝ (tubePotential R)) y).flip (EuclideanSpace.single i 1)) y := by
  have h1 := (((contDiff_tubePotential R).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
    y).hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ)) y)
  simpa using h1

/-- The derivatives of the flattened connection. -/
private theorem exists_hasFDerivAt_tubeRate (t R : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (j : Fin 4) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, HasFDerivAt (fun z => tubeRate t R z j) L y ∧
      ∀ i, L (EuclideanSpace.single i 1) = latitudeScale t *
        ![tubeHess R y i 0 - (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0, 0,
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 / 2 + tubeHess R y i 2,
          -((1 : Matrix (Fin 3) (Fin 3) ℝ) i 1 / 2 + tubeHess R y i 1)] j := by
  have hp (j : Fin 3) := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    (x := y)
  have hw := hasFDerivAt_fderiv_tubePotential R y
  have h1 (i j : Fin 3) : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) j =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    simp [Matrix.one_apply, eq_comm]
  fin_cases j
  · refine ⟨_, (((hp 0).sub (hw 0)).const_mul (latitudeScale t)).const_sub t, fun i => ?_⟩
    simp [tubeHess, -PiLp.single_apply, h1]
    ring
  · exact ⟨0, hasFDerivAt_const _ _, fun i => by simp⟩
  · refine ⟨_, (((hp 2).mul_const 2⁻¹).add (hw 2)).const_mul (latitudeScale t), fun i => ?_⟩
    simp [tubeHess, -PiLp.single_apply, h1]
    ring
  · refine ⟨_, ((((hp 1).mul_const 2⁻¹).add (hw 1)).const_mul (latitudeScale t)).neg, fun i => ?_⟩
    simp [tubeHess, -PiLp.single_apply, h1]
    ring

/-- The self-dual curvature of the flattened connection in the coordinates. -/
private theorem selfDual_tubeRate (t R : ℝ) (v : ℝ × EuclideanSpace ℝ (Fin 3)) (e : ℍ[ℝ])
    {b : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]} (hb : ∀ i w, b i w = tubeRate t R w.2 i • e)
    (m : Fin 3) : PropertyP.selfDual (fun i j => fderiv ℝ (b j) v (tubeVec i) -
      fderiv ℝ (b i) v (tubeVec j) + ⁅b i v, b j v⁆) m =
        (if m = 0 then -(latitudeScale t * Δ (tubePotential R) v.2) else 0) • e := by
  choose L hL hL' using exists_hasFDerivAt_tubeRate t R v.2
  have h1 (i j : Fin 4) : fderiv ℝ (b j) v (tubeVec i) = L j (tubeVec i).2 • e := by
    have h : HasFDerivAt (fun w : ℝ × EuclideanSpace ℝ (Fin 3) => tubeRate t R w.2 j • e)
      (((L j).comp (.snd ℝ ℝ _)).smulRight e) v := ((hL j).comp v hasFDerivAt_snd).smul_const e
    rw [show b j = _ from funext (hb j), h.fderiv]
    rfl
  have h2 (i j : Fin 4) : ⁅b i v, b j v⁆ = 0 := by
    rw [hb, hb, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm, sub_self]
  have h3 (j : Fin 4) : fderiv ℝ (b j) v (tubeVec 0) = 0 := by
    rw [h1]
    simp [tubeVec]
  have h4 (i : Fin 3) (j : Fin 4) := (h1 i.succ j).trans (congrArg (· • e) (hL' j i))
  simp only [PropertyP.selfDual, h2, add_zero, h3, laplacian_eq_sum_tubeHess, Fin.sum_univ_three]
  fin_cases m
  · show 0 - fderiv ℝ (b 0) v (tubeVec (0 : Fin 3).succ) + (fderiv ℝ (b 3) v
      (tubeVec (1 : Fin 3).succ) - fderiv ℝ (b 2) v (tubeVec (2 : Fin 3).succ)) = _
    simp only [h4]
    simp
    module
  · show 0 - fderiv ℝ (b 0) v (tubeVec (1 : Fin 3).succ) + (fderiv ℝ (b 1) v
      (tubeVec (2 : Fin 3).succ) - fderiv ℝ (b 3) v (tubeVec (0 : Fin 3).succ)) = _
    simp only [h4, tubeHess_swap R v.2 1 0]
    simp
  · show 0 - fderiv ℝ (b 0) v (tubeVec (2 : Fin 3).succ) + (fderiv ℝ (b 2) v
      (tubeVec (0 : Fin 3).succ) - fderiv ℝ (b 1) v (tubeVec (1 : Fin 3).succ)) = _
    simp only [h4, tubeHess_swap R v.2 2 0]
    simp

variable {G : latitudeFrame.Stretch}

/-- The flattened connection in the coordinates. -/
private theorem IsFrozen.smul_localForm (hG : IsFrozen t R G) (ht : t ∈ Ioo 0 1)
    (hR : R ∈ Ioo 0 (1 / 32)) {s : ℝ} (hy : ‖y‖ < 2 * R)
    (hx : latitudeMap t (s, y) ∈ latitudeCover.source none) (i : Fin 4) :
    √(latitudeScale t) • (latitudeBundle.stretch G).localForm (none : latitudeCover.Index)
      (latitudeConnection G t R) i ⟨latitudeMap t (s, y), hx⟩ =
        tubeRate t R y i • unitI := by
  have hy' : ‖y‖ < 1 / 8 := by linarith [hR.2]
  have h1 := latitudeCoord_latitudeMap ht hy' s
  set x := latitudeMap t (s, y) with hxd
  have h2 : (latitudeBundle.stretch G).forms.read (none : latitudeCover.Index)
      (latitudeConnection G t R) x = tubeForm t R y := by
    refine (MetricBundle.read_ofGauge _ fun h => ?_).trans (by rw [h1])
    rw [h1]
    exact tubeForm_eq_zero t hR.1 (not_le.1 fun h' => h ⟨hx, (congrArg norm h1).trans_le h'⟩)
  have h3 : G.turned none x = latitudeMatrix t y := by
    rw [hG.turned_eq ⟨hx, (congrArg norm h1).trans_le (by linarith [norm_nonneg y])⟩, h1,
      frozenMatrix_eq_latitudeMatrix t hy.le]
  have h4 := potential_latitudeBundle ht hy' s i
  have h5 := latitudeBundle.sum_turn_potential_stretch G none x i
  rw [h3] at h5
  have h6 := (QuaternionBundle.localForm_eq (F := latitudeBundle.stretch G) (k := none)
    (A := latitudeConnection G t R) i ⟨x, hx⟩).trans (congrArg₂ (· + ·)
      (congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => a i) h2) h5)
  have h7 {a b c : ℝ} (h : √(latitudeScale t) * a + b = c) (p : ℍ[ℝ]) :
      √(latitudeScale t) • (a • p) + b • p = c • p := by rw [← h, add_smul, mul_smul]
  refine ((congrArg (√(latitudeScale t) • ·) h6).trans (smul_add _ _ _)).trans
    ((congrArg (_ + ·) h4).trans (h7 ?_ _))
  rw [← mul_assoc, Real.mul_self_sqrt (latitudeScale_pos ht).le]
  fin_cases i <;> simp [tubeRate] <;> ring

/-- **Near the circle the connection is constant** in the coordinates. -/
theorem IsFrozen.potential_add_latitudeConnection (hG : IsFrozen t R G) (ht : t ∈ Ioo 0 1)
    (hR : R ∈ Ioo 0 (1 / 32)) (hx : x ∈ latitudeTube t (R / 2)) (i : Fin 4) :
    ∑ j, latitudeFrame.turn none x i j • ((latitudeBundle.stretch G).potential none j x +
      (latitudeBundle.stretch G).turn none x (latitudeConnection G t R x j)) =
        ((√(latitudeScale t))⁻¹ * ![t, 0, 0, 0] i) • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) := by
  obtain ⟨s, hs⟩ := exists_latitudeMap_eq ht hx.1
  have h1 := hG.smul_localForm ht hR (y := latitudeCoord t x) (s := s)
    (hx.2.trans_lt (by linarith [hR.1])) (by rw [hs]; exact hx.1) i
  have h2 : tubeRate t R (latitudeCoord t x) i = ![t, 0, 0, 0] i := by
    have h := fderiv_tubePotential hR.1 hx.2
    fin_cases i <;> simp [tubeRate, h]
  rw [h2] at h1
  simp only [hs] at h1
  exact ((inv_smul_smul₀ (Real.sqrt_pos.2 (latitudeScale_pos ht)).ne' _).symm.trans
    (congrArg _ h1)).trans (mul_smul _ _ _).symm

/-- The sine of the share of the area on one side of a circle of latitude. -/
private theorem le_sin_pi_mul (ht : t ∈ Ioo 0 1) : 2 * (t * (1 - t)) ≤ Real.sin (Real.pi * t) := by
  have h {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 2) : 2 * (t * (1 - t)) ≤ Real.sin (Real.pi * t) := by
    have h2 := Real.mul_le_sin (x := Real.pi * t) (by positivity) (by nlinarith [Real.pi_pos])
    have h3 : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
    nlinarith
  rcases le_total t (1 / 2) with h1 | h1
  · exact h ht.1 h1
  · have h2 := h (t := 1 - t) (sub_pos.2 ht.2) (by linarith)
    have h3 : Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) := by
      rw [mul_one_sub, Real.sin_pi_sub]
    linarith

/-- The sine is positive. -/
private theorem sin_pi_mul_pos (ht : t ∈ Ioo 0 1) : 0 < Real.sin (Real.pi * t) :=
  (mul_pos two_pos (mul_pos ht.1 (sub_pos.2 ht.2))).trans_le (le_sin_pi_mul ht)

/-- The holonomies of the flattened connection are as far from one as those of the standard
connection, up to a factor. -/
private theorem exists_le_sin_tubeRate : ∃ R₀ ∈ Ioc 0 (1 / 32), ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo 0 1,
    ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ ≤ R →
      Real.sin (Real.pi * t) / 2 ≤ Real.sin (tubeRate t R y 0 * Real.pi) := by
  obtain ⟨C, hC⟩ := exists_tubePotential_le
  refine ⟨min (1 / 32) (4 * Real.pi * (1 + |C|))⁻¹, ⟨by positivity, min_le_left _ _⟩,
    fun R hR t ht y hy => ?_⟩
  set w := fderiv ℝ (tubePotential R) y (EuclideanSpace.single 0 1) with hw
  have h1 : |w| ≤ |C| * R := by
    have h := (fderiv ℝ (tubePotential R) y).le_opNorm (EuclideanSpace.single 0 1)
    simp only [PiLp.norm_single, norm_one, mul_one] at h
    exact h.trans ((hC R hR.1 y).1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hR.1.le))
  have h2 : |y 0| ≤ R := (PiLp.norm_apply_le y 0).trans hy
  have h3 : R * (4 * Real.pi * (1 + |C|)) ≤ 1 :=
    (le_inv_mul_iff₀' (by positivity)).1 (by simpa using hR.2.le.trans (min_le_right _ _))
  have h4 := Real.abs_sin_sub_sin_le (tubeRate t R y 0 * Real.pi) (Real.pi * t)
  have h5 : tubeRate t R y 0 * Real.pi - Real.pi * t =
      -(4 * Real.pi * (y 0 - w) * (t * (1 - t))) := by
    simp [tubeRate, latitudeScale, hw]
    ring
  have h6 : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.2 ht.2)
  have h7 : |4 * Real.pi * (y 0 - w)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith [abs_sub (y 0) w, Real.pi_pos]
  rw [h5, abs_neg, abs_mul, abs_of_pos h6] at h4
  linarith [le_sin_pi_mul ht, neg_abs_le (Real.sin (tubeRate t R y 0 * Real.pi) -
    Real.sin (Real.pi * t)), mul_le_mul_of_nonneg_right h7 h6.le]

section Tube

variable (U : FlatTube (latitudeFrame.stretch G) Real.pi √(latitudeScale t) (-1) (2 * R))
  (hU : U.gauge = (none : latitudeCover.Index)) (hU' : U.map = latitudeMap t)
  {v : ℝ × EuclideanSpace ℝ (Fin 3)}

include hU hU'

/-- The flattened connection in the coordinates of a flat tube. -/
private theorem IsFrozen.smul_localForm_map (hG : IsFrozen t R G) (ht : t ∈ Ioo 0 1)
    (hR : R ∈ Ioo 0 (1 / 32)) (hv : v ∈ tubeDomain (-1) (2 * R)) (i : Fin 4) :
    √(latitudeScale t) • (latitudeBundle.stretch G).localForm U.gauge (latitudeConnection G t R) i
      ⟨U.map v, U.map_mem hv⟩ = tubeRate t R v.2 i • unitI := by
  obtain ⟨k, m, h1, h2, h3, h4⟩ := U
  obtain rfl : k = (none : latitudeCover.Index) := hU
  obtain rfl : m = latitudeMap t := hU'
  exact hG.smul_localForm ht hR hv.2 _ i

/-- The holonomy of the flattened connection. -/
private theorem IsFrozen.holonomy_map (hG : IsFrozen t R G) (ht : t ∈ Ioo 0 1)
    (hR : R ∈ Ioo 0 (1 / 32)) (hv : v ∈ tubeDomain (-1) (2 * R)) :
    U.holonomy (latitudeBundle.stretch G) (latitudeConnection G t R) (U.map v) =
      Real.cos (tubeRate t R v.2 0 * Real.pi) • (1 : ℍ[ℝ]) -
        Real.sin (tubeRate t R v.2 0 * Real.pi) • unitI := by
  rw [U.holonomy_map hv]
  refine Eq.trans ?_ (transport_smul _ _)
  congr 1
  funext s
  have hv' : (v.1 + s, v.2) ∈ tubeDomain (-1) (2 * R) := hv
  exact ((U.alongCurve_eq hv s).trans (congrArg _ (QuaternionBundle.localForm_eq 0
    ⟨_, U.map_mem hv'⟩).symm)).trans (hG.smul_localForm_map U hU hU' ht hR hv' 0)

/-- **The holonomy near the circle** turns by the share of the area on one side. -/
theorem IsFrozen.holonomy_eq (hG : IsFrozen t R G) (ht : t ∈ Ioo 0 1) (hR : R ∈ Ioo 0 (1 / 32))
    (hv : ‖v.2‖ ≤ R / 2) :
    U.holonomy (latitudeBundle.stretch G) (latitudeConnection G t R) (U.map v) =
      ⟨Real.cos (Real.pi * t), -Real.sin (Real.pi * t), 0, 0⟩ := by
  have h1 : tubeRate t R v.2 0 = t := by simp [tubeRate, fderiv_tubePotential hR.1 hv]
  rw [hG.holonomy_map U hU hU' ht hR ⟨by linarith [norm_nonneg v.2], by linarith [hR.1]⟩, h1,
    mul_comm t]
  ext <;> simp [unitI_spec]

end Tube

/-- **The holonomies around the circle** are not near one. -/
theorem exists_le_norm_holonomy : ∃ R₀ > 0, ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo 0 1,
    ∀ G : latitudeFrame.Stretch, IsFrozen t R G →
    ∀ U : FlatTube (latitudeFrame.stretch G) Real.pi √(latitudeScale t) (-1) (2 * R),
      U.gauge = (none : latitudeCover.Index) → U.map = latitudeMap t → ∀ x ∈ U.shell R,
        Real.sin (Real.pi * t) / 2 ≤
          ‖(U.holonomy (latitudeBundle.stretch G) (latitudeConnection G t R) x).im‖ := by
  obtain ⟨R₀, hR₀, h⟩ := exists_le_sin_tubeRate
  refine ⟨R₀, hR₀.1, fun R hR t ht G hG U hU hU' x hx => ?_⟩
  obtain ⟨v, hv, rfl⟩ := hx
  have hv' : v ∈ tubeDomain (-1) (2 * R) :=
    ⟨by linarith [norm_nonneg v.2], hv.2.trans_lt (by linarith [hR.1])⟩
  have h1 := h R hR t ht v.2 hv.2
  have h2 := norm_im_eq_and_rotationAxis_eq (r := 1)
    (hG.holonomy_map U hU hU' ht ⟨hR.1, hR.2.trans_le hR₀.2⟩ hv')
    ((half_pos (sin_pi_mul_pos ht)).trans_le h1)
  exact h1.trans_eq h2.1.symm

/-- **The self-dual curvature** is cancelled by the term of the parallel circles. -/
theorem exists_selfDualCurvature_add_eq_zero : ∃ R₀ > 0, ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo 0 1,
    ∀ G : latitudeFrame.Stretch, IsFrozen t R G →
    ∀ U : FlatTube (latitudeFrame.stretch G) Real.pi √(latitudeScale t) (-1) (2 * R),
      U.gauge = (none : latitudeCover.Index) → U.map = latitudeMap t →
      ∀ r ∈ Ioc 0 (Real.sin (Real.pi * t) / 2), ∀ i x,
        (latitudeBundle.stretch G).selfDualCurvature (latitudeConnection G t R) i x +
          U.circleTerm (latitudeBundle.stretch G) R r (latitudeConnection G t R) x i.succ = 0 := by
  obtain ⟨R₀, hR₀, h⟩ := exists_le_sin_tubeRate
  refine ⟨R₀, hR₀.1, fun R hR t ht G hG U hU hU' r hr i x => ?_⟩
  have hR' : R ∈ Ioo 0 (1 / 32) := ⟨hR.1, hR.2.trans_le hR₀.2⟩
  have hA := isConnection_latitudeConnection (G := G) ht hR'
  by_cases hx : ∃ v ∈ tubeDomain (-1) (2 * R), U.map v = x
  · obtain ⟨v, hv, rfl⟩ := hx
    refine U.selfDualCurvature_add_circleTerm hA.1 hR.1 hv (e := unitI) (fun m => ?_)
      (fun h1 => ?_) i
    · have h1 (i j : Fin 4) := U.curvature_localForm hA.1 hv (fun i w hw =>
        (hG.smul_localForm_map U hU hU' ht hR' hw i).symm) i j
      have h2 := (smul_add _ _ _).trans ((congrArg₂ (· + ·) (h1 0 m.succ)
        (h1 (m + 1).succ (m + 2).succ)).trans (selfDual_tubeRate t R v unitI (fun _ _ => rfl) m))
      refine smul_right_injective ℍ[ℝ] (pow_pos (Real.sqrt_pos.2 (latitudeScale_pos ht)) 2).ne'
        (h2.trans ?_)
      beta_reduce
      rw [Real.sq_sqrt (latitudeScale_pos ht).le, smul_smul, mul_ite, mul_neg, mul_zero]
    · have h2 := h R hR t ht v.2 h1
      exact (norm_im_eq_and_rotationAxis_eq (hG.holonomy_map U hU hU' ht hR' hv)
        ((half_pos (sin_pi_mul_pos ht)).trans_le h2)).2 hr.1 (hr.2.trans h2)
  · have hx' : x ∉ latitudeTube t R := fun h1 => hx <| by
      obtain ⟨s, hs⟩ := exists_latitudeMap_eq ht h1.1
      exact ⟨_, ⟨by linarith [norm_nonneg (latitudeCoord t x)],
        h1.2.trans_lt (by linarith [hR.1])⟩, (congrFun hU' _).trans hs⟩
    have h1 : latitudeConnection G t R =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_latitudeTube ht (by linarith [hR'.2])).isOpen_compl.mem_nhds hx']
        with y hy
      exact MetricBundle.ofGauge_of_notMem _ _ _ hy
    have h2 : x ∉ U.shell R := fun ⟨v, hv, hv'⟩ => hx ⟨v, ⟨by linarith [norm_nonneg v.2],
      hv.2.trans_lt (by linarith [hR.1])⟩, hv'⟩
    have h3 : U.circleTerm (latitudeBundle.stretch G) R r (latitudeConnection G t R) x = 0 :=
      MetricBundle.ofGauge_of_notMem _ _ _ h2
    rw [h3, QuaternionBundle.selfDualCurvature]
    simp only [QuaternionBundle.curvature_congr h1]
    exact (add_zero _).trans (hG.selfDualCurvature_zero ht hR'.2 i x)

end FurtherProofs.InstantonKnot
