/-
Flat tubes which are turned by an isometry.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CircleTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Conjugation

/-!
# Tubes which are turned

An isometry turns a flat tube about a circle: it reverses the parallel circles and reflects the
slices.  In the gauge of the tube it is covered by a half turn.  The holonomies of a connection go
to the inverse ones of the carried connection, so the term of the parallel circles is carried as
well.

## Main result

* `FurtherProofs.InstantonKnot.FlatTube.circleTerm_turned`
-/

open scoped Manifold ContDiff Quaternion Laplacian Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP (IsImaginaryPath transport valueTurn)

/-- The transport around a circle in the other direction. -/
private theorem transport_reverse {b : ℝ → ℍ[ℝ]} (hb : IsImaginaryPath b) {ℓ : ℝ}
    (hℓ : ∀ s, b (s + ℓ) = b s) :
    transport (fun s => -jTurn (b (-s))) ℓ = jTurn (star (transport b ℓ)) := by
  have h1 : IsImaginaryPath fun s => -jTurn (b (-s)) :=
    ⟨(jTurn.continuous.comp (hb.continuous.comp continuous_neg)).neg, fun s => by
      rw [Quaternion.re_neg, neg_eq_zero]
      exact hb.re (-s)⟩
  have h2 : jTurn (transport b (-ℓ)) = transport (fun s => -jTurn (b (-s))) ℓ *
      jTurn (transport b (-0)) :=
    h1.eq_transport_mul (u := fun s => jTurn (transport b (-s))) (fun s => by
      have h3 := (PropertyP.hasDerivAt_transport hb.continuous (-s)).scomp s (hasDerivAt_neg s)
      have h4 := jTurn.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt s h3
      refine h4.congr_deriv ?_
      show jTurn (-1 • -(b (-s) * transport b (-s))) = _
      rw [neg_smul, one_smul, neg_neg, jTurn_mul, neg_mul, neg_neg]) ℓ
  have h3 : transport b (ℓ - ℓ) = transport b ℓ * transport b (0 - ℓ) :=
    hb.eq_transport_mul (u := fun s => transport b (s - ℓ)) (fun s => by
      have h4 := (PropertyP.hasDerivAt_transport hb.continuous (s - ℓ)).comp_sub_const s ℓ
      rwa [← hℓ (s - ℓ), sub_add_cancel] at h4) ℓ
  have h4 := PropertyP.transport_zero hb.continuous
  have h5 : transport b (-ℓ) = star (transport b ℓ) := by
    rw [sub_self, h4, zero_sub] at h3
    rw [← one_mul (transport b (-ℓ)), ← hb.star_mul_transport ℓ, mul_assoc, ← h3, mul_one]
  have h6 : jTurn 1 = 1 := by
    rw [jTurn_apply]
    ext <;> simp
  rwa [neg_zero, h4, h6, mul_one, h5, eq_comm] at h2

private theorem laplacian_reflectSlice (R : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    (Δ (tubePotential R)) (reflectSlice y) = (Δ (tubePotential R)) y := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have h2 : (Δ (tubePotential R)) y = (Δ (tubePotential R ∘ reflectSlice)) y := by
    rw [tubePotential_comp_reflectSlice]
  rw [h2, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (b.map reflectSlice),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 := ContinuousLinearMap.iteratedFDeriv_comp_right
    (reflectSlice : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (contDiff_tubePotential R) y (i := 2) (WithTop.coe_le_coe.2 le_top)
  refine Eq.trans ?_ (congrArg (fun L => L ![b i, b i]) h3).symm
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine congrArg (iteratedFDeriv ℝ 2 (tubePotential R) (reflectSlice y)) (funext fun j => ?_)
  fin_cases j <;> exact b.map_apply reflectSlice i

/-- The reversed circles and the reflected slices. -/
private def turned : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  (-ContinuousLinearMap.id ℝ ℝ).prodMap (reflectSlice : _ →L[ℝ] EuclideanSpace ℝ (Fin 3))

private theorem turned_apply (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    turned v = (-v.1, !₂[v.2 0, -v.2 1, v.2 2]) :=
  Prod.ext rfl (reflectSlice_apply v.2)

private theorem turned_mem {v : ℝ × EuclideanSpace ℝ (Fin 3)} {σ ρ : ℝ} (hv : v ∈ tubeDomain σ ρ) :
    turned v ∈ tubeDomain σ ρ := by
  have h : ‖(turned v).2‖ = ‖v.2‖ := reflectSlice.norm_map v.2
  exact ⟨h ▸ hv.1, h ▸ hv.2⟩

private theorem turned_tubeVec (i : Fin 4) : turned (tubeVec i) = turnedSign i • tubeVec i := by
  rw [turned_apply]
  refine Fin.cases ?_ (fun m => ?_) i
  · refine Prod.ext ?_ (PiLp.ext fun j => ?_)
    · simp [tubeVec, turnedSign]
    · fin_cases j <;> simp [tubeVec]
  · rw [show tubeVec m.succ = (0, EuclideanSpace.single m 1) from rfl]
    refine Prod.ext (by simp) (PiLp.ext fun j => ?_)
    fin_cases m <;> fin_cases j <;> simp [turnedSign]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {ℓ c σ ρ R r s : ℝ} {U : FlatTube T ℓ c σ ρ} {e : OpenPartialHomeomorph M M}
  {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {v : ℝ × EuclideanSpace ℝ (Fin 3)}

section

variable (hσ : σ ≤ s) (hU : ∀ v ∈ tubeDomain s ρ, U.map v ∈ e.source →
  e (U.map v) = U.map (-v.1, reflectSlice v.2))
include hσ hU

omit [CompleteSpace E] in
/-- The frame of the tube is turned. -/
private theorem turn_turned (h : T.IsIdentification T e) (hc : c ≠ 0) (hv : v ∈ tubeDomain s ρ)
    (hve : U.map v ∈ e.source) :
    T.turn U.gauge (U.map v) = Matrix.diagonal turnedSign * T.turn U.gauge (e (U.map v)) := by
  have hd {w : ℝ × EuclideanSpace ℝ (Fin 3)} (hw : w ∈ tubeDomain s ρ) :
      ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I ∞ U.map w :=
    U.contMDiffOn_map.contMDiffAt ((isOpen_tubeDomain σ ρ).mem_nhds ⟨hσ.trans_lt hw.1, hw.2⟩)
  have hd' {w : ℝ × EuclideanSpace ℝ (Fin 3)} (hw : w ∈ tubeDomain s ρ) :=
    (hd hw).mdifferentiableAt (by simp)
  have h1 (i : Fin 4) : mfderiv I I e (U.map v) (c • T.gauge U.gauge i (U.map v)) =
      turnedSign i • c • T.gauge U.gauge i (e (U.map v)) := by
    rw [← U.mfderiv_map i ⟨hσ.trans_lt hv.1, hv.2⟩]
    have h2 := mfderiv_comp v ((h.contMDiffAt hve).mdifferentiableAt (by simp)) (hd' hv)
    have h3 : e ∘ U.map =ᶠ[𝓝 v] U.map ∘ turned := by
      filter_upwards [(isOpen_tubeDomain s ρ).mem_nhds hv,
        (hd hv).continuousAt.eventually (e.open_source.mem_nhds hve)] with w hw hwe
        using hU w hw hwe
    have h4 := mfderiv_comp v (hd' (turned_mem hv)) turned.mdifferentiableAt
    have h5 : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I U.map (turned v) (turned (tubeVec i)) =
        turnedSign i • c • T.gauge U.gauge i (U.map (turned v)) :=
      ((congrArg _ (turned_tubeVec i)).trans (map_smul (mfderiv
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I U.map (turned v)) (turnedSign i) (tubeVec i))).trans
          (congrArg _ (U.mfderiv_map i ⟨hσ.trans_lt (turned_mem hv).1, (turned_mem hv).2⟩))
    rw [turned.mfderiv_eq] at h4
    have h6 : e (U.map v) = U.map (turned v) := hU v hv hve
    rw [h6, ← h5]
    exact (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] E => L (tubeVec i))
      (h2.symm.trans (h3.mfderiv_eq.trans h4)) :)
  refine T.eq_of_sum_smul_frame_eq (x := e (U.map v)) fun i => ?_
  have h2 : mfderiv I I e (U.map v) (T.gauge U.gauge i (U.map v)) =
      ∑ l, T.turn U.gauge (U.map v) i l • T.frame l (e (U.map v)) :=
    (map_sum (mfderiv I I e (U.map v)) _ _).trans (Finset.sum_congr rfl fun l _ =>
      (map_smul (mfderiv I I e (U.map v)) _ _).trans (congrArg _ (h.mfderiv_frame l _ hve)))
  rw [← h2]
  refine (smul_right_injective E hc) (Eq.trans ?_ ((h1 i).trans ?_))
  · exact (map_smul (mfderiv I I e (U.map v)) _ _).symm
  · rw [smul_comm]
    refine congrArg (c • ·) (Finset.smul_sum.trans (Finset.sum_congr rfl fun l _ => ?_))
    rw [Matrix.diagonal_mul, mul_smul]

variable (hF : F.IsIdentification F.toMetricBundle e) (hc : c ≠ 0)
  (hk : ∀ v ∈ tubeDomain s ρ, U.map v ∈ e.source → ∀ p,
    F.turn U.gauge (e (U.map v)) p = jTurn (F.turn U.gauge (U.map v) p))
include hF hc hk

/-- The potential in the gauge of the tube is turned. -/
private theorem potential_turned (hv : v ∈ tubeDomain s ρ) (hve : U.map v ∈ e.source) (i : Fin 4) :
    F.potential U.gauge i (e (U.map v)) = jTurn (F.potential U.gauge i (U.map v)) := by
  have hv' : v ∈ tubeDomain σ ρ := ⟨hσ.trans_lt hv.1, hv.2⟩
  have hx := U.map_mem hv'
  have hx' : e (U.map v) ∈ T.source U.gauge := by
    rw [hU v hv hve]
    exact U.map_mem ⟨hσ.trans_lt (turned_mem hv).1, (turned_mem hv).2⟩
  have h1 : F.transition F.toMetricBundle e U.gauge U.gauge =ᶠ[𝓝 (U.map v)]
      fun _ => jTurn.toContinuousLinearEquiv := by
    rw [Filter.EventuallyEq, ← U.map_nhds hc hv', eventually_map]
    filter_upwards [(isOpen_tubeDomain s ρ).mem_nhds hv, (U.contMDiffOn_map.contMDiffAt
      ((isOpen_tubeDomain σ ρ).mem_nhds hv')).continuousAt.eventually (e.open_source.mem_nhds hve)]
      with w hw hwe
    refine ContinuousLinearMap.ext fun p => ?_
    rw [MetricBundle.transition_apply, hk w hw hwe, LinearIsometryEquiv.apply_symm_apply]
    rfl
  refine sub_eq_zero.1 (QuaternionBundle.eq_zero_of_forall_lie ?_ fun p => ?_)
  · rw [Quaternion.re_sub, F.re_potential, zero_sub, neg_eq_zero]
    exact F.re_potential U.gauge i (U.map v)
  · have h2 := hF.transition_form i (jTurn.symm p) hve hx' hx
    have h3 : frameDeriv T.frame i (F.transition F.toMetricBundle e U.gauge U.gauge) (U.map v) =
        0 := by
      rw [frameDeriv, h1.mfderiv_eq, mfderiv_const]
      rfl
    rw [h3, h1.eq_of_nhds, zero_apply, zero_add] at h2
    have h4 : jTurn (F.form U.gauge i (U.map v) (jTurn.symm p)) =
      F.form U.gauge i (e (U.map v)) (jTurn (jTurn.symm p)) := h2
    rw [F.form_apply, F.form_apply, Ring.lie_def, Ring.lie_def, map_sub, jTurn_mul,
      jTurn_mul, jTurn.apply_symm_apply] at h4
    rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, h4, sub_self]

/-- A connection along the circles is turned. -/
private theorem alongCurve_turned (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hAB : ∀ x ∈ e.source, A (e x) = B x) (hv : v ∈ tubeDomain s ρ)
    (hd : Dense {t | U.map (t, v.2) ∈ e.source}) (t : ℝ) :
    F.alongCurve U.gauge A (fun t => U.map ((turned v).1 + t, (turned v).2)) t =
      -jTurn (F.alongCurve U.gauge B (fun t => U.map (v.1 + t, v.2)) (-t)) := by
  have hv' := turned_mem hv
  have hv₁ : v ∈ tubeDomain σ ρ := ⟨hσ.trans_lt hv.1, hv.2⟩
  have hv₁' : turned v ∈ tubeDomain σ ρ := ⟨hσ.trans_lt hv'.1, hv'.2⟩
  refine congrFun (Continuous.ext_on (hd.preimage (Homeomorph.subLeft v.1).isOpenMap)
    (U.isImaginaryPath_alongCurve hv₁' hA).continuous (jTurn.continuous.comp
      ((U.isImaginaryPath_alongCurve hv₁ hB).continuous.comp continuous_neg)).neg fun t ht => ?_) t
  have hw : (v.1 + -t, v.2) ∈ tubeDomain s ρ := hv
  have hwe : U.map (v.1 + -t, v.2) ∈ e.source := by
    rw [← sub_eq_add_neg]
    exact ht
  have h1 : ((turned v).1 + t, (turned v).2) = turned (v.1 + -t, v.2) := by
    rw [turned_apply, turned_apply]
    exact Prod.ext (by simp [add_comm]) rfl
  have h2 (j) : T.turn U.gauge (e (U.map (v.1 + -t, v.2))) 0 j =
      -T.turn U.gauge (U.map (v.1 + -t, v.2)) 0 j := by
    rw [turn_turned hσ hU hF.toIsIdentification hc hw hwe, Matrix.diagonal_mul]
    simp [turnedSign]
  have h3 : U.map (turned (v.1 + -t, v.2)) = e (U.map (v.1 + -t, v.2)) := (hU _ hw hwe).symm
  show _ = -jTurn (F.alongCurve U.gauge B (fun t => U.map (v.1 + t, v.2)) (-t))
  rw [U.alongCurve_eq hv₁', U.alongCurve_eq hv₁, h1, h3, map_smul, ← smul_neg, map_add, map_sum,
    neg_add, ← Finset.sum_neg_distrib]
  refine congrArg (c • ·) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_))
  · rw [MetricBundle.read, MetricBundle.read, MetricBundle.forms_turn_apply,
      MetricBundle.forms_turn_apply, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h2, hk _ hw hwe, hAB _ hwe, neg_smul, map_smul]
  · rw [h2, potential_turned hσ hU hF hc hk hw hwe, neg_smul, map_smul]

end

private theorem valueTurn_diagonal :
    valueTurn (Matrix.diagonal turnedSign) = -Matrix.diagonal turnedSign := by
  rw [valueTurn_eq_sum diagonal_turnedSign_mem, Fin.sum_univ_four]
  simp [turnedSign, symbolMatrix]

private theorem rotationAxis_jTurn (r : ℝ) (q : ℍ[ℝ]) :
    rotationAxis r (jTurn (star q)) = -jTurn (rotationAxis r q) := by
  have h1 : (jTurn (star q)).im = -jTurn q.im :=
    QuaternionAlgebra.ext neg_zero.symm rfl rfl rfl
  have h2 : (jTurn (star q)).re = q.re := Quaternion.re_star q
  rw [rotationAxis, rotationAxis, h1, h2, map_smul, smul_neg]

/-- **The term of the parallel circles is carried** with the connection by an isometry which turns
the tube.  The isometry need not be given at all points of the circles. -/
theorem FlatTube.circleTerm_turned (hσ : σ ≤ s)
    (hU : ∀ v ∈ tubeDomain s ρ, U.map v ∈ e.source → e (U.map v) = U.map (-v.1, reflectSlice v.2))
    (hF : F.IsIdentification F.toMetricBundle e) (hc : c ≠ 0)
    (hk : ∀ v ∈ tubeDomain s ρ, U.map v ∈ e.source → ∀ p,
      F.turn U.gauge (e (U.map v)) p = jTurn (F.turn U.gauge (U.map v) p))
    (hR0 : 0 < R) (hs : s < R / 2) (hR : R < ρ) (hr : 0 < r) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (hAB : ∀ x ∈ e.source, A (e x) = B x) (hv : v ∈ tubeDomain s ρ)
    (hve : U.map v ∈ e.source) (hd : Dense {t | U.map (t, v.2) ∈ e.source}) :
    U.circleTerm F R r A (e (U.map v)) = U.circleTerm F R r B (U.map v) := by
  have hv' : v ∈ tubeDomain σ ρ := ⟨hσ.trans_lt hv.1, hv.2⟩
  have hw' : turned v ∈ tubeDomain σ ρ :=
    ⟨hσ.trans_lt (turned_mem hv).1, (turned_mem hv).2⟩
  have h1 := U.values_read_circleTerm hR0 (hσ.trans_lt hs) hR hr hv' hB
  have h2 := U.values_read_circleTerm hR0 (hσ.trans_lt hs) hR hr hw' hA
  have h3 : F.alongCurve U.gauge A (fun t => U.map ((turned v).1 + t, (turned v).2)) =
      fun t => -jTurn (F.alongCurve U.gauge B (fun t => U.map (v.1 + t, v.2)) (-t)) :=
    funext (alongCurve_turned hσ hU hF hc hk hA hB hAB hv hd)
  have h4 : (Δ (tubePotential R)) (turned v).2 = (Δ (tubePotential R)) v.2 :=
    laplacian_reflectSlice R v.2
  have h5 (t : ℝ) : F.alongCurve U.gauge B (fun t => U.map (v.1 + t, v.2)) (t + ℓ) =
      F.alongCurve U.gauge B (fun t => U.map (v.1 + t, v.2)) t := by
    have h6 := U.map_add_period (v := (v.1 + t, v.2)) hv' 1
    rw [Int.cast_one, one_mul, add_assoc] at h6
    rw [U.alongCurve_eq hv', U.alongCurve_eq hv', h6]
  have h6 : U.map (turned v) = e (U.map v) := (hU v hv hve).symm
  rw [h3, transport_reverse (U.isImaginaryPath_alongCurve hv' hB) h5, rotationAxis_jTurn, h4,
    h6] at h2
  refine (F.values.turn U.gauge (e (U.map v))).injective (h2.trans ?_)
  have h6 : T.turn U.gauge (e (U.map v)) =
      Matrix.diagonal turnedSign * T.turn U.gauge (U.map v) := by
    rw [turn_turned hσ hU hF.toIsIdentification hc hv hve, ← mul_assoc,
      diagonal_turnedSign_mul_self, one_mul]
  ext i : 1
  have h7 : F.values.turn U.gauge (e (U.map v)) (U.circleTerm F R r B (U.map v)) i =
      -turnedSign i • jTurn (F.values.turn U.gauge (U.map v)
        (U.circleTerm F R r B (U.map v)) i) := by
    rw [MetricBundle.values_turn_apply, MetricBundle.values_turn_apply, h6,
      valueTurn_mul diagonal_turnedSign_mem (T.turn_mem _ _), valueTurn_diagonal, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hk v hv hve, Matrix.neg_mul, Matrix.neg_apply, Matrix.diagonal_mul, map_smul, smul_smul,
      neg_mul]
  refine Eq.trans ?_ (h7.trans (congrArg (fun a => -turnedSign i • jTurn (a i)) h1)).symm
  rcases eq_or_ne i 1 with rfl | hi
  · simp [turnedSign]
  · simp [hi]

end FurtherProofs.InstantonKnot
