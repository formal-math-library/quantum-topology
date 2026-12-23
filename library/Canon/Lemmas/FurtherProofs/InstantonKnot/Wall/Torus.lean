/-
The flat torus of area `π` and a line bundle of constant curvature over it.
-/
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume

/-!
# A line bundle of constant curvature over the flat torus

The fields of the coordinates, divided by `√π`, are an orthonormal frame of a flat torus of area
`π`.  A coordinate is a function on the complement of a circle; a multiple of it is the potential of
the line bundle there, and the degree of the line bundle is one.

## Main definitions and results

* `FurtherProofs.InstantonKnot.squareTorus`: the torus, with its area `volume_squareTorus`.
* `FurtherProofs.InstantonKnot.squareLine`: the line bundle.
* `FurtherProofs.InstantonKnot.torusCoord`: the coordinates in which its gauges are given.
* `FurtherProofs.InstantonKnot.gaugeCurvature_squareLine`: its curvature is constant.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Real

noncomputable section

namespace FurtherProofs.InstantonKnot

open FlatTorus

/-- A function on the torus is smooth where its composite with the projection is. -/
theorem contMDiffAt_of_proj {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : FlatTorus 2 → V} {x : EuclideanSpace ℝ (Fin 2)} (h : ContDiffAt ℝ ∞ (f ∘ proj) x) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, V) ∞ f (proj x) := by
  set y := extChartAt (𝓡 2) (proj x) (proj x)
  have hy : proj y = proj x := proj_extChartAt (proj x) (mem_extChartAt_source (proj x))
  rw [contMDiffAt_iff]
  refine ⟨isOpenQuotientMap_proj.continuousAt_comp_iff.1 h.continuousAt, ?_⟩
  change ContDiffWithinAt ℝ ∞ (writtenInExtChartAt (𝓡 2) 𝓘(ℝ, V) (proj x) f) (range (𝓡 2)) y
  rw [writtenInExtChartAt_eq, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
  have h1 : ContDiffAt ℝ ∞ (fun z => (f ∘ proj) (z + (x - y))) y :=
    ContDiffAt.comp (g := f ∘ proj) (f := fun z => z + (x - y)) y
      (by rwa [add_sub_cancel]) (contDiffAt_id.add contDiffAt_const)
  rwa [comp_proj_add_sub f hy] at h1

/-- The value of a coordinate from `k / 3` on. -/
def torusCoord (k : Fin 3) (i : Fin 2) (q : FlatTorus 2) : ℝ :=
  AddCircle.equivIco (1 : ℝ) (k / 3) (q i)

private theorem torusCoord_eq {k : Fin 3} {i : Fin 2} {q : FlatTorus 2} {r : ℝ}
    (hr : r ∈ Ico (k / 3 : ℝ) (k / 3 + 1)) (h : q i = (r : AddCircle (1 : ℝ))) :
    torusCoord k i q = r := by
  rw [torusCoord, h, AddCircle.equivIco_coe_eq hr]

private theorem exists_torusCoord_eq_add (k : Fin 3) {i : Fin 2} {q : FlatTorus 2} {r : ℝ}
    (h : q i = (r : AddCircle (1 : ℝ))) : ∃ m : ℤ, torusCoord k i q = r + m := by
  have h1 : ((torusCoord k i q - r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, ← h, sub_eq_zero]
    exact AddCircle.coe_equivIco
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff _).1 h1
  exact ⟨m, by linarith [show (m : ℝ) = torusCoord k i q - r by simpa using hm]⟩

private theorem measurable_torusCoord (k : Fin 3) (i : Fin 2) : Measurable (torusCoord k i) :=
  measurable_subtype_coe.comp ((AddCircle.measurableEquivIco (1 : ℝ) _).measurable.comp
    (measurable_pi_apply i))

/-- The points whose coordinates are different from `k / 3`. -/
private def away (k : Fin 3) : Set (FlatTorus 2) :=
  {q | ∀ i, q i ≠ ((k / 3 : ℝ) : AddCircle (1 : ℝ))}

/-- A point over a point of the set. -/
private theorem exists_over {k : Fin 3} {q : FlatTorus 2} (hq : q ∈ away k) :
    ∃ x : EuclideanSpace ℝ (Fin 2), proj x = q ∧ ∀ i, x i ∈ Ioo (k / 3 : ℝ) (k / 3 + 1) := by
  refine ⟨WithLp.toLp 2 fun i => torusCoord k i q, ?_, fun i => ?_⟩
  · funext i
    exact AddCircle.coe_equivIco
  · have h := (AddCircle.equivIco (1 : ℝ) (k / 3) (q i)).2
    refine ⟨lt_of_le_of_ne h.1 fun h0 => hq i ?_, h.2⟩
    rw [h0]
    exact AddCircle.coe_equivIco.symm

/-- A coordinate is a coordinate of the plane near a point over the set. -/
private theorem torusCoord_comp_eventuallyEq {k : Fin 3} {x : EuclideanSpace ℝ (Fin 2)} {i : Fin 2}
    (hx : x i ∈ Ioo (k / 3 : ℝ) (k / 3 + 1)) : torusCoord k i ∘ proj =ᶠ[𝓝 x] fun y => y i := by
  have h : Continuous fun y : EuclideanSpace ℝ (Fin 2) => y i := by fun_prop
  filter_upwards [h.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx)] with y hy
  exact torusCoord_eq (Ioo_subset_Ico_self hy) rfl

/-- The coordinates of the torus and of the plane differ by integers. -/
theorem exists_torusCoord_proj (k : Fin 3) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ m : ℤ, torusCoord k i (proj x) = x i + m :=
  exists_torusCoord_eq_add k rfl

private theorem isOpen_away (k : Fin 3) : IsOpen (away k) := by
  rw [show away k = ⋂ i : Fin 2, {q | q i ≠ ((k / 3 : ℝ) : AddCircle (1 : ℝ))} by ext; simp [away]]
  have h (i : Fin 2) : Continuous fun q : FlatTorus 2 => (q i : AddCircle (1 : ℝ)) :=
    continuous_apply (A := fun _ : Fin 2 => AddCircle (1 : ℝ)) i
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (h i) continuous_const

private theorem contMDiffOn_torusCoord (k : Fin 3) (i : Fin 2) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (torusCoord k i) (away k) := by
  intro q hq
  obtain ⟨x, rfl, hx⟩ := exists_over hq
  have h : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y i := by fun_prop
  exact (contMDiffAt_of_proj (h.contDiffAt.congr_of_eventuallyEq
    (torusCoord_comp_eventuallyEq (hx i)))).contMDiffWithinAt

private theorem exists_mem_away (q : FlatTorus 2) : ∃ k, q ∈ away k := by
  by_contra! h
  have h1 (k : Fin 3) : ∃ i : Fin 2, torusCoord 0 i q = k / 3 := by
    obtain ⟨i, hi⟩ : ∃ i, q i = ((k / 3 : ℝ) : AddCircle (1 : ℝ)) := by
      have := h k
      simpa only [away, mem_ofPred_eq, not_forall, not_not] using this
    refine ⟨i, ?_⟩
    have h2 : (k / 3 : ℝ) ∈ Ico ((0 : Fin 3) / 3 : ℝ) ((0 : Fin 3) / 3 + 1) := by
      fin_cases k <;> norm_num
    exact torusCoord_eq h2 hi
  choose f hf using h1
  have h3 : Function.Injective f := fun k l hkl => by
    have := (hf k).symm.trans ((congrArg (torusCoord 0 · q) hkl).trans (hf l))
    have h4 : (k : ℝ) = l := by linarith
    exact Fin.ext (by exact_mod_cast h4)
  exact absurd (Fintype.card_le_of_injective f h3) (by simp)

/-- The factor of the frame, as a matrix. -/
private def scale : Matrix (Fin 2) (Fin 2) ℝ := (√π)⁻¹ • 1

private theorem det_scale : scale.det = π⁻¹ := by
  rw [scale, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, inv_pow,
    sq_sqrt pi_pos.le]

private theorem isUnit_det_scale : IsUnit scale.det := by
  rw [det_scale]
  exact isUnit_iff_ne_zero.2 (inv_ne_zero pi_ne_zero)

private theorem sum_scale_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (i : Fin 2)
    (v : Fin 2 → V) : ∑ j, scale i j • v j = (√π)⁻¹ • v i := by
  simp [scale, Matrix.one_apply, ite_smul]

/-- **The flat torus of area `π`.** -/
def squareTorus : MetricFrame (𝓡 2) (FlatTorus 2) 2 where
  frame i q := (√π)⁻¹ • torusFrame i q
  Index := Fin 3
  countable_index := inferInstance
  source := away
  isOpen_source := isOpen_away
  exists_mem_source := exists_mem_away
  turn _ _ := 1
  turn_mem _ _ := one_mem _
  measurable_turn _ _ _ := measurable_const
  isLocalFrameOn k := by
    have h := (isLocalFrameOn_matrix_smul (isLocalFrameOn_torusFrame (d := 2))
      isUnit_det_scale).mono (subset_univ (away k))
    have h1 : (fun (i : Fin 2) (q : FlatTorus 2) => ∑ j, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j •
        (√π)⁻¹ • torusFrame j q) = fun i q => ∑ j, scale i j • torusFrame j q := by
      funext i q
      refine Eq.trans ?_ (sum_scale_smul i _).symm
      simp [Matrix.one_apply, ite_smul]
    rwa [h1]

/-- The coordinates of the torus and of the plane differ by constants near a point. -/
theorem eventually_torusCoord_proj {k : Fin 3} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : proj x ∈ squareTorus.source k) (i : Fin 2) :
    ∃ m : ℤ, ∀ᶠ y in 𝓝 x, torusCoord k i (proj y) = y i + m := by
  obtain ⟨x', hx', h⟩ := exists_over hx
  choose m hm using proj_eq_proj_iff.1 hx'.symm
  refine ⟨m i, ?_⟩
  have h1 : Continuous fun y : EuclideanSpace ℝ (Fin 2) => y i + m i := by fun_prop
  have h2 : x i + m i = x' i := by linarith [hm i]
  filter_upwards [h1.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (h2 ▸ h i))] with y hy
  refine torusCoord_eq (Ioo_subset_Ico_self hy) ?_
  rw [AddCircle.coe_add, (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := m i)).2 ⟨m i, by simp⟩, add_zero]
  rfl

/-- The frame of the torus. -/
theorem frame_squareTorus (i : Fin 2) (q : FlatTorus 2) :
    squareTorus.frame i q = (√π)⁻¹ • torusFrame i q := rfl

private theorem turn_eq_one (k : squareTorus.Index) (q : FlatTorus 2) : squareTorus.turn k q = 1 :=
  rfl

/-- The gauges of the torus have the same frame. -/
theorem turn_squareTorus {k : squareTorus.Index} {q : FlatTorus 2}
    (_hk : q ∈ squareTorus.source k) : squareTorus.turn k q = 1 := rfl

/-- The area of the torus. -/
theorem volume_squareTorus : squareTorus.volume.real univ = π := by
  have h : squareTorus.frame = fun i q => ∑ j, scale i j • torusFrame j q := by
    funext i q
    exact (sum_scale_smul (V := TangentSpace (𝓡 2) q) i fun j => torusFrame j q).symm
  have h1 : squareTorus.volume = (ENNReal.ofReal |scale.det|)⁻¹ • haar 2 := by
    rw [MetricFrame.volume, h, frameVolume_matrix_smul isLocalFrameOn_torusFrame isUnit_det_scale,
      frameVolume_torusFrame_eq_haar]
  rw [h1, measureReal_ennreal_smul_apply, det_scale, abs_of_pos (inv_pos.2 pi_pos),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (inv_pos.2 pi_pos).le, inv_inv, probReal_univ,
    mul_one]

/-- The fields of the frame commute. -/
private theorem bracket_squareTorus {k : squareTorus.Index} {q : FlatTorus 2} (i j m : Fin 2) :
    squareTorus.bracket k i j m q = 0 := by
  have h (i : Fin 2) : squareTorus.gauge k i = (√π)⁻¹ • torusFrame i := by
    funext q
    exact (by simp [Matrix.one_apply, ite_smul] :
      ∑ j, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j • (√π)⁻¹ • torusFrame j q = (√π)⁻¹ • torusFrame i q)
  have hd (i : Fin 2) := (contMDiff_torusFrame (d := 2) i q).mdifferentiableAt (by simp)
  rw [MetricFrame.bracket, h, h, VectorField.mlieBracket_const_smul_left (hd i),
    VectorField.mlieBracket_const_smul_right (hd j), mlieBracket_torusFrame]
  simp

/-- The derivative along a field of the frame. -/
theorem frameDeriv_squareTorus {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : Fin 2) (f : FlatTorus 2 → V) (x : EuclideanSpace ℝ (Fin 2)) :
    frameDeriv squareTorus.frame i f (proj x) =
      (√π)⁻¹ • fderiv ℝ (f ∘ proj) x (EuclideanSpace.single i 1) := by
  rw [← frameDeriv_torusFrame_proj]
  exact map_smul (mfderiv (𝓡 2) 𝓘(ℝ, V) f (proj x)) (√π)⁻¹ (torusFrame i (proj x))

/-- The rotation from the gauge to the identification of the fibre. -/
private def linePhase (k : Fin 3) (q : FlatTorus 2) : Circle :=
  Circle.exp (2 * π * torusCoord k 0 q * torusCoord 0 1 q)

/-- The derivative of a wave of the plane. -/
private theorem hasFDerivAt_wave (m : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y => Complex.exp (((2 * π * m * y 1 : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((2 * π * m * x 1 : ℝ) : ℂ) * Complex.I) •
        ((2 * π * m : ℝ) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
          Complex.I) x := by
  refine HasFDerivAt.cexp ?_
  have h := (((2 * π * m : ℝ) • (EuclideanSpace.proj 1 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight Complex.I).hasFDerivAt (x := x)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  simp

/-- The quotient of two rotations over the plane. -/
private theorem exists_linePhase_div {k l : Fin 3} {q : FlatTorus 2} (hk : q ∈ away k)
    (hl : q ∈ away l) : ∃ (x : EuclideanSpace ℝ (Fin 2)) (m : ℤ), proj x = q ∧
      torusCoord k 0 q - torusCoord l 0 q = m ∧
      (fun q => ((linePhase k q / linePhase l q : Circle) : ℂ)) ∘ proj =ᶠ[𝓝 x]
        fun y => Complex.exp (((2 * π * m * y 1 : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨x, rfl, hx⟩ := exists_over hk
  obtain ⟨x', hx', hx1⟩ := exists_over hl
  have hl0 : torusCoord l 0 (proj x) = x' 0 :=
    torusCoord_eq (Ioo_subset_Ico_self (hx1 0)) (by rw [← hx']; rfl)
  have hk0 : torusCoord k 0 (proj x) = x 0 := torusCoord_eq (Ioo_subset_Ico_self (hx 0)) rfl
  obtain ⟨m, hm⟩ := exists_torusCoord_eq_add k (i := 0) (q := proj x) (r := x' 0)
    (by rw [← hx']; rfl)
  rw [hk0] at hm
  refine ⟨x, m, rfl, by rw [hk0, hl0, hm, add_sub_cancel_left], ?_⟩
  have h : Continuous fun y : EuclideanSpace ℝ (Fin 2) => y 0 - m := by fun_prop
  have h1 : x 0 - m ∈ Ioo (l / 3 : ℝ) (l / 3 + 1) := by
    rw [hm, add_sub_cancel_right]
    exact hx1 0
  filter_upwards [torusCoord_comp_eventuallyEq (hx 0),
    h.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h1)] with y hy hy'
  obtain ⟨n, hn⟩ := exists_torusCoord_eq_add 0 (i := 1) (q := proj y) rfl
  have h3 : torusCoord k 0 (proj y) = y 0 := hy
  have h4 : torusCoord l 0 (proj y) = y 0 - m := torusCoord_eq (Ioo_subset_Ico_self hy') (by
    rw [AddCircle.coe_sub, (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := m)).2 ⟨m, by simp⟩, sub_zero]
    rfl)
  rw [Function.comp_apply, linePhase, linePhase, ← Circle.exp_sub, h3, h4, hn, Circle.coe_exp]
  have h5 : (((2 * π * y 0 * (y 1 + n) - 2 * π * (y 0 - m) * (y 1 + n) : ℝ) : ℂ) * Complex.I) =
      ((2 * π * m * y 1 : ℝ) : ℂ) * Complex.I + (m * n : ℤ) * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [h5, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The potential along the fields of the frame. -/
private def lineRate (k : Fin 3) : Fin 2 → FlatTorus 2 → ℝ :=
  ![0, fun q => -(2 * √π) * torusCoord k 0 q]

private theorem contMDiffOn_lineRate (k : Fin 3) (i : Fin 2) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (lineRate k i) (away k) := by
  fin_cases i
  · exact contMDiffOn_const
  · exact contMDiffOn_const.mul (contMDiffOn_torusCoord k 0)

private theorem lineRate_sub {k l : Fin 3} {q : FlatTorus 2} {m : ℤ}
    (h : torusCoord k 0 q - torusCoord l 0 q = m) (i : Fin 2) :
    lineRate l i q - lineRate k i q = (√π)⁻¹ * (2 * π * m * if 1 = i then 1 else 0) := by
  have h1 : (√π)⁻¹ * π = √π := by
    rw [inv_mul_eq_div, div_sqrt]
  fin_cases i
  · simp [lineRate]
  · simp only [lineRate, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, if_true, ← h]
    linear_combination -2 * (torusCoord k 0 q - torusCoord l 0 q) * h1

/-- **A line bundle of constant curvature over the torus.** -/
def squareLine : LineBundle squareTorus where
  phase := linePhase
  measurable_phase k := by
    have h : Measurable fun q => ((linePhase k q : Circle) : ℂ) := by
      simp only [linePhase, Circle.coe_exp]
      have := measurable_torusCoord k 0
      have := measurable_torusCoord 0 1
      fun_prop
    rwa [BorelSpace.measurable_eq (α := FlatTorus 2), BorelSpace.measurable_eq (α := ℂ)] at h
  contMDiffOn_phase k l q hq := by
    obtain ⟨x, m, rfl, -, h⟩ := exists_linePhase_div hq.1 hq.2
    have h0 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => 2 * π * m * y 1 := by fun_prop
    have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) =>
        Complex.exp (((2 * π * m * y 1 : ℝ) : ℂ) * Complex.I) :=
      ((Complex.ofRealCLM.contDiff.comp h0).mul contDiff_const).cexp
    exact (contMDiffAt_of_proj (h1.contDiffAt.congr_of_eventuallyEq h)).contMDiffWithinAt
  rate := lineRate
  contMDiffOn_rate k i := (contMDiffOn_lineRate k i).congr fun q _ => by
    simp [turn_eq_one, Matrix.one_apply]
  frameDeriv_phase k l i q hk hl := by
    obtain ⟨x, m, rfl, hm, h⟩ := exists_linePhase_div hk hl
    have h1 : ((linePhase k (proj x) / linePhase l (proj x) : Circle) : ℂ) = _ := h.self_of_nhds
    refine (frameDeriv_squareTorus i _ x).trans ?_
    rw [h.fderiv_eq, (hasFDerivAt_wave m x).fderiv, h1, lineRate_sub hm i]
    by_cases hi : (1 : Fin 2) = i
    · simp [hi]
      ring
    · simp [hi]

/-- The rotations from the gauges of the line bundle to the identification of the fibres. -/
theorem phase_squareLine (k : Fin 3) (q : FlatTorus 2) :
    squareLine.phase k q = Circle.exp (2 * π * torusCoord k 0 q * torusCoord 0 1 q) := rfl

/-- The potentials of the line bundle. -/
theorem rate_squareLine (k : Fin 3) (i : Fin 2) (q : FlatTorus 2) :
    squareLine.rate k i q = if i = 1 then -(2 * √π) * torusCoord k 0 q else 0 := by
  fin_cases i <;> rfl

/-- The torus is flat. -/
theorem connection_squareTorus {k : squareTorus.Index} {q : FlatTorus 2}
    (_hk : q ∈ squareTorus.source k) (i j m : Fin 2) : squareTorus.connection k i q j m = 0 := by
  simp [MetricFrame.connection, MetricFrame.leviCivita, bracket_squareTorus]

/-- The curvature of the line bundle is constant. -/
theorem gaugeCurvature_squareLine {k : squareTorus.Index} {q : FlatTorus 2}
    (hk : q ∈ squareTorus.source k) :
    squareLine.toMetricBundle.gaugeCurvature k 0 1 q 1 = -2 * Complex.I := by
  have hg (i : Fin 2) (q : FlatTorus 2) (p : ℂ) :
      squareLine.toMetricBundle.gaugeForm k i q p = lineRate k i q • (Complex.I * p) := by
    rw [MetricBundle.gaugeForm_apply]
    simp [turn_eq_one, Matrix.one_apply, LineBundle.toMetricBundle, squareLine]
  have h0 : squareLine.toMetricBundle.gaugeForm k 0 = fun _ => 0 := by
    funext q
    ext p
    rw [hg]
    simp [lineRate]
  have hframe : squareTorus.gauge k = squareTorus.frame := by
    funext i q
    simp [MetricFrame.gauge, turn_eq_one, Matrix.one_apply]
  obtain ⟨x, rfl, hx⟩ := exists_over hk
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    (-(2 * √π) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight Complex.I
  have h1 : (fun q => squareLine.toMetricBundle.gaugeForm k 1 q 1) ∘ proj =ᶠ[𝓝 x] L := by
    filter_upwards [torusCoord_comp_eventuallyEq (hx 0)] with y hy
    have h2 : torusCoord k 0 (proj y) = y 0 := hy
    rw [Function.comp_apply, hg, mul_one]
    simp [lineRate, h2, L]
  have h2 := frameDeriv_clm_apply squareTorus.frame 0 (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ))
    ((squareLine.toMetricBundle.contMDiffAt_gaugeForm hk 1).mdifferentiableAt (by simp))
  have h3 : frameDeriv squareTorus.frame 0 (squareLine.toMetricBundle.gaugeForm k 1) (proj x) 1 =
      -2 * Complex.I := by
    have h4 : (√π)⁻¹ * √π = 1 := inv_mul_cancel₀ (sqrt_pos.2 pi_pos).ne'
    refine h2.symm.trans ((frameDeriv_squareTorus 0 _ x).trans ?_)
    refine (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ =>
      (√π)⁻¹ • A (EuclideanSpace.single 0 1)) (h1.fderiv_eq.trans L.fderiv)).trans ?_
    have h5 : L (EuclideanSpace.single 0 1) = (-(2 * √π)) • Complex.I := by simp [L]
    simp only [h5, smul_smul]
    rw [show (√π)⁻¹ * -(2 * √π) = -2 by linear_combination -2 * h4]
    simp
  rw [MetricBundle.gaugeCurvature, hframe, h0, frameDeriv_fun_const, Ring.lie_def]
  simp [bracket_squareTorus, h3]

end FurtherProofs.InstantonKnot
