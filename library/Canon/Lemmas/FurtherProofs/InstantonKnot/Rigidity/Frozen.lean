/-
The metric which is flat near a circle of latitude on the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.LatitudeDeriv
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeMatrix

/-!
# The metric which is flat near a circle of latitude

In a thin tube about a circle of latitude the metric of Fubini and Study is near to one which is
flat in a smaller tube.  The change keeps the volume and the Kähler form, so the standard connection
is anti-self-dual for both metrics.

## Main results

* `FurtherProofs.InstantonKnot.exists_isFrozen`: the metric exists and is near to the given one.
* `FurtherProofs.InstantonKnot.IsFrozen.det_eq_one`: it has the same volume.
* `FurtherProofs.InstantonKnot.IsFrozen.exists_flatTube`: the flat tube.
* `FurtherProofs.InstantonKnot.IsFrozen.selfDualCurvature_zero`: the standard connection is
  anti-self-dual.
-/

open scoped Manifold ContDiff Matrix Quaternion
open Set Manifold Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

section Kaehler

/-- An imaginary quaternion is determined by its commutators. -/
private theorem eq_smul_of_lie {p q : ℍ[ℝ]} (hp : p.re = 0) (hq : q.re = 0) {r : ℝ}
    (h : ∀ v : ℍ[ℝ], ⁅p, v⁆ = r • ⁅q, v⁆) : p = r • q := by
  refine sub_eq_zero.1 (QuaternionBundle.eq_zero_of_forall_lie (by simp [hp, hq]) fun v => ?_)
  rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, ← Ring.lie_def, h, Ring.lie_def,
    smul_mul_assoc, mul_smul_comm, smul_sub, sub_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {k : T.Index} {x : M}

/-- The curvature of the standard connection in a gauge is the Kähler form, up to a factor. -/
theorem QuaternionBundle.IsKaehler.exists_curvature_localForm_eq (hF : F.IsKaehler)
    (x : T.piece k) : ∃ q : ℍ[ℝ], ∀ i j, PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k)
      (F.localForm k 0) i j x = (kaehlerMatrix i j : ℝ) • q := by
  obtain ⟨J, -, hJ⟩ := hF k x x.2
  have h (i j : Fin 4) (v : ℍ[ℝ]) := (F.lie_curvature_localForm_zero x i j v).trans (by rw [hJ])
  refine ⟨_, fun i j => eq_smul_of_lie (F.re_curvature_localForm_zero x i j)
    (F.re_curvature_localForm_zero x 0 1) fun v => (h i j v).trans ?_⟩
  rw [h]
  simp [kaehlerMatrix]

/-- If a change of the metric keeps the Kähler form, the curvature of the standard connection is
the same. -/
theorem QuaternionBundle.IsKaehler.curvature_stretch_zero (hF : F.IsKaehler) {G : T.Stretch}
    (hk : x ∈ T.source k) (hG : G.turned k x * kaehlerMatrix.map (Int.cast : ℤ → ℝ) *
      (G.turned k x)ᵀ = kaehlerMatrix.map (Int.cast : ℤ → ℝ)) (i j : Fin 4) :
    (F.stretch G).curvature 0 i j x = F.curvature 0 i j x := by
  obtain ⟨q, hq⟩ := hF.exists_curvature_localForm_eq ⟨x, hk⟩
  set R := T.turn k x with hR
  set K : Fin 4 → Fin 4 → ℍ[ℝ] := fun i j => F.turn k x (F.curvature 0 i j x) with hK
  set K' : Fin 4 → Fin 4 → ℍ[ℝ] := fun i j => (kaehlerMatrix i j : ℝ) • q
  have h1 : PropertyP.rotated R K = K' := funext fun i => funext fun j =>
    (QuaternionBundle.sum_turn_curvature (F := F) (A := 0) (x := ⟨x, hk⟩)
      (MetricBundle.isSmooth_zero.isDiffAt _) i j).trans (hq i j)
  have h2 : K = PropertyP.rotated Rᵀ K' := by
    rw [← h1, PropertyP.rotated_rotated, transpose_mul_of_mem (T.turn_mem k x),
      PropertyP.rotated_one]
  have h3 : PropertyP.rotated (G.turned k x) K' = K' := by
    funext i j
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j • q) hG
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul,
      Finset.sum_smul] at h
    rw [Finset.sum_comm] at h
    simp only [PropertyP.rotated, K', smul_smul, ← h, mul_right_comm]
  have h4 : PropertyP.rotated (G.toFun x) K = K := by
    have h : G.toFun x * Rᵀ = Rᵀ * G.turned k x := by
      rw [MetricFrame.Stretch.turned, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        transpose_mul_of_mem (T.turn_mem k x), one_mul]
    rw [h2, PropertyP.rotated_rotated, h, ← PropertyP.rotated_rotated, h3]
  have h5 := F.curvature_stretch G (A := 0) (x := x) (MetricBundle.isSmooth_zero.isSmoothAt x) i j
  have h6 : G.components (0 : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) = 0 := by
    funext y
    ext a : 1
    simp [G.components_apply]
  rw [h6] at h5
  rw [h5]
  apply (F.turn k x).injective
  have h7 := congrFun (congrFun h4 i) j
  simp only [PropertyP.rotated, map_sum, map_smul]
  exact h7

end Kaehler

variable {t R : ℝ} {y : EuclideanSpace ℝ (Fin 3)} {x : ProjectivePlane}

/-- The cut-off moves the places towards the axis. -/
private theorem norm_smoothTransition_smul_lt (hy : ‖y‖ < 1 / 8) (a : ℝ) :
    ‖Real.smoothTransition a • y‖ < 1 / 8 := by
  rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg a)]
  exact (mul_le_of_le_one_left (norm_nonneg y) (Real.smoothTransition.le_one a)).trans_lt hy

/-- The new frame keeps the volume. -/
theorem det_frozenMatrix (ht : t ∈ Icc 0 1) (hy : ‖y‖ < 1 / 8) (R : ℝ) :
    (frozenMatrix t R y).det = 1 := by
  rw [frozenMatrix, Matrix.det_mul, Matrix.det_nonsing_inv, det_latitudeMatrix ht hy,
    det_latitudeMatrix ht (norm_smoothTransition_smul_lt hy _), Ring.inverse_one, one_mul]

/-- The new frame keeps the Kähler form. -/
theorem frozenMatrix_mul_mul_transpose (ht : t ∈ Icc 0 1) (hy : ‖y‖ < 1 / 8) (R : ℝ) :
    frozenMatrix t R y * kaehlerMatrix.map (Int.cast : ℤ → ℝ) * (frozenMatrix t R y)ᵀ =
      kaehlerMatrix.map (Int.cast : ℤ → ℝ) := by
  have h1 := latitudeMatrix_mul_mul_transpose ht hy
  have hy' := norm_smoothTransition_smul_lt hy ((‖y‖ ^ 2 / (4 * R ^ 2) - 1) / 3)
  have h2 := latitudeMatrix_mul_mul_transpose ht hy'
  have h3 : IsUnit (latitudeMatrix t (Real.smoothTransition ((‖y‖ ^ 2 / (4 * R ^ 2) - 1) / 3) •
      y)).det := by rw [det_latitudeMatrix ht hy']; exact isUnit_one
  rw [frozenMatrix]
  generalize latitudeMatrix t (Real.smoothTransition ((‖y‖ ^ 2 / (4 * R ^ 2) - 1) / 3) • y) = A
    at h2 h3
  have h4 : A⁻¹ * latitudeMatrix t y * kaehlerMatrix.map (Int.cast : ℤ → ℝ) *
      (A⁻¹ * latitudeMatrix t y)ᵀ = A⁻¹ * (latitudeMatrix t y *
        kaehlerMatrix.map (Int.cast : ℤ → ℝ) * (latitudeMatrix t y)ᵀ) * (A⁻¹)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h4, h1]
  conv_lhs => rw [← h2]
  have h5 : Aᵀ * (A⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ h3, Matrix.transpose_one]
  simp only [Matrix.mul_assoc, h5, mul_one, Matrix.nonsing_inv_mul_cancel_left _ _ h3]

/-- Near the axis the new frame is that of the coordinates. -/
theorem frozenMatrix_eq_latitudeMatrix (t : ℝ) (hy : ‖y‖ ≤ 2 * R) :
    frozenMatrix t R y = latitudeMatrix t y := by
  have h : ‖y‖ ^ 2 / (4 * R ^ 2) ≤ 1 :=
    div_le_one_of_le₀ (by nlinarith [norm_nonneg y]) (by positivity)
  rw [frozenMatrix, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul,
    latitudeMatrix_zero, inv_one, one_mul]

/-- Away from the axis the frame does not change. -/
theorem frozenMatrix_eq_one (ht : t ∈ Icc 0 1) (hR : 0 < R) (hR' : 4 * R ≤ ‖y‖)
    (hy : ‖y‖ < 1 / 8) : frozenMatrix t R y = 1 := by
  have h : 4 ≤ ‖y‖ ^ 2 / (4 * R ^ 2) := (le_div_iff₀ (by positivity)).2 (by nlinarith)
  rw [frozenMatrix, Real.smoothTransition.one_of_one_le (by linarith), one_smul,
    Matrix.nonsing_inv_mul _ (by rw [det_latitudeMatrix ht hy]; exact isUnit_one)]

/-- The new frame depends smoothly on the circle and the place. -/
theorem contDiffOn_frozenMatrix_prod (R : ℝ) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => frozenMatrix z.1 R z.2 i j)
      {z | z.1 ∈ Icc 0 1 ∧ ‖z.2‖ < 1 / 8} := by
  have h0 : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (z.1, Real.smoothTransition ((‖z.2‖ ^ 2 / (4 * R ^ 2) - 1) / 3) • z.2) :=
    contDiff_fst.prodMk ((Real.smoothTransition.contDiff.comp (((((contDiff_norm_sq ℝ).comp
      contDiff_snd).div_const _).sub contDiff_const).div_const _)).smul contDiff_snd)
  have h1 := PropertyP.contDiffOn_matrix_inv_apply (fun i j => (contDiffOn_latitudeMatrix i j).comp
    h0.contDiffOn fun z (hz : z.1 ∈ Icc 0 1 ∧ ‖z.2‖ < 1 / 8) =>
      ⟨hz.1, norm_smoothTransition_smul_lt hz.2 _⟩) fun z hz =>
        (det_latitudeMatrix hz.1 (norm_smoothTransition_smul_lt hz.2 _)).trans_ne one_ne_zero
  exact ContDiffOn.sum (s := Finset.univ) fun k _ => (h1 i k).mul (contDiffOn_latitudeMatrix k j)

/-- The new frame is smooth. -/
theorem contDiffOn_frozenMatrix (ht : t ∈ Icc 0 1) (R : ℝ) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => frozenMatrix t R y i j) {y | ‖y‖ < 1 / 8} := by
  have h := (contDiffOn_frozenMatrix_prod R i j).comp (f := Prod.mk t) (s := {y | ‖y‖ < 1 / 8})
    (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy => ⟨ht, hy⟩
  exact h

/-- A matrix near to one is near to one in every orthonormal frame. -/
private theorem abs_transpose_mul_mul_sub_le {T P : Matrix (Fin 4) (Fin 4) ℝ} {η : ℝ}
    (hT : T ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hP : ∀ i j, |P i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ η / 16) (i j : Fin 4) :
    |(Tᵀ * P * T) i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ η := by
  have h1 (a b : Fin 4) : |T a b| ≤ 1 :=
    entry_norm_bound_of_unitary (Matrix.mem_specialOrthogonalGroup_iff.1 hT).1 a b
  have h2 : Tᵀ * P * T - 1 = Tᵀ * (P - 1) * T := by
    rw [Matrix.mul_sub, Matrix.sub_mul, mul_one, transpose_mul_of_mem hT]
  rw [← Matrix.sub_apply, h2, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  have h3 (b a : Fin 4) : |Tᵀ i a * (P - 1) a b * T b j| ≤ η / 16 := by
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (h1 b j)).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (h1 a i)).trans (hP a b))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => h3 b a)).trans_eq ?_)
  simp
  ring

/-- **The metric which is flat near a circle of latitude**, near to that of Fubini and Study. -/
theorem exists_isFrozen {η : ℝ} (hη : 0 < η) : ∃ R₀ > 0, ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo 0 1,
    ∃ G : latitudeFrame.Stretch, IsFrozen t R G ∧
      ∀ x i j, |G.toFun x i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ η := by
  classical
  obtain ⟨R₀, ⟨h0, hR₀⟩, h⟩ := exists_abs_frozenMatrix_sub_le (by positivity : 0 < η / 16)
  refine ⟨R₀, h0, fun R hR t ht => ?_⟩
  have hR' : 4 * R < 1 / 8 := by linarith [hR.2]
  have ht' := Ioo_subset_Icc_self ht
  set P : ProjectivePlane → Matrix (Fin 4) (Fin 4) ℝ := fun x =>
    if ‖latitudeCoord t x‖ < 1 / 8 then frozenMatrix t R (latitudeCoord t x) else 1
  have h1 {x : ProjectivePlane} (hx : ‖latitudeCoord t x‖ < 1 / 8) :
      P x = frozenMatrix t R (latitudeCoord t x) := if_pos hx
  have h2 {x : ProjectivePlane} (hx : 4 * R < ‖latitudeCoord t x‖) : P x = 1 := by
    by_cases h : ‖latitudeCoord t x‖ < 1 / 8
    · rw [h1 h, frozenMatrix_eq_one ht' hR.1 hx.le h]
    · exact if_neg h
  have h3 (i j : Fin 4) : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ (fun x => P x i j)
      (latitudeCover.source none) := fun x hx => by
    have hc := (contMDiffOn_latitudeCoord t).contMDiffAt
      ((latitudeCover.isOpen_source none).mem_nhds hx)
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases h : ‖latitudeCoord t x‖ < 1 / 8
    · have h4 := (contDiffOn_frozenMatrix ht' R i j).contDiffAt
        ((isOpen_lt continuous_norm continuous_const).mem_nhds h)
      refine (h4.comp_contMDiffAt hc).congr_of_eventuallyEq ?_
      filter_upwards [hc.continuousAt.norm.eventually_lt continuousAt_const h] with y hy
      rw [h1 hy]
      rfl
    · refine (contMDiffAt_const (c := (1 : Matrix (Fin 4) (Fin 4) ℝ) i j)).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_const.eventually_lt hc.continuousAt.norm
        (hR'.trans_le (not_lt.1 h))] with y hy
      rw [h2 hy]
  have h4 {x : ProjectivePlane} (hx : x ∈ latitudeTube t (4 * R)) : ‖latitudeCoord t x‖ < 1 / 8 :=
    hx.2.trans_lt hR'
  set G : latitudeFrame.Stretch := .ofGauge none (isClosed_latitudeTube ht hR') inter_subset_left h3
    (fun x hx => by rw [h1 (h4 hx), det_frozenMatrix ht' (h4 hx)]; exact one_pos)
    fun x hx hx' => h2 (not_le.1 fun h => hx' ⟨hx, h⟩)
  have h5 {x : ProjectivePlane} (hx : x ∉ latitudeTube t (4 * R)) : G.toFun x = 1 := if_neg hx
  refine ⟨G, ⟨fun {x} hx => ?_, h5⟩, fun x i j => ?_⟩
  · exact (MetricFrame.Stretch.turned_ofGauge _ _ _ _ _ hx.1).trans (h1 (h4 hx))
  · by_cases hx : x ∈ latitudeTube t (4 * R)
    · have h6 : G.toFun x = (latitudeFrame.turn none x)ᵀ * P x * latitudeFrame.turn none x :=
        if_pos hx
      rw [h6, h1 (h4 hx)]
      exact abs_transpose_mul_mul_sub_le (latitudeFrame.turn_mem none x)
        (h R hR t ht' _ hx.2) i j
    · rw [h5 hx, sub_self, abs_zero]
      exact hη.le

variable {G : latitudeFrame.Stretch}

/-- **The volume does not change.** -/
theorem IsFrozen.det_eq_one (hG : IsFrozen t R G) (ht : t ∈ Ioo 0 1) (hR : R < 1 / 32)
    (x : ProjectivePlane) : (G.toFun x).det = 1 := by
  by_cases hx : x ∈ latitudeTube t (4 * R)
  · rw [← G.det_turned none, hG.turned_eq hx, det_frozenMatrix (Ioo_subset_Icc_self ht)
      (hx.2.trans_lt (by linarith))]
  · rw [hG.eq_one hx, Matrix.det_one]

/-- **The flat tube.** -/
theorem IsFrozen.exists_flatTube (hG : IsFrozen t R G) (ht : t ∈ Ioo 0 1) (hR : R < 1 / 32) :
    ∃ U : FlatTube (latitudeFrame.stretch G) Real.pi √(latitudeScale t) (-1) (2 * R),
      U.gauge = (none : latitudeCover.Index) ∧ U.map = latitudeMap t := by
  have h {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tubeDomain (-1) (2 * R)) : ‖v.2‖ < 1 / 8 :=
    hv.2.trans (by linarith)
  refine ⟨⟨none, latitudeMap t, (contMDiffOn_latitudeMap ht).mono fun v hv => h hv,
    fun {v} hv => latitudeMap_mem_source ht (h hv) v.1,
    fun hv hw => latitudeMap_eq_iff ht (h hv) (h hw), fun {v} i hv => ?_⟩, rfl, rfl⟩
  have h1 := latitudeMap_mem_source ht (h hv) v.1
  have h2 : latitudeCoord t (latitudeMap t v) = v.2 := latitudeCoord_latitudeMap ht (h hv) v.1
  have h3 := hG.turned_eq (x := latitudeMap t v)
    ⟨h1, (congrArg norm h2).trans_le (by linarith [hv.2, norm_nonneg v.2])⟩
  rw [h2, frozenMatrix_eq_latitudeMatrix t hv.2.le] at h3
  refine (mfderiv_latitudeMap ht (h hv) v.1 i).trans (congrArg _ ?_)
  rw [← h3]
  exact (G.gaugeFrame_stretch none i ⟨latitudeMap t v, h1⟩).symm

/-- **The standard connection is anti-self-dual** for the new metric, too. -/
theorem IsFrozen.selfDualCurvature_zero (hG : IsFrozen t R G) (ht : t ∈ Ioo 0 1) (hR : R < 1 / 32)
    (i : Fin 3) (x : ProjectivePlane) :
    (latitudeBundle.stretch G).selfDualCurvature 0 i x = 0 := by
  have h1 := ProjectiveCover.isKaehler_line latitudeCover (by simp)
  obtain ⟨k, hk, hk'⟩ : ∃ k, x ∈ latitudeFrame.source k ∧ G.turned k x *
      kaehlerMatrix.map (Int.cast : ℤ → ℝ) * (G.turned k x)ᵀ =
        kaehlerMatrix.map (Int.cast : ℤ → ℝ) := by
    by_cases hx : x ∈ latitudeTube t (4 * R)
    · refine ⟨none, hx.1, ?_⟩
      rw [hG.turned_eq hx]
      exact frozenMatrix_mul_mul_transpose (Ioo_subset_Icc_self ht)
        (hx.2.trans_lt (by linarith)) R
    · obtain ⟨k, hk⟩ := latitudeFrame.exists_mem_source x
      refine ⟨k, hk, ?_⟩
      have h2 : G.turned k x = 1 := by
        rw [MetricFrame.Stretch.turned, hG.eq_one hx, mul_one, latitudeFrame.turn_mul_transpose]
      rw [h2, one_mul, Matrix.transpose_one, mul_one]
  rw [QuaternionBundle.selfDualCurvature]
  simp only [h1.curvature_stretch_zero hk hk']
  exact h1.selfDualCurvature_zero i x

end FurtherProofs.InstantonKnot
