/-
The volume of a flat tube.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.VolumeInCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.ProductVolume

/-!
# The volume of a flat tube

The coordinates of a flat tube of the scale `c` multiply volumes by `c ^ 4`, and one period of the
first coordinate covers the tube once.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.map_nhds`: the coordinates are open.
* `FurtherProofs.InstantonKnot.FlatTube.isCompact_shell`: the shells are compact.
* `FurtherProofs.InstantonKnot.FlatTube.setLIntegral_slices`: integrals over a part of the tube.
-/

open scoped Manifold ContDiff ENNReal Pointwise Topology
open Function Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The basis which the coordinates of a tube of the scale `c` carry to a gauge. -/
theorem exists_basis_tubeVec {c : ℝ} (hc : 0 < c) :
    ∃ b : Basis (Fin 4) ℝ (ℝ × EuclideanSpace ℝ (Fin 3)), (∀ i, b i = c⁻¹ • tubeVec i) ∧
      (volume (parallelepiped b))⁻¹ = ENNReal.ofReal (c ^ 4) := by
  let b₁ := OrthonormalBasis.singleton (Fin 1) ℝ
  let b₃ := EuclideanSpace.basisFun (Fin 3) ℝ
  have h1 : tubeVec = Fin.append (fun i => (b₁ i, 0)) fun j => (0, b₃ j) := by
    rw [Fin.append_left_eq_cons]
    simp [tubeVec, b₁, b₃]
  have h2 : volume (parallelepiped tubeVec) = 1 := by
    rw [h1, parallelepiped_append, Measure.volume_eq_prod, Measure.prod_prod]
    exact (congrArg₂ (· * ·) b₁.volume_parallelepiped b₃.volume_parallelepiped).trans (one_mul 1)
  let B : Basis (Fin 4) ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) :=
    (b₁.toBasis.prod b₃.toBasis).reindex finSumFinEquiv
  have hB : ⇑B = tubeVec := by
    rw [h1]
    refine funext fun i => ?_
    obtain ⟨i | j, rfl⟩ := (finSumFinEquiv (m := 1) (n := 3)).surjective i
    · exact Eq.trans (by simp [B]) (Fin.append_left _ _ i).symm
    · exact Eq.trans (by simp [B]) (Fin.append_right _ _ j).symm
  have hb (i : Fin 4) : B.unitsSMul (fun _ => (Units.mk0 c hc.ne')⁻¹) i = c⁻¹ • tubeVec i := by
    rw [B.unitsSMul_apply, hB]
    rfl
  refine ⟨_, hb, ?_⟩
  have h3 : parallelepiped (B.unitsSMul fun _ => (Units.mk0 c hc.ne')⁻¹) =
      c⁻¹ • parallelepiped tubeVec := by
    rw [funext hb]
    exact (image_parallelepiped (c⁻¹ • LinearMap.id) tubeVec).symm
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 3))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have h4 : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp [finrank_eq_card_basis B]
  rw [h3, Measure.addHaar_smul, h2, h4, mul_one, abs_of_nonneg (by positivity),
    ← ENNReal.ofReal_inv_of_pos (by positivity), inv_pow, inv_inv]

namespace FlatTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {ℓ c σ ρ R : ℝ}
  (U : FlatTube T ℓ c σ ρ) {v : ℝ × EuclideanSpace ℝ (Fin 3)}

theorem contMDiffAt_map (hv : v ∈ tubeDomain σ ρ) :
    ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I ∞ U.map v :=
  U.contMDiffOn_map.contMDiffAt ((isOpen_tubeDomain σ ρ).mem_nhds hv)

/-- The place of a point in its slice. -/
theorem coord_map_snd (hv : v ∈ tubeDomain σ ρ) : (U.coord (U.map v)).2 = v.2 := by
  have h := mem_image_of_mem U.map hv
  exact ((U.map_eq_iff (invFunOn_mem h) hv).1 (invFunOn_eq h)).1

theorem surjective_mfderiv_map (hc : c ≠ 0) (hv : v ∈ tubeDomain σ ρ) :
    Surjective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I U.map v) := by
  set A := mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I U.map v
  have h : LinearMap.range A.toLinearMap = ⊤ := by
    refine top_le_iff.1 (((T.isLocalFrameOn_gauge U.gauge).generating (U.map_mem hv)).trans
      (Submodule.span_le.2 ?_))
    rintro _ ⟨i, rfl⟩
    refine ⟨c⁻¹ • tubeVec i, (map_smul A _ _).trans ?_⟩
    rw [U.mfderiv_map i hv, inv_smul_smul₀ hc]
  exact LinearMap.range_eq_top.1 h

/-- The coordinates are open. -/
theorem map_nhds [CompleteSpace E] (hc : c ≠ 0) (hv : v ∈ tubeDomain σ ρ) :
    Filter.map U.map (𝓝 v) = 𝓝 (U.map v) := by
  set x := U.map v
  have h1 : ContDiffAt ℝ ∞ (extChartAt I x ∘ U.map) v :=
    ((contMDiffAt_extChartAt (n := ∞)).comp v (U.contMDiffAt_map hv)).contDiffAt
  have h2 := (h1.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj ?_
  · refine le_antisymm (U.contMDiffAt_map hv).continuousAt ?_
    calc 𝓝 x = Filter.map (extChartAt I x).symm (𝓝[range I] extChartAt I x x) :=
          (map_extChartAt_symm_nhdsWithin_range x).symm
      _ ≤ Filter.map (extChartAt I x).symm (𝓝 (extChartAt I x x)) :=
          Filter.map_mono nhdsWithin_le_nhds
      _ = Filter.map ((extChartAt I x).symm ∘ extChartAt I x ∘ U.map) (𝓝 v) := by
          rw [← Filter.map_map, h2]
          rfl
      _ = Filter.map U.map (𝓝 v) := Filter.map_congr ?_
    filter_upwards [(U.contMDiffAt_map hv).continuousAt (extChartAt_source_mem_nhds (I := I) x)]
      with w hw
    exact (extChartAt I x).left_inv hw
  · rw [← mfderiv_eq_fderiv, mfderiv_comp v (mdifferentiableAt_extChartAt (mem_chart_source H x))
      ((U.contMDiffAt_map hv).mdifferentiableAt (by simp))]
    obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source x)
    rw [← hL]
    exact LinearMap.range_eq_top.2 (L.surjective.comp (U.surjective_mfderiv_map hc hv))

/-- The place of a point in its slice depends continuously on the point. -/
theorem continuousAt_coord_snd [CompleteSpace E] (hc : c ≠ 0) (hv : v ∈ tubeDomain σ ρ) :
    ContinuousAt (fun x => (U.coord x).2) (U.map v) := by
  rw [ContinuousAt, ← U.map_nhds hc hv, Filter.tendsto_map'_iff, U.coord_map_snd hv]
  refine (continuousAt_snd (p := v)).tendsto.congr' ?_
  filter_upwards [(isOpen_tubeDomain σ ρ).mem_nhds hv] with w hw
  exact (U.coord_map_snd hw).symm

variable {S : Set (EuclideanSpace ℝ (Fin 3))}

/-- The first coordinate may be taken in one period. -/
theorem image_slices (hℓ : 0 < ℓ) (hS : ∀ y ∈ S, σ < ‖y‖ ∧ ‖y‖ < ρ) :
    U.map '' {v | v.2 ∈ S} = U.map '' (Ico 0 ℓ ×ˢ S) := by
  refine subset_antisymm ?_ (image_mono fun v hv => hv.2)
  rintro _ ⟨v, hv, rfl⟩
  have hw := toIcoMod_mem_Ico hℓ 0 v.1
  rw [zero_add] at hw
  refine ⟨(toIcoMod hℓ 0 v.1, v.2), ⟨hw, hv⟩, (U.map_eq_iff (v := (toIcoMod hℓ 0 v.1, v.2))
    (hS _ hv) (hS _ hv)).2 ⟨rfl, toIcoDiv hℓ 0 v.1, ?_⟩⟩
  have h := toIcoMod_add_toIcoDiv_zsmul hℓ 0 v.1
  rw [zsmul_eq_mul] at h
  exact h.symm

theorem injOn_slices (hℓ : 0 < ℓ) (hS : ∀ y ∈ S, σ < ‖y‖ ∧ ‖y‖ < ρ) :
    InjOn U.map (Ico 0 ℓ ×ˢ S) := by
  intro v hv w hw h
  obtain ⟨h2, n, hn⟩ := (U.map_eq_iff (hS _ hv.2) (hS _ hw.2)).1 h
  have h3 : n = 0 := by
    have h4 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith [hv.1.1, hw.1.2]) hℓ.le
    have h5 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right (by linarith [hv.1.2, hw.1.1]) hℓ.le
    norm_cast at h4 h5
    omega
  rw [h3, Int.cast_zero, zero_mul, add_zero] at hn
  exact Prod.ext hn.symm h2

/-- The shell is compact. -/
theorem isCompact_shell (hℓ : 0 < ℓ) (hσ : σ < R / 2) (hR : R < ρ) : IsCompact (U.shell R) := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {y | R / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ R}
  have hS (y) (hy : y ∈ S) : σ < ‖y‖ ∧ ‖y‖ < ρ := ⟨hσ.trans_le hy.1, hy.2.trans_lt hR⟩
  have hc : IsCompact S := (isCompact_closedBall 0 R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun y hy => by simpa using hy.2
  have h : U.shell R = U.map '' (Icc 0 ℓ ×ˢ S) := subset_antisymm
    ((U.image_slices hℓ hS).subset.trans (image_mono (prod_mono_left Ico_subset_Icc_self)))
    (image_mono fun v hv => hv.2)
  rw [h]
  exact (isCompact_Icc.prod hc).image_of_continuousOn
    (U.contMDiffOn_map.continuousOn.mono fun v hv => hS _ hv.2)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M]
  [BorelSpace M]

/-- **The integral over a part of the tube** which consists of whole circles. -/
theorem setLIntegral_slices (hℓ : 0 < ℓ) (hc : 0 < c) (hS : MeasurableSet S)
    (hSσ : ∀ y ∈ S, σ < ‖y‖ ∧ ‖y‖ < ρ) (g : M → ℝ≥0∞) :
    ∫⁻ x in U.map '' {v | v.2 ∈ S}, g x ∂T.volume =
      ENNReal.ofReal (c ^ 4) * ∫⁻ v in Ico 0 ℓ ×ˢ S, g (U.map v) := by
  obtain ⟨b, hb, hvol⟩ := exists_basis_tubeVec hc
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 3))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  rw [U.image_slices hℓ hSσ, T.setLIntegral_image volume b (measurableSet_Ico.prod hS)
    (U.injOn_slices hℓ hSσ) (fun v hv => U.map_mem (hSσ _ hv.2))
    (fun v hv => (U.contMDiffAt_map (hSσ _ hv.2)).mdifferentiableAt (by simp)) ?_, hvol]
  intro v hv i
  rw [hb]
  refine (map_smul (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I U.map v) _ _).trans ?_
  rw [U.mfderiv_map i (hSσ _ hv.2), inv_smul_smul₀ hc.ne']

/-- **The integral over the shell.** -/
theorem setLIntegral_shell (hℓ : 0 < ℓ) (hc : 0 < c) (hσ : σ < R / 2) (hR : R < ρ)
    (g : M → ℝ≥0∞) : ∫⁻ x in U.shell R, g x ∂T.volume = ENNReal.ofReal (c ^ 4) *
      ∫⁻ v in {v | v.1 ∈ Ico 0 ℓ ∧ R / 2 ≤ ‖v.2‖ ∧ ‖v.2‖ ≤ R}, g (U.map v) :=
  U.setLIntegral_slices (S := {y | R / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ R}) hℓ hc
    ((measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const))
    (fun _ hy => ⟨hσ.trans_le hy.1, hy.2.trans_lt hR⟩) g

end FlatTube

end FurtherProofs.InstantonKnot
