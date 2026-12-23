/-
The volume of the torus ends of a framed four-manifold.
-/
import Canon.Lemmas.Manifold.CoordinateMapIntegral
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.End

/-!
# The volume of torus ends

On an end `T³ × (0, ∞)` the volume of the frame is the product measure, times the volume of the
torus.  So the volume of the part of the manifold up to the time `R` grows linearly with `R`.

## Main definitions

* `FurtherProofs.PropertyP.TorusEnd.region`: the part of the manifold which the end covers.
* `FurtherProofs.PropertyP.endCube`: the unit cube at positive times.

## Main results

* `FurtherProofs.PropertyP.TorusEnd.smul_map_restrict`: the measure on an end.
* `FurtherProofs.PropertyP.TorusEnd.setIntegral_region`: integrals over an end.
* `FurtherProofs.PropertyP.IsEndSystem.exists_frameVolume_le`: linear growth.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The unit cube at positive times. -/
def endCube : Set (ℝ × (Fin 3 → ℝ)) := Ioi 0 ×ˢ univ.pi fun _ => Ico 0 1

/-- It is measurable. -/
theorem measurableSet_endCube : MeasurableSet endCube :=
  measurableSet_Ioi.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]

namespace TorusEnd

variable (Φ : TorusEnd e G)

/-- The part of the manifold which the end covers. -/
def region : Set M := Φ.toFun '' {p | 0 < p.1}

/-- The unit cube covers the end. -/
theorem image_endCube : Φ.toFun '' endCube = Φ.region := by
  refine Subset.antisymm (image_mono fun p hp => hp.1) ?_
  rintro _ ⟨⟨t, x⟩, ht, rfl⟩
  exact ⟨(t, fun i => Int.fract (x i)), ⟨ht, fun i _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩,
    (Φ.toFun_eq_iff t t _ _ ht ht).2 ⟨rfl, fun i => -⌊x i⌋, fun i => by
      rw [← Int.self_sub_floor]
      push_cast
      ring⟩⟩

/-- The unit cube covers the end once. -/
theorem injOn_endCube : InjOn Φ.toFun endCube := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩ ⟨t', y⟩ ⟨ht', hy⟩ h
  obtain ⟨rfl, n, hn⟩ := (Φ.toFun_eq_iff t t' x y ht ht').1 h
  refine Prod.ext rfl (funext fun i => ?_)
  have h1 := hx i (mem_univ i)
  have h2 := hy i (mem_univ i)
  have h3 := hn i
  have h4 : n i = 0 := by
    have h5 : (n i : ℝ) < 1 := by linarith [h1.2, h2.1]
    have h6 : (-1 : ℝ) < n i := by linarith [h1.1, h2.2]
    have h7 : n i < 1 := by exact_mod_cast h5
    have h8 : -1 < n i := by exact_mod_cast h6
    omega
  show x i = y i
  rw [h3, h4, Int.cast_zero, add_zero]

variable [IsManifold I ∞ M]

/-- The turn of the frame at a point of the torus does not depend on its coordinates. -/
theorem turn_eq (he : IsLocalFrameOn I E ∞ e univ) {t t' : ℝ} {x y : Fin 3 → ℝ} (ht : 0 < t)
    (ht' : 0 < t') (h : Φ.toFun (t, x) = Φ.toFun (t', y)) : Φ.turn x = Φ.turn y := by
  obtain ⟨rfl, n, hn⟩ := (Φ.toFun_eq_iff t t' x y ht ht').1 h
  obtain rfl : x = y + fun i => (n i : ℝ) := funext hn
  have hd (p : ℝ × (Fin 3 → ℝ)) (hp : 0 < p.1) :
      MDifferentiableAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ.toFun p :=
    (Φ.contMDiffOn_toFun.contMDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
      hp)).mdifferentiableAt (by simp)
  have h1 : (fun p => Φ.toFun (p + (0, fun i => (n i : ℝ)))) =ᶠ[𝓝 (t, y)] Φ.toFun := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show 0 < (t, y).1 from ht)] with p hp
    exact (Φ.toFun_eq_iff _ _ _ _ (by simpa using hp) hp).2 ⟨by simp, n, fun i => rfl⟩
  have h2 := h1.mfderiv_eq (I := 𝓘(ℝ, ℝ × (Fin 3 → ℝ))) (I' := I)
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ))
      (fun p : ℝ × (Fin 3 → ℝ) => p + (0, fun i => (n i : ℝ))) (t, y)
      (ContinuousLinearMap.id ℝ (ℝ × (Fin 3 → ℝ))) :=
    ((hasFDerivAt_id (t, y)).add_const _).hasMFDerivAt
  have h4 := (HasMFDerivAt.comp (t, y) (g := Φ.toFun) (hd _ (by simpa using ht)).hasMFDerivAt
    h3).mfderiv
  have h5 : (t, y) + ((0, fun i => (n i : ℝ)) : ℝ × (Fin 3 → ℝ)) = (t, y + fun i => (n i : ℝ)) := by
    simp
  have h6 (i : Fin 4) : (mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ.toFun (t, y + fun i => (n i : ℝ))
      (endBasis i) : E) = mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ.toFun (t, y) (endBasis i) := by
    have h7 := congrArg (fun L : ℝ × (Fin 3 → ℝ) →L[ℝ] E => L (endBasis i)) (h4.symm.trans h2)
    rw [← h5]
    exact h7
  have h7 (i : Fin 4) : ∑ j, (Φ.turn (y + fun i => (n i : ℝ)) i j - Φ.turn y i j) •
      e j (Φ.toFun (t, y)) = 0 := by
    have h8 := h6 i
    rw [Φ.mfderiv_toFun _ _ _ ht, Φ.mfderiv_toFun _ _ _ ht] at h8
    have h9 : (Fin.cons 1 Φ.length : Fin 4 → ℝ) i ≠ 0 := by
      refine Fin.cases one_ne_zero (fun i => (Φ.length_pos i).ne') i
    have h10 : (∑ j, Φ.turn (y + fun i => (n i : ℝ)) i j • e j (Φ.toFun (t, y)) : E) =
        ∑ j, Φ.turn y i j • e j (Φ.toFun (t, y)) := by
      refine smul_right_injective E h9 (Eq.trans ?_ h8)
      exact congrArg (fun m => ((Fin.cons 1 Φ.length : Fin 4 → ℝ) i •
        ∑ j, Φ.turn (y + fun i => (n i : ℝ)) i j • e j m : E)) h.symm
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h10
  ext i j
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ _)) _ (h7 i)
    j)

/-- The turn of the frame is a function on the manifold. -/
theorem exists_turn (he : IsLocalFrameOn I E ∞ e univ) : ∃ A : M → Matrix (Fin 4) (Fin 4) ℝ,
    (∀ x, A x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) ∧
      ∀ t x, 0 < t → A (Φ.toFun (t, x)) = Φ.turn x := by
  classical
  refine ⟨fun m => if h : ∃ p : ℝ × (Fin 3 → ℝ), 0 < p.1 ∧ Φ.toFun p = m then Φ.turn h.choose.2
    else 1, fun m => ?_, fun t x ht => ?_⟩
  · dsimp only
    split_ifs
    exacts [Φ.turn_mem _, one_mem _]
  · have h : ∃ p : ℝ × (Fin 3 → ℝ), 0 < p.1 ∧ Φ.toFun p = Φ.toFun (t, x) := ⟨(t, x), ht, rfl⟩
    dsimp only
    rw [dif_pos h]
    exact Φ.turn_eq he h.choose_spec.1 ht h.choose_spec.2

/-- Coordinates of unit speed on the end. -/
private def unitCoord : (Fin 4 → ℝ) →L[ℝ] ℝ × (Fin 3 → ℝ) :=
  (ContinuousLinearMap.proj 0).prod
    (ContinuousLinearMap.pi fun i => (Φ.length i)⁻¹ • ContinuousLinearMap.proj i.succ)

omit [IsManifold I ∞ M] in
/-- Their coordinate fields. -/
private theorem unitCoord_single (i : Fin 4) : Φ.unitCoord (Pi.single i 1) =
    ((Fin.cons 1 Φ.length : Fin 4 → ℝ) i)⁻¹ • endBasis i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Prod.ext ?_ (funext fun j => ?_) <;> simp [unitCoord, endBasis]
  · refine Prod.ext ?_ (funext fun j => ?_)
    · simp [unitCoord, endBasis]
    · by_cases h : j = i
      · subst h
        simp [unitCoord, endBasis]
      · simp [unitCoord, endBasis, h]

omit [IsManifold I ∞ M] in
/-- They reach every point. -/
private theorem surjective_unitCoord : Function.Surjective Φ.unitCoord := fun p =>
  ⟨Fin.cons p.1 fun i => Φ.length i * p.2 i, by
    refine Prod.ext ?_ (funext fun j => ?_) <;> simp [unitCoord, (Φ.length_pos _).ne']⟩

omit [IsManifold I ∞ M] in
/-- They reach every point once. -/
private theorem injective_unitCoord : Function.Injective Φ.unitCoord := fun y z h => by
  refine funext fun i => Fin.cases (congrArg Prod.fst h) (fun i => ?_) i
  exact mul_left_cancel₀ (inv_ne_zero (Φ.length_pos i).ne') (congrFun (congrArg Prod.snd h) i)

omit [IsManifold I ∞ M] in
/-- The coordinates of unit speed change the volume by the volume of the torus. -/
private theorem map_unitCoord :
    volume.map Φ.unitCoord = ENNReal.ofReal (∏ i, Φ.length i) • volume := by
  have hp : 0 < ∏ i, Φ.length i := Finset.prod_pos fun i _ => Φ.length_pos i
  have h1 : (volume : Measure (Fin 3 → ℝ)).map (fun x i => (Φ.length i)⁻¹ * x i) =
      ENNReal.ofReal (∏ i, Φ.length i) • volume := by
    have hd : (Matrix.diagonal fun i => (Φ.length i)⁻¹).det = (∏ i, Φ.length i)⁻¹ := by
      rw [Matrix.det_diagonal, Finset.prod_inv_distrib]
    have h := Real.smul_map_diagonal_volume_pi (D := fun i => (Φ.length i)⁻¹)
      (by rw [hd]; exact (inv_pos.2 hp).ne')
    rw [hd, abs_of_pos (inv_pos.2 hp)] at h
    have e : (fun (x : Fin 3 → ℝ) i => (Φ.length i)⁻¹ * x i) =
        Matrix.toLin' (Matrix.diagonal fun i => (Φ.length i)⁻¹) := by
      funext x
      ext i
      simp [Matrix.mulVec_diagonal]
    rw [e]
    conv_rhs => rw [← h]
    rw [smul_smul, ← ENNReal.ofReal_mul hp.le, mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one, one_smul]
  have h2 : ⇑Φ.unitCoord = Prod.map id (fun x i => (Φ.length i)⁻¹ * x i) ∘
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 := by
    funext y
    refine Prod.ext ?_ (funext fun j => ?_)
    · simp [unitCoord]
    · simp [unitCoord, Fin.tail]
  rw [h2, ← Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _),
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).map_eq, Measure.volume_eq_prod,
    ← Measure.map_prod_map _ _ measurable_id (by fun_prop), h1,
    Measure.map_id, Measure.prod_smul_right]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] in
/-- The coordinates are measurable. -/
theorem aemeasurable_toFun : AEMeasurable Φ.toFun (volume.restrict endCube) :=
  (Φ.contMDiffOn_toFun.continuousOn.mono fun _ hp => hp.1).aemeasurable measurableSet_endCube

/-- **The volume of an end**: the volume of the torus times the product measure. -/
theorem smul_map_restrict (he : IsLocalFrameOn I E ∞ e univ) :
    ENNReal.ofReal (∏ i, Φ.length i) • (volume.restrict endCube).map Φ.toFun =
      (frameVolume e).restrict Φ.region := by
  obtain ⟨A, hA, hAt⟩ := Φ.exists_turn he
  have hκ : Measurable Φ.unitCoord := Φ.unitCoord.continuous.measurable
  have hO : IsOpen {y : Fin 4 → ℝ | 0 < y 0} := isOpen_lt continuous_const (continuous_apply 0)
  have hd (p : ℝ × (Fin 3 → ℝ)) (hp : 0 < p.1) :
      MDifferentiableAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ.toFun p :=
    (Φ.contMDiffOn_toFun.contMDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
      hp)).mdifferentiableAt (by simp)
  have hκd (y : Fin 4 → ℝ) : HasMFDerivAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) Φ.unitCoord y
      Φ.unitCoord := Φ.unitCoord.hasFDerivAt.hasMFDerivAt
  have hcomp (y : Fin 4 → ℝ) (hy : 0 < y 0) :
      HasMFDerivAt 𝓘(ℝ, Fin 4 → ℝ) I (Φ.toFun ∘ Φ.unitCoord) y
        ((mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ.toFun (Φ.unitCoord y)).comp Φ.unitCoord) :=
    HasMFDerivAt.comp y (hd _ hy).hasMFDerivAt (hκd y)
  have hfields (y : Fin 4 → ℝ) (hy : 0 < y 0) (i : Fin 4) :
      mfderiv 𝓘(ℝ, Fin 4 → ℝ) I (Φ.toFun ∘ Φ.unitCoord) y (Pi.single i 1) =
        ∑ j, A ((Φ.toFun ∘ Φ.unitCoord) y) i j • e j ((Φ.toFun ∘ Φ.unitCoord) y) := by
    have h9 : (Fin.cons 1 Φ.length : Fin 4 → ℝ) i ≠ 0 := by
      refine Fin.cases one_ne_zero (fun i => (Φ.length_pos i).ne') i
    rw [(hcomp y hy).mfderiv]
    have h10 := congrArg (fun v => mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ.toFun (Φ.unitCoord y) v)
      (Φ.unitCoord_single i)
    have hs (L : ℝ × (Fin 3 → ℝ) →L[ℝ] E) (c : ℝ) (v : ℝ × (Fin 3 → ℝ)) : L (c • v) = c • L v :=
      L.map_smul c v
    refine h10.trans ((hs _ _ _).trans ?_)
    have h11 := Φ.mfderiv_toFun (Φ.unitCoord y).1 (Φ.unitCoord y).2 i hy
    refine (congrArg (fun v : E => ((Fin.cons 1 Φ.length : Fin 4 → ℝ) i)⁻¹ • v) h11).trans ?_
    refine (inv_smul_smul₀ h9 _).trans (Finset.sum_congr rfl fun j _ => ?_)
    exact congrArg (fun B : Matrix (Fin 4) (Fin 4) ℝ => B i j • e j (Φ.toFun (Φ.unitCoord y)))
      (hAt (Φ.unitCoord y).1 (Φ.unitCoord y).2 hy).symm
  have hinj : InjOn (Φ.toFun ∘ Φ.unitCoord) (Φ.unitCoord ⁻¹' endCube) := fun y hy z hz h =>
    Φ.injective_unitCoord (Φ.injOn_endCube hy hz h)
  have h := (map_restrict_eq_frameVolume he hO (Φ := Φ.toFun ∘ Φ.unitCoord)
    (fun y hy => (hcomp y hy).mdifferentiableAt) (A := A)
    (fun x => by rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (hA x)).2, abs_one])
    hfields (hκ measurableSet_endCube) (fun y hy => hy.1) hinj).2
  rw [image_comp, image_preimage_eq _ Φ.surjective_unitCoord, Φ.image_endCube] at h
  have h1 : (volume.restrict (Φ.unitCoord ⁻¹' endCube)).map Φ.unitCoord =
      ENNReal.ofReal (∏ i, Φ.length i) • volume.restrict endCube := by
    rw [← Measure.restrict_map hκ measurableSet_endCube, Φ.map_unitCoord, Measure.restrict_smul]
  rw [← h, ← AEMeasurable.map_map_of_aemeasurable _ hκ.aemeasurable, h1, Measure.map_smul]
  rw [h1]
  exact Φ.aemeasurable_toFun.smul_measure _

/-- Functions on an end are measurable if they are measurable in the coordinates. -/
private theorem aestronglyMeasurable_map (he : IsLocalFrameOn I E ∞ e univ) {V : Type*}
    [TopologicalSpace V] {f : M → V}
    (hf : AEStronglyMeasurable f ((frameVolume e).restrict Φ.region)) :
    AEStronglyMeasurable f ((volume.restrict endCube).map Φ.toFun) := by
  rw [← Φ.smul_map_restrict he] at hf
  exact hf.mono_ac (Measure.absolutelyContinuous_smul
    (ENNReal.ofReal_pos.2 (Finset.prod_pos fun i _ => Φ.length_pos i)).ne')

/-- **Integrals over an end** are integrals over the unit cube at positive times. -/
theorem setIntegral_region (he : IsLocalFrameOn I E ∞ e univ) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : M → V}
    (hf : AEStronglyMeasurable f ((frameVolume e).restrict Φ.region)) :
    ∫ x in Φ.region, f x ∂frameVolume e =
      (∏ i, Φ.length i) • ∫ p in endCube, f (Φ.toFun p) := by
  rw [← Φ.smul_map_restrict he, integral_smul_measure,
    integral_map Φ.aemeasurable_toFun (Φ.aestronglyMeasurable_map he hf),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => (Φ.length_pos i).le)]

/-- A function is integrable on an end if it is so on the unit cube at positive times. -/
theorem integrableOn_region_iff (he : IsLocalFrameOn I E ∞ e univ) {V : Type*}
    [NormedAddCommGroup V] {f : M → V}
    (hf : AEStronglyMeasurable f ((frameVolume e).restrict Φ.region)) :
    IntegrableOn f Φ.region (frameVolume e) ↔ IntegrableOn (fun p => f (Φ.toFun p)) endCube := by
  rw [IntegrableOn, ← Φ.smul_map_restrict he, integrable_smul_measure
    (ENNReal.ofReal_pos.2 (Finset.prod_pos fun i _ => Φ.length_pos i)).ne' ENNReal.ofReal_ne_top,
    integrable_map_measure (Φ.aestronglyMeasurable_map he hf) Φ.aemeasurable_toFun]
  rfl

end TorusEnd

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G}

/-- The volume of an end up to a time. -/
theorem IsTorusTime.frameVolume_inter_region (h : IsTorusTime τ Φ)
    (he : IsLocalFrameOn I E ∞ e univ) (k : κ) (R : ℝ) :
    frameVolume e ({x | τ x ≤ R} ∩ (Φ k).region) =
      ENNReal.ofReal (∏ i, (Φ k).length i) * ENNReal.ofReal R := by
  have hR : MeasurableSet {x | τ x ≤ R} :=
    (isClosed_le h.contMDiff.continuous continuous_const).measurableSet
  have hs : (Φ k).toFun ⁻¹' {x | τ x ≤ R} ∩ endCube = Ioc 0 R ×ˢ univ.pi fun _ => Ico 0 1 := by
    ext ⟨t, x⟩
    refine ⟨fun hp => ⟨⟨hp.2.1, ?_⟩, hp.2.2⟩, fun hp => ⟨?_, hp.1.1, hp.2⟩⟩
    · rw [← h.height k t x hp.2.1]
      exact hp.1
    · exact (h.height k t x hp.1.1).trans_le hp.1.2
  rw [← Measure.restrict_apply hR, ← (Φ k).smul_map_restrict he, Measure.smul_apply,
    Measure.map_apply_of_aemeasurable (Φ k).aemeasurable_toFun hR,
    Measure.restrict_apply' measurableSet_endCube, hs, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioc, volume_pi_pi]
  simp

/-- **Linear growth**: the volume up to a time `R` is at most a multiple of `R`. -/
theorem IsEndSystem.exists_frameVolume_le [Finite κ] (h : IsEndSystem τ Φ)
    (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ C : ℝ≥0, ∀ R : ℝ≥0, 1 ≤ R → frameVolume e {x | τ x ≤ R} ≤ C * R := by
  cases nonempty_fintype κ
  have := isLocallyFiniteMeasure_frameVolume he
  have h0 : frameVolume e {x | τ x ≤ 0} ≠ ⊤ := (h.isCompact_le 0).measure_lt_top.ne
  refine ⟨(frameVolume e {x | τ x ≤ 0}).toNNReal + ∑ k, (∏ i, (Φ k).length i).toNNReal,
    fun R hR => ?_⟩
  have h1 : {x | τ x ≤ R} ⊆ {x | τ x ≤ 0} ∪ ⋃ k, {x | τ x ≤ R} ∩ (Φ k).region := fun x hx => by
    rcases le_or_gt (τ x) 0 with h2 | h2
    · exact Or.inl h2
    · obtain ⟨k, y, hy⟩ := h.exists_eq x h2
      exact Or.inr (mem_iUnion.2 ⟨k, hx, (τ x, y), h2, hy⟩)
  calc frameVolume e {x | τ x ≤ R}
      ≤ frameVolume e {x | τ x ≤ 0} + ∑ k, frameVolume e ({x | τ x ≤ R} ∩ (Φ k).region) :=
        (measure_mono h1).trans ((measure_union_le _ _).trans (by
          gcongr
          exact measure_iUnion_fintype_le _ _))
    _ = frameVolume e {x | τ x ≤ 0} + (∑ k, (∏ i, (Φ k).length i).toNNReal : ℝ≥0) * R := by
        simp only [h.frameVolume_inter_region he, ENNReal.ofReal_coe_nnreal, ← Finset.sum_mul]
        push_cast
        rfl
    _ ≤ frameVolume e {x | τ x ≤ 0} * R + (∑ k, (∏ i, (Φ k).length i).toNNReal : ℝ≥0) * R := by
        gcongr
        exact le_mul_of_one_le_right' (by exact_mod_cast hR)
    _ = _ := by
        rw [ENNReal.coe_add, ENNReal.coe_toNNReal h0, add_mul]

end FurtherProofs.PropertyP
