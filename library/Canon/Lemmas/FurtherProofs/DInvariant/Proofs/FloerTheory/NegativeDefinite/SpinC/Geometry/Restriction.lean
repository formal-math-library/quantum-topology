import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.Homotopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.EndClass

/-!
# The ends of a glued structure

On an end `Y` of a trace, framed so that the field `T` has negative height, the structure
`J` with `J T = v` has as positive normals the fields of `Y` that agree with `v` modulo `T`: the
image of such a field by `J` is `-T - c v`, of height `-(1 + c²)` times that of `T`.  So a glued
structure restricts to the classes of the two maps it is glued from.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.OrbitReading.restrictsTo_pairOfFields`:
  the criterion.
*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.restrictsTo_gluedFields_lower`,
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.restrictsTo_gluedFields_upper`:
  the two ends. -/

open Module Set Filter Bundle FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open _root_.FloerTheory.NegativeDefinite.SpinC

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {g : Metric4 X}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {j : Y → X}
  {e : ∀ y : Y, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
  {A : ∀ y : Y, LoopSurgery.TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (j y)}

/-- The field on an end of a map read in its frame. -/
def frameField (e : ∀ y : Y, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y)
    (κ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ) (a : Y → ℝ × ℂ) (y : Y) : TangentSpace (𝓡 3) y :=
  e y (κ.symm (a y))

/-- The field of a map without zeros is a field without zeros. -/
theorem isRelativeVectorField_frameField (hA : IsEndFrame oX oY j e A)
    (κ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ) {a : Y → ℝ × ℂ} (ha : Continuous a)
    (h0 : ∀ y, a y ≠ 0) :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) (frameField e κ a) := by
  refine ⟨hA.continuous.comp (continuous_id.prodMk (κ.symm.continuous.comp ha)),
    fun y h => h0 y ?_, fun y hy => ?_⟩
  · exact κ.symm.injective (((hA.bijective y).1 (h.trans (map_zero (e y)).symm)).trans
      (map_zero κ.symm).symm)
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
    exact hy.elim

variable {T : ∀ x : X, TangentSpace (𝓡∂ 4) x}

/-- **The normal of the structure of two fields along an end.** -/
theorem OrbitReading.restrictsTo_pairOfFields {Y' : Type} [TopologicalSpace Y']
    (R : OrbitReading X Y' T) (hA : IsEndFrame oX oY j e A) (hj : IsBoundaryPiece j)
    (κ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ) (hdom : ∀ y, j y ∈ R.domain)
    (hread : ∀ y u, R.read (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (e y (κ.symm u))) = u)
    (hT : ∀ y, ((A y).inverse (T (j y))).2 < 0) {F : IndependentFields X}
    (hF : ∀ y, F.fst (j y) = T (j y)) {a : Y → ℝ × ℂ} (ha : Continuous a) (h0 : ∀ y, a y ≠ 0)
    (hv : ∀ y, R.read (j y) (F.snd (j y)) = a y) :
    RestrictsTo oY j (pairOfFields oX g F).spinC
      (Manifold.VectorFieldClass.mk _ (isRelativeVectorField_frameField hA κ ha h0)) := by
  set S := pairOfFields oX g F
  refine ⟨hj, S, rfl, _, _, (hA.isPositiveNormal_iff (fun y w =>
    IsEndFrame.J_sq hj S y w) (fun y => (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) _
      (IsEndFrame.notMem_punctures hj S y)).2) _).2 fun y => ?_, rfl⟩
  set x := j y
  have hx : x ∉ F.points := IsEndFrame.notMem_punctures hj S y
  set w : TangentSpace (𝓡∂ 4) x := mfderiv (𝓡 3) (𝓡∂ 4) j y (e y (κ.symm (a y)))
  obtain ⟨c₁, h₁⟩ := R.exists_eq_add x (hdom y) (F.snd x)
  obtain ⟨c₂, h₂⟩ := R.exists_eq_add x (hdom y) w
  rw [hv] at h₁
  rw [hread] at h₂
  have hw : w = F.snd x - (c₁ - c₂) • T x := by rw [h₁, h₂, sub_smul]; abel
  have hsq : ∀ u, S.J x (S.J x u) = -u := IsEndFrame.J_sq hj S y
  have hJT : S.J x (T x) = F.snd x := by rw [← hF]; exact pairOfFields_J_fst hx
  have hJw : S.J x w = -T x - (c₁ - c₂) • F.snd x := by
    rw [hw, map_sub, map_smul, hJT, ← hJT, hsq]
  have hAw : ((A y).inverse w).2 = 0 := by
    rw [show w = A y (κ.symm (a y), 0) from (hA.tangent y _).symm,
      hA.reading.inverse_apply]
  have hsnd : ((A y).inverse (F.snd x)).2 = (c₁ - c₂) * ((A y).inverse (T x)).2 := by
    have h := congrArg (fun u => ((A y).inverse u).2) (eq_sub_iff_add_eq.1 hw)
    simp only [map_add, map_smul, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hAw, zero_add] at h
    exact h.symm
  show 0 < ((A y).inverse (S.J x w)).2
  rw [hJw, map_sub, map_neg, map_smul, Prod.snd_sub, Prod.snd_neg, Prod.smul_snd, smul_eq_mul,
    hsnd]
  nlinarith [hT y, mul_self_nonneg (c₁ - c₂)]

namespace TraceModel

open _root_.FloerTheory.NegativeDefinite.SpinC.TraceModel

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [T1Space M]
  {D : TraceModel X M N} {P : Finset (ℝ × M)} (F : D.JoinData (P : Set (ℝ × M)))
  (hP : ∀ q ∈ P, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q))

omit [T1Space M] in
/-- The reading of a glued field from `N`, off the centre. -/
theorem read_glue_upper {x : X} (hu : x ∈ D.upper.domain) (h : x ∈ D.lower.domain → D.phase x = 1) :
    D.upper.read x (D.glue F.lowerMap F.upperMap F.joining x) = F.upperMap (D.upper.base x) := by
  by_cases hl : x ∈ D.lower.domain
  · rw [D.read_eq x ⟨hl, hu⟩, read_glue_lower F hl, if_pos hu, h hl,
      F.joining_one _ ((D.mem_upper_iff x hl).1 hu), D.base_eq x ⟨hl, hu⟩]
  · rw [glue, mixed, if_neg hl, upperValue, if_neg hl, D.upper.read_push x hu]

/-- **A glued structure on the end `M`.** -/
theorem restrictsTo_gluedFields_lower {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {j : Y → X}
    {e : ∀ y : Y, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    {A : ∀ y : Y, LoopSurgery.TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (j y)}
    (hA : IsEndFrame oX oY j e A) (hj : IsBoundaryPiece j)
    (κ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ) {ι : C(Y, M)}
    (hdom : ∀ y, j y ∈ D.lower.domain ∧ D.lower.base (j y) = ι y ∧ D.lower.time (j y) = 0)
    (hread : ∀ y u, D.lower.read (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (e y (κ.symm u))) = u)
    (hT : ∀ y, ((A y).inverse (D.T (j y))).2 < 0) :
    RestrictsTo oY j (pairOfFields oX g (gluedFields F hP)).spinC
      (Manifold.VectorFieldClass.mk _ (isRelativeVectorField_frameField hA κ
        (F.continuous_lowerMap.comp ι.continuous) fun y => F.lowerMap_ne_zero (ι y))) := by
  refine D.lower.restrictsTo_pairOfFields hA hj κ (fun y => (hdom y).1) hread hT
    (F := gluedFields F hP) (fun _ => rfl) (a := F.lowerMap ∘ ι) (F.continuous_lowerMap.comp ι.continuous)
    (fun y => F.lowerMap_ne_zero (ι y)) fun y => ?_
  obtain ⟨hl, hb, ht⟩ := hdom y
  show D.lower.read (j y) (D.glue _ _ _ (j y)) = _
  rw [read_glue_lower F hl]
  by_cases hu : j y ∈ D.upper.domain
  · have h0 : D.phase (j y) = 0 := by simp [phase, ht]
    rw [if_pos hu, h0, F.joining_zero _ ((D.mem_upper_iff _ hl).1 hu), hb]
    rfl
  · rw [if_neg hu, hb]
    rfl

/-- **A glued structure on the end `N`.** -/
theorem restrictsTo_gluedFields_upper {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {j : Y → X}
    {e : ∀ y : Y, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    {A : ∀ y : Y, LoopSurgery.TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (j y)}
    (hA : IsEndFrame oX oY j e A) (hj : IsBoundaryPiece j)
    (κ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ) {ι : C(Y, N)}
    (hdom : ∀ y, j y ∈ D.upper.domain ∧ D.upper.base (j y) = ι y ∧ D.upper.time (j y) = 0)
    (hread : ∀ y u, D.upper.read (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (e y (κ.symm u))) = u)
    (hT : ∀ y, ((A y).inverse (D.T (j y))).2 < 0) :
    RestrictsTo oY j (pairOfFields oX g (gluedFields F hP)).spinC
      (Manifold.VectorFieldClass.mk _ (isRelativeVectorField_frameField hA κ
        (F.continuous_upperMap.comp ι.continuous) fun y => F.upperMap_ne_zero (ι y))) := by
  refine D.upper.restrictsTo_pairOfFields hA hj κ (fun y => (hdom y).1) hread hT
    (F := gluedFields F hP) (fun _ => rfl) (a := F.upperMap ∘ ι) (F.continuous_upperMap.comp ι.continuous)
    (fun y => F.upperMap_ne_zero (ι y)) fun y => ?_
  obtain ⟨hu, hb, ht⟩ := hdom y
  show D.upper.read (j y) (D.glue _ _ _ (j y)) = _
  rw [read_glue_upper F hu fun hl => ?_, hb]
  · rfl
  have h1 := D.time_add _ ⟨hl, hu⟩
  have hL := D.length_pos _ ((D.mem_upper_iff _ hl).1 hu)
  rw [ht, add_zero] at h1
  have : 3 * D.lower.time (j y) / D.length (D.lower.base (j y)) = 3 := by
    rw [h1]; field_simp
  rw [phase, this]
  norm_num

end TraceModel

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
