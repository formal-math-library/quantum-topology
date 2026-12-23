/-
Identifications with the manifold over an orbifold, after a change of the frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DenseIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Regauge

/-!
# Identifications with the manifold over an orbifold

Let a partial diffeomorphism identify a bundle over a manifold with that over the cover of an
orbifold at the points of a dense open set.  If the other points are alone in their fibres over the
orbifold, then it is an identification after a change of the frames and of the fibres there.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_regauge_onCover`
-/

open scoped Manifold ContDiff Quaternion Matrix MeasureTheory
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I X n}
  {T' : InstantonKnot.MetricFrame I' N n} {F' : InstantonKnot.QuaternionBundle T'}
  {e : OpenPartialHomeomorph N (Cover I X)} {R : Set N} {hR : IsOpen R}

/-- **Bundles which are identified over the manifold** at the points of a dense set are identified
everywhere after a change of the frames and of the fibres over the orbifold, if the other points are
alone in their fibres. -/
theorem QuaternionBundle.exists_regauge_onCover (F : QuaternionBundle T) (hd : Dense R)
    (h : F'.IsIdentificationOn F.onCover.toMetricBundle e hR)
    (hR' : ∀ y ∈ e.source, y ∉ R → ∀ z, proj z = proj (e y) → z = e y) :
    ∃ (S : X → Matrix (Fin n) (Fin n) ℝ) (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (hm : ∀ i l, Measurable[borel X] fun x => S x i l) (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (hU : ∀ k p, @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ]) fun y =>
        F.cover.turn k y ((U (proj y)).symm p)) (hmul : ∀ x p q, U x (p * q) = U x p * U x q),
      F'.IsIdentification (F.regauge hS hm U hU hmul).onCover.toMetricBundle e ∧
        ∀ x, (∀ y ∈ e.source, proj (e y) = x → y ∈ R) → S x = 1 ∧ U x = .refl ℝ ℍ[ℝ] := by
  classical
  obtain ⟨W, B, hB, hW⟩ := InstantonKnot.QuaternionBundle.exists_isBundleMap_of_dense hd h
  obtain ⟨S, hS, hm, hT, hS1⟩ := (h.isIsometry hd).exists_regauge
  have hSB {y : N} (hy : y ∈ e.source) : S (e y) = B y := T.cover.eq_of_sum_smul_frame_eq fun i =>
    (hT.mfderiv_frame i y hy).symm.trans (hB.mfderiv_frame i hy)
  have hSR {y : N} (hy : y ∈ e.source) (hyR : y ∈ R) : S (e y) = 1 :=
    T.cover.eq_of_sum_smul_frame_eq fun i => (hT.mfderiv_frame i y hy).symm.trans
      ((h.isIdentification.mfderiv_frame i y ⟨hy, hyR⟩).trans
        (Eq.trans (b := T.cover.frame i (e y)) rfl (by simp [Matrix.one_apply])))
  let V (y : Cover I X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    if y ∈ e.target then (W (e.symm y)).symm else .refl ℝ ℍ[ℝ]
  have hV {y : N} (hy : y ∈ e.source) : V (e y) = (W y).symm := by
    simp only [V, if_pos (e.map_source hy), e.left_inv hy]
  have hVmul (y : Cover I X) (p q : ℍ[ℝ]) : V y (p * q) = V y p * V y q := by
    by_cases hy : y ∈ e.target
    · simp only [V, if_pos hy]
      exact (W (e.symm y)).injective (by simp [hB.map_mul])
    · simp only [V, if_neg hy]
      rfl
  have hVm (p : ℍ[ℝ]) : @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel _) fun y => (V y).symm p := by
    obtain ⟨w, hw, hw1⟩ := InstantonKnot.MetricBundle.measurable_of_isCovered hB.isCovered p
    borelize (Cover I X) ℍ[ℝ]
    have h2 : (fun y => (V y).symm p) = fun y => if y ∈ e.target then w y else p :=
      funext fun y => by
        by_cases hy : y ∈ e.target
        · simp only [V, if_pos hy, hw1 y hy, LinearIsometryEquiv.symm_symm]
        · simp only [V, if_neg hy]
          rfl
    rw [h2]
    exact hw.ite e.open_target.measurableSet measurable_const
  -- the chosen points over the orbifold
  have hone {x : X} (hx : ∀ y ∈ e.source, e y = lift x → y ∈ R) :
      S (lift x) = 1 ∧ V (lift x) = .refl ℝ ℍ[ℝ] := by
    by_cases hx' : lift x ∈ e.target
    · obtain ⟨y, hy, hyx⟩ : ∃ y ∈ e.source, e y = lift x :=
        ⟨e.symm (lift x), e.map_target hx', e.right_inv hx'⟩
      rw [← hyx, hSR hy (hx y hy hyx), hV hy, hW y ⟨hy, hx y hy hyx⟩]
      exact ⟨rfl, rfl⟩
    · exact ⟨hS1 _ hx', if_neg hx'⟩
  have hkey {y : N} (hy : y ∈ e.source) :
      S (lift (proj (e y))) = B y ∧ V (lift (proj (e y))) = (W y).symm := by
    by_cases hyR : y ∈ R
    · obtain ⟨h1, h2⟩ := hone (x := proj (e y)) fun z hz hzy => by
        by_contra hzR
        have h1 := hR' z hz hzR (e y) (by rw [hzy, proj_lift])
        exact hzR (e.injOn hy hz h1 ▸ hyR)
      rw [h1, h2, ← hSB hy, hSR hy hyR, hW y ⟨hy, hyR⟩]
      exact ⟨rfl, rfl⟩
    · rw [hR' y hy hyR _ (proj_lift _)]
      exact ⟨hSB hy, hV hy⟩
  have hl : @Measurable X (Cover I X) (borel X) (borel _) lift := by
    rw [← BorelSpace.measurable_eq (α := Cover I X)]
    borelize X
    exact measurable_lift
  have hm' (i l : Fin n) : Measurable[borel X] fun x => S (lift x) i l := (hm i l).comp hl
  have hU (k : T.cover.Index) (p : ℍ[ℝ]) : @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ])
      fun y => F.cover.turn k y ((V (lift (proj y))).symm p) := by
    borelize X (Cover I X) ℍ[ℝ]
    exact (F.cover.stronglyMeasurable_turn k
      ((hVm p).comp (hl.comp continuous_proj.measurable)).stronglyMeasurable).measurable
  refine ⟨fun x => S (lift x), fun x => hS _, hm', fun x => V (lift x), hU, fun x => hVmul _, ?_,
    fun x hx => hone fun y hy hyx => hx y hy (by rw [hyx, proj_lift])⟩
  refine (hB.regauge (S := fun y => S (lift (proj y))) (R := fun y => V (lift (proj y)))
    (fun y => hS _) (fun i l => ?_) hU fun y => hVmul _).isIdentification fun y hy => ?_
  · borelize X (Cover I X)
    exact (hm' i l).comp continuous_proj.measurable
  · obtain ⟨h1, h2⟩ := hkey hy
    simp only [h1, h2]
    refine ⟨LinearIsometryEquiv.self_trans_symm _, ?_, trivial⟩
    rw [← hSB hy]
    exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 (hS (e y))).1

end FurtherProofs.Orbifold
