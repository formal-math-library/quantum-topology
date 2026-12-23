/-
Metrics and bundles are carried to isomorphic orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prescribed

/-!
# Bundles on isomorphic orbifolds

Let a bundle over an orbifold be isomorphic to a bundle over another orbifold.  Then its metric and
its connection are carried there, to a bundle which is identified with the given one.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isIdentification_univ`
-/

open scoped Manifold ContDiff Quaternion Matrix MeasureTheory
open Set Manifold
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **A bundle is carried** to an isomorphic orbifold, with its metric and its connection. -/
theorem exists_isIdentification_univ (hs : j.source = univ) (ht : j.target = univ)
    (hj : T'.IsPositive T j) (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F'.toMetricBundle.IsCovered F.toMetricBundle j U) :
    ∃ (T₁ : MetricFrame I X n) (F₁ : QuaternionBundle T₁),
      F'.toMetricBundle.IsIdentification F₁.toMetricBundle j := by
  have hj' (y : X) : ∃ x, j x = y := ⟨j.symm y, j.right_inv (ht ▸ mem_univ y)⟩
  -- the metric
  obtain ⟨G, -, -, hG⟩ := MetricFrame.exists_isIsometry_stretch hj (φ := 1) contMDiff_const
    (fun _ => zero_le_one) (fun _ => le_rfl) (ht ▸ subset_univ _)
  have hjG : T'.IsIsometry (T.stretch G) j := fun x hx => by
    obtain ⟨e, he, h1⟩ := hG isOpen_univ (fun _ _ => rfl) x ⟨hx, mem_univ x⟩
    exact ⟨e, he.congr fun y hy => ⟨(he.proj_mem_source hy).1, rfl⟩, h1⟩
  -- the frames and the fibres
  have hUG : F'.toMetricBundle.IsCovered (F.stretch G).toMetricBundle j U := fun x hx => by
    obtain ⟨e, W, he⟩ := hU x hx
    exact ⟨e, W, he.toIsLift, he.isCovered, he.apply_eq⟩
  obtain ⟨S, R, ⟨hS, hSm⟩, hRm, hlift, hRU, -⟩ := hUG.exists_measurable hjG
  have hRmul (y : X) (p q : ℍ[ℝ]) : R y (p * q) = R y p * R y q := by
    obtain ⟨x, rfl⟩ := hj' y
    obtain ⟨e, W, he, -⟩ := hlift x (hs ▸ mem_univ x)
    have h2 := he.apply_eq he.lift_mem_source (mem_insert _ _)
    rw [proj_lift] at h2
    rw [← Function.comp_apply (f := R) (g := j), ← h2]
    refine map_mul_of_isCoveredLift he (fun z hz hr p q => ?_) he.lift_mem_source p q
    rw [Function.comp_apply, hRU z hr (he.proj_mem_source hz), hmul]
  obtain ⟨b, hb⟩ := exists_isBundleMap_of_derivMatrix (F := F.stretch G) hjG.isPositive
    (fun x => hRmul (j x)) hlift
  have hR (k : T.cover.Index) (p : ℍ[ℝ]) : @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ])
      fun y => F.cover.turn k y ((R (proj y)).symm.symm p) := by
    borelize X (Cover I X) ℍ[ℝ]
    exact (F.cover.stronglyMeasurable_turn k
      ((hRm p).comp continuous_proj.measurable).stronglyMeasurable).measurable
  have h2 := hb.regauge (R := fun y => (R y).symm) hS hSm hR
    fun y p q => (R y).injective (by simp [hRmul])
  have h3 (x : X') : S (j x) * (S (j x))ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 (hS (j x))).1
  simp only [LinearIsometryEquiv.self_trans_symm, h3] at h2
  -- the connection
  have h4 (v : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
      formMap 1 (LinearIsometryEquiv.refl ℝ ℍ[ℝ] : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v = v := PiLp.ext fun i => by
    rw [InstantonKnot.formMap_apply_eq]
    simp [Matrix.one_apply]
  have h5 := h2.symm <| MetricFrame.isPositive_of_det_pos fun x hx => by
    obtain ⟨e, W, C, c, he⟩ := h2.exists_lift hx
    exact ⟨e, he.toIsLift, by simp [he.derivMatrix_eq]⟩
  have hA : IsConnection _ fun y => -b (j.symm y) := ⟨MetricBundle.isSmooth_iff.2 fun y => by
    have h6 := h5.isSmoothAt_shift (ht.ge (mem_univ y))
    simp only [inv_one, h4] at h6
    exact h6, fun y i => by simp [h2.re_eq_zero]⟩
  refine ⟨_, _, (h2.recentre hA).isIdentification fun x hx => ⟨rfl, rfl, ?_⟩⟩
  rw [j.left_inv hx]
  exact (congrArg (b x + ·) (h4 _)).trans (add_neg_cancel _)

end FurtherProofs.Orbifold.QuaternionBundle
