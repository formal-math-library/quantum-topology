/-
Maps of cylinders over orbifolds which change the time and the slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Extend
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Positive
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Regauge

/-!
# Maps of cylinders over orbifolds

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsPositive.prod`: the orientation.
* `FurtherProofs.Orbifold.MetricBundle.IsCovered.prod`: the bundles.
* `FurtherProofs.Orbifold.MetricBundle.IsCovered.regauge`: other identifications of fibres.
-/

open scoped Manifold ContDiff Topology MeasureTheory
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X} {τ : OpenPartialHomeomorph ℝ ℝ}

/-- The identity lifts to the identity. -/
theorem OrbifoldSpace.isLift_refl (x : X) :
    OrbifoldSpace.IsLift (I := I) (I' := I) (.refl X) x (.refl (Cover I X)) where
  contMDiffOn := contMDiff_id.contMDiffOn
  contMDiffOn_symm := contMDiff_id.contMDiffOn
  lift_mem_source := mem_univ _
  apply_lift := rfl
  proj_mem_source _ := mem_univ _
  proj_apply _ := rfl
  mem_regular_iff _ := Iff.rfl

/-- A change of the time, together with a lift. -/
theorem OrbifoldSpace.IsLift.prod {x : X'} {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)}
    (h : OrbifoldSpace.IsLift j x e) (hτ : ContDiffOn ℝ ∞ τ τ.source)
    (hτ' : ContDiffOn ℝ ∞ τ.symm τ.target) {t : ℝ} (ht : t ∈ τ.source) :
    OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod I) (I' := 𝓘(ℝ, ℝ).prod I') (τ.prod j) (t, x)
      (τ.prod e) where
  contMDiffOn := hτ.contMDiffOn.prodMap h.contMDiffOn
  contMDiffOn_symm := hτ'.contMDiffOn.prodMap h.contMDiffOn_symm
  lift_mem_source := ⟨ht, h.lift_mem_source⟩
  apply_lift := Prod.ext rfl h.apply_lift
  proj_mem_source hy := ⟨hy.1, h.proj_mem_source hy.2⟩
  proj_apply hy := Prod.ext rfl (h.proj_apply hy.2)
  mem_regular_iff hy := and_congr Iff.rfl (h.mem_regular_iff hy.2)

/-- A change of the time which keeps its direction, together with a map of the slices which keeps
the orientation, keeps that of the cylinder. -/
theorem MetricFrame.IsPositive.prod (h : T'.IsPositive T j) (hτ : ContDiffOn ℝ ∞ τ τ.source)
    (hτ' : ContDiffOn ℝ ∞ τ.symm τ.target) (h0 : ∀ t ∈ τ.source, 0 < deriv τ t) :
    T'.cylinder.IsPositive T.cylinder (τ.prod j) := fun p hp => by
  obtain ⟨e, he, h1⟩ := h p.2 hp.2
  exact ⟨_, he.prod hτ hτ' hp.1, InstantonKnot.MetricFrame.isPositive_prod hτ hτ' h1.contMDiffOn
    h1.contMDiffOn_symm fun t ht x hx =>
      let ⟨B, hB, hB'⟩ := h1.exists_matrix x hx
      ⟨B, mul_pos (h0 t ht) hB, hB'⟩⟩

/-- Other frames at the points have the same orientation. -/
theorem MetricFrame.isPositive_regauge {S : X → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i k, Measurable[borel X] fun x => S x i k) :
    T.IsPositive (T.regauge S hS hm) (.refl X) := fun x _ =>
  ⟨_, isLift_refl x, InstantonKnot.MetricFrame.isPositive_regauge (fun y => hS (proj y))
    fun i k => (hm i k).comp continuous_proj.borel_measurable⟩

namespace MetricBundle.IsCovered

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {F' : MetricBundle T' V} {U : X' → V ≃ₗᵢ[ℝ] V}

/-- An isomorphism of bundles over slices gives one over cylinders. -/
theorem prod (h : F'.IsCovered F j U) (hτ : ContDiffOn ℝ ∞ τ τ.source)
    (hτ' : ContDiffOn ℝ ∞ τ.symm τ.target) :
    F'.cylinder.IsCovered F.cylinder (τ.prod j) fun p => U p.2 := fun p hp => by
  obtain ⟨e, W, he⟩ := h p.2 hp.2
  exact ⟨_, fun q => W q.2, he.toIsLift.prod hτ hτ' hp.1, he.isCovered.prod τ, fun hq hq' =>
    he.apply_eq hq.2 (hq'.imp (congrArg Prod.snd) And.right)⟩

/-- Only the isomorphisms over the source matter. -/
theorem congr (h : F'.IsCovered F j U) {U' : X' → V ≃ₗᵢ[ℝ] V} (hU : ∀ x ∈ j.source, U' x = U x) :
    F'.IsCovered F j U' := fun x hx => by
  obtain ⟨e, W, he⟩ := h x hx
  exact ⟨e, W, he.toIsLift, he.isCovered, fun hy hy' =>
    (he.apply_eq hy hy').trans (hU _ (he.proj_mem_source hy)).symm⟩

variable {S : X → Matrix (Fin n) (Fin n) ℝ}
  (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
  (hm : ∀ i k, Measurable[borel X] fun x => S x i k) {R : X → V ≃ₗᵢ[ℝ] V}
  (hR : ∀ k p, @Measurable (Cover I X) V (borel _) (borel V) fun y =>
    F.cover.turn k y ((R (proj y)).symm p))

/-- A change of the identifications of the fibres of the second bundle. -/
theorem regauge (h : F'.IsCovered F j U) :
    F'.IsCovered (F.regauge hS hm R hR) j fun x => (U x).trans (R (j x)) := fun x hx => by
  obtain ⟨e, W, he⟩ := h x hx
  refine ⟨e, _, he.toIsLift, he.isCovered.regauge _ _ hR, fun hy hy' => ?_⟩
  rw [he.apply_eq hy hy', he.proj_apply hy]

/-- A change of the identifications of the fibres of both bundles. -/
theorem regauge_regauge (h : F'.IsCovered F j U) {S' : X' → Matrix (Fin n) (Fin n) ℝ}
    (hS' : ∀ x, S' x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm' : ∀ i k, Measurable[borel X'] fun x => S' x i k) {R' : X' → V ≃ₗᵢ[ℝ] V}
    (hR' : ∀ k p, @Measurable (Cover I' X') V (borel _) (borel V) fun y =>
      F'.cover.turn k y ((R' (proj y)).symm p)) :
    (F'.regauge hS' hm' R' hR').IsCovered (F.regauge hS hm R hR) j
      fun x => (R' x).symm.trans ((U x).trans (R (j x))) := fun x hx => by
  obtain ⟨e, W, he⟩ := h x hx
  refine ⟨e, _, he.toIsLift, he.isCovered.regauge_regauge _ _ hR _ _ hR', fun hy hy' => ?_⟩
  rw [he.apply_eq hy hy', he.proj_apply hy]

end MetricBundle.IsCovered

end FurtherProofs.Orbifold
