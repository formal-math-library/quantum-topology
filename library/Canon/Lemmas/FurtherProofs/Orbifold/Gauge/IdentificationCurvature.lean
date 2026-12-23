/-
Identifications of bundles over orbifolds carry the curvature to the curvature.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gradient
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationForms

/-!
# Identifications of orbifolds and curvature

An identification of two orbifolds with bundles preserves the curvature: at regular points this is
the theorem for manifolds, and at singular points it follows by continuity.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.gradient_comp`,
  `FurtherProofs.Orbifold.MetricBundle.IsIdentification.curvatureMap_eq`: covariant derivatives
  and curvatures agree.
* `FurtherProofs.Orbifold.QuaternionBundle.curvature_comp`: so do the curvatures of connections of
  bundles of quaternion algebras.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X} {x : X'}

/-- Covariant derivatives agree. -/
theorem MetricBundle.IsIdentification.gradient_comp {n : ℕ} {T : MetricFrame I X n}
    {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
    (h : F'.IsIdentification F j) {f : X → V} (hx : x ∈ j.source) (hf : F.IsDiffAt f (j x)) :
    F'.gradient (f ∘ j) x = F.gradient f (j x) :=
  PiLp.ext fun i => h.deriv_comp hx hf i

namespace MetricBundle

variable {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
  {s : Cover I X → V} {t : Cover I' X' → V}

omit [I.Boundaryless] [I'.Boundaryless] in
/-- A smooth section of the manifold is carried along a lift: at the points where the fibres are
matched the two sections agree. -/
theorem IsLift.exists_along (h : F'.IsLift F j x e) (hs : F.cover.IsSmoothAt s (lift (j x))) :
    ∃ t, F'.cover.IsSmoothAt t (lift x) ∧ t =ᶠ[𝓝[insert (lift x) regular] lift x] s ∘ e := by
  obtain ⟨B, hB, hB'⟩ := h.exists_inverse (T.cover.mem_source_index (lift (j x)))
    (T'.cover.mem_source_index (lift x))
  set k := T.cover.index (lift (j x))
  set l := T'.cover.index (lift x)
  refine ⟨fun z => (F'.cover.turn l z).symm (B z (F.cover.read k s (e z))), ?_, ?_⟩
  · refine (hB.self_of_nhds.clm_apply (ContMDiffAt.comp_of_eq hs (h.contMDiffAt h.lift_mem_source)
      h.apply_lift)).congr_of_eventuallyEq (.of_forall fun z => ?_)
    exact (F'.cover.turn l z).apply_symm_apply _
  · filter_upwards [hB'] with z hz
    rw [← hz, InstantonKnot.MetricBundle.transition, ContinuousLinearMap.inverse_equiv]
    simp [InstantonKnot.MetricBundle.read]

omit [I.Boundaryless] in
/-- Covariant derivatives are carried along a lift as well. -/
theorem IsLift.gradient_along (h : F'.IsLift F j x e) (hs : F.cover.IsSmoothAt s (lift (j x)))
    (ht : F'.cover.IsSmoothAt t (lift x)) (hst : t =ᶠ[𝓝[insert (lift x) regular] lift x] s ∘ e) :
    F'.cover.gradient t =ᶠ[𝓝[insert (lift x) regular] lift x] F.cover.gradient s ∘ e := by
  obtain ⟨r, hr, hr'⟩ := h.forms.exists_along hs.gradient
  have h1 : F'.cover.gradient t =ᶠ[𝓝 (lift x)] r := by
    refine (eventuallyEq_of_contMDiffAt ht.gradient hr ?_).mono fun z hz =>
      (F'.forms.cover.turn (T'.cover.index (lift x)) z).injective hz
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (e.open_source.mem_nhds h.lift_mem_source), hr'.filter_mono
        (nhdsWithin_mono _ (subset_insert _ _)), mem_nhdsWithin_of_mem_nhds
          (eventually_nhdsWithin_iff.1 hst).eventually_nhds, mem_nhdsWithin_of_mem_nhds
            (h.tendsto_lift.eventually hs.eventually_isDiffAt)] with z hz hze hzr hzt hzd
    refine congrArg (F'.forms.cover.turn (T'.cover.index (lift x)) z) ?_
    have h4 : t =ᶠ[𝓝 z] s ∘ e := by
      filter_upwards [hzt, isOpen_regular.mem_nhds hz] with w hw hw' using hw (.inr hw')
    rw [hzr]
    exact PiLp.ext fun i =>
      (InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h4 i).trans
        (h.isIdentification.deriv_comp ⟨hze, hz⟩ hzd i)
  exact (h1.filter_mono nhdsWithin_le_nhds).trans hr'

/-- **Curvatures agree.** -/
theorem IsIdentification.curvatureMap_eq (h : F'.IsIdentification F j) (hx : x ∈ j.source)
    (i m : Fin n) : F'.curvatureMap i m x = F.curvatureMap i m (j x) := by
  refine ContinuousLinearMap.ext fun p => ?_
  obtain ⟨e, he⟩ := h x hx
  -- a section with the value `p`
  set k := T.cover.index (lift (j x))
  set s : Cover I X → V := fun z => (F.cover.turn k z).symm (F.cover.turn k (lift (j x)) p)
  have hs : F.cover.IsSmoothAt s (lift (j x)) :=
    (contMDiffAt_const (c := F.cover.turn k (lift (j x)) p)).congr_of_eventuallyEq
      (.of_forall fun z => (F.cover.turn k z).apply_symm_apply _)
  have hsp : s (lift (j x)) = p := (F.cover.turn k (lift (j x))).symm_apply_apply p
  obtain ⟨t, ht, hst⟩ := he.exists_along hs
  have h1 := he.gradient_along hs ht hst
  have h2 := (he.forms.gradient_along hs.gradient ht.gradient h1).eq_of_nhdsWithin
    (mem_insert _ _)
  have h3 (i : Fin n) : F'.cover.forms.deriv i (F'.cover.gradient t) (lift x) =
      F.cover.forms.deriv i (F.cover.gradient s) (lift (j x)) := by
    have h4 := congrArg (fun a : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => V => a i) h2
    rwa [Function.comp_apply, he.apply_lift] at h4
  have h4 := InstantonKnot.MetricBundle.extDeriv_gradient hs i m
  have h5 := InstantonKnot.MetricBundle.extDeriv_gradient ht i m
  rw [InstantonKnot.MetricBundle.extDeriv, h3, h3, hst.eq_of_nhdsWithin (mem_insert _ _),
    Function.comp_apply, he.apply_lift, hsp] at h5
  rw [hsp] at h4
  exact h5.symm.trans h4

end MetricBundle

namespace QuaternionBundle

section

variable {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The curvature of the reference connection as a section. -/
private def referenceCurvature (F : QuaternionBundle T) (x : X) :
    PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  F.onCover.curvatureForm 0 (lift x)

private theorem referenceCurvature_comp_proj (F : QuaternionBundle T) :
    F.referenceCurvature ∘ proj = F.onCover.curvatureForm 0 :=
  funext fun y => PiLp.ext fun i => PiLp.ext fun m =>
    (curvature_proj (MetricBundle.isSmooth_zero.isDiffAt (proj y)) i m).symm

private theorem isSmooth_referenceCurvature (F : QuaternionBundle T) :
    F.forms.forms.IsSmooth F.referenceCurvature := by
  have h := InstantonKnot.QuaternionBundle.isSmooth_curvatureForm
    (InstantonKnot.MetricBundle.isSmooth_zero (F := F.onCover.forms))
  rw [← referenceCurvature_comp_proj] at h
  exact h

variable (h : F'.IsIdentification F.toMetricBundle j)
include h

private theorem referenceCurvature_comp (hx : x ∈ j.source) :
    F'.referenceCurvature x = F.referenceCurvature (j x) := by
  obtain ⟨e, he⟩ := h x hx
  have h1 := (h.forms.forms.isSmoothAt_comp_iff hx).2
    (F.isSmooth_referenceCurvature.isSmoothAt (j x))
  have h2 := eventuallyEq_of_contMDiffAt (F'.isSmooth_referenceCurvature.isSmoothAt x) h1 ?_
  · have h3 := (F'.forms.forms.cover.turn (T'.cover.index (lift x)) (lift x)).injective
      h2.self_of_nhds
    rwa [Function.comp_apply, Function.comp_apply, proj_lift] at h3
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds he.lift_mem_source)] with y hy hye
  refine congrArg (F'.forms.forms.cover.turn (T'.cover.index (lift x)) y) ?_
  rw [referenceCurvature_comp_proj, Function.comp_apply, Function.comp_apply, ← he.proj_apply hye]
  refine (PiLp.ext fun i => PiLp.ext fun m => ?_ : F'.onCover.curvatureForm 0 y =
    F.onCover.curvatureForm 0 (e y)).trans (congrFun F.referenceCurvature_comp_proj (e y)).symm
  exact InstantonKnot.QuaternionBundle.curvature_comp (F' := F'.onCover) (F := F.onCover)
    he.isIdentification ⟨hye, hy⟩ (InstantonKnot.MetricBundle.isSmooth_zero.isDiffAt (e y)) i m

/-- **The curvatures of connections agree.** -/
theorem curvature_comp (hx : x ∈ j.source) (hA : F.forms.IsDiffAt A (j x)) (i m : Fin n) :
    F'.curvature (A ∘ j) i m x = F.curvature A i m (j x) := by
  have h0 : F'.curvature 0 i m x = F.curvature 0 i m (j x) :=
    congrArg (fun p : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℍ[ℝ] => p i m)
      (referenceCurvature_comp h hx)
  rw [curvature_eq ((h.forms.isDiffAt_comp_iff hx).2 hA), curvature_eq hA, h0,
    h.extDeriv_comp hx hA]
  rfl

end

section

variable {T : MetricFrame I X 4} {T' : MetricFrame I' X' 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
  (h : F'.IsIdentification F.toMetricBundle j)
include h

theorem selfDualCurvature_comp (hx : x ∈ j.source) (hA : F.forms.IsDiffAt A (j x)) (i : Fin 3) :
    F'.selfDualCurvature (A ∘ j) i x = F.selfDualCurvature A i (j x) := by
  simp only [selfDualCurvature, curvature_comp h hx hA]

theorem energyDensity_comp (hx : x ∈ j.source) (hA : F.forms.IsDiffAt A (j x)) :
    F'.energyDensity (A ∘ j) x = F.energyDensity A (j x) := by
  simp only [energyDensity, curvature_comp h hx hA]

theorem chargeDensity_comp (hx : x ∈ j.source) (hA : F.forms.IsDiffAt A (j x)) :
    F'.chargeDensity (A ∘ j) x = F.chargeDensity A (j x) := by
  simp only [chargeDensity, curvature_comp h hx hA]

end

end QuaternionBundle

end FurtherProofs.Orbifold
