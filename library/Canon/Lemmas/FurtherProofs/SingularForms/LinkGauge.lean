/-
Isomorphisms of the bundle of a link as an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapChange
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConjugationRatio
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.UnitLift
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Group
import Canon.Lemmas.FurtherProofs.SingularForms.SphereFrame
import Canon.Lemmas.FurtherProofs.SingularForms.SphereSections

/-!
# Isomorphisms of the bundle of a link

The three-sphere with a link and an arc is an orbifold with a bundle of quaternion algebras, which
is trivial over the complement. So the isomorphisms of this bundle are conjugations by unit
quaternions there. We compare these for two isomorphisms.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsCovered.apply_eq_of_dense`: isomorphisms of bundles are
  given by their values over a dense set.
* `FurtherProofs.Orbifold.IsSphere.exists_mem_gaugeGroup_of_isConjugation`: automorphisms are
  gauge transformations.
* `FurtherProofs.Orbifold.IsSphere.exists_eq_mul_of_isUnitFrame`: frames.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter SingularInstanton

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X} {D : Set X'}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {F' : MetricBundle T' V} {U U' : X' → V ≃ₗᵢ[ℝ] V}

/-- **Isomorphisms which agree over a dense set** agree at the regular points. -/
theorem MetricBundle.IsCovered.apply_eq_of_dense (h : F'.IsCovered F j U) (h' : F'.IsCovered F j U')
    (hD : Dense (proj ⁻¹' D : Set (Cover I' X'))) (hU : ∀ x ∈ j.source ∩ D, U x = U' x) {x : X'}
    (hx : x ∈ j.source) (hr : (lift x : Cover I' X') ∈ regular) : U x = U' x := by
  obtain ⟨e, W, he⟩ := h x hx
  obtain ⟨e', W', he'⟩ := h' x hx
  obtain ⟨O, hO, hxO, -, hi⟩ := exists_injOn_proj ((he.mem_regular_iff he.lift_mem_source).2 hr)
  set k := T.cover.index (e (lift x))
  have hl := T'.cover.mem_source_index (lift x)
  have hk : e (lift x) ∈ T.cover.source k := T.cover.mem_source_index _
  have hee : e' (lift x) = e (lift x) := he'.apply_lift.trans he.apply_lift.symm
  have hc := (e.continuousAt he.lift_mem_source).tendsto
  have hc' := (e'.continuousAt he'.lift_mem_source).tendsto
  rw [hee] at hc'
  have h1 := tendsto_nhds_unique_of_frequently_eq
    (he.isCovered k _ _ he.lift_mem_source hk hl).continuousAt.tendsto
    (he'.isCovered k _ _ he'.lift_mem_source (hee ▸ hk) hl).continuousAt.tendsto <| by
      refine (mem_closure_iff_frequently.1 (hD (lift x))).mp ?_
      filter_upwards [isOpen_regular.mem_nhds hr, e.open_source.mem_nhds he.lift_mem_source,
        e'.open_source.mem_nhds he'.lift_mem_source, hc.eventually (hO.mem_nhds hxO),
        hc'.eventually (hO.mem_nhds hxO)] with z hz hze hze' hzO hzO' hzD
      have h2 : e z = e' z := hi hzO hzO' ((he.proj_apply hze).trans (he'.proj_apply hze').symm)
      simp only [InstantonKnot.MetricBundle.readMap, ← h2, he.apply_eq hze (.inr hz),
        he'.apply_eq hze' (.inr hz), hU _ ⟨he.proj_mem_source hze, hzD⟩]
  have h2 := he.apply_eq he.lift_mem_source (mem_insert _ _)
  have h3 := he'.apply_eq he'.lift_mem_source (mem_insert _ _)
  rw [proj_lift] at h2 h3
  refine LinearIsometryEquiv.ext fun v => (F.cover.turn k (e (lift x))).injective ?_
  have h4 := DFunLike.congr_fun h1 (F'.cover.turn (T'.cover.index (lift x)) (lift x) v)
  simpa [InstantonKnot.MetricBundle.readMap, h2, h3, hee] using h4

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {V : Set ℍ[ℝ]} {G R : Gram} {A : Form} {F : QuaternionBundle T} {r : X → ℍ[ℝ]}
  (hF : IsSphere V G A R F r)
include hF

/-- **Automorphisms of the bundle of a link.**  If the conjugation by continuous unit quaternions is
an automorphism, then these are a gauge transformation. -/
theorem IsSphere.exists_mem_gaugeGroup_of_isConjugation
    (hr : ∀ y : Cover I X, r (proj y) ∈ V → y ∈ regular) (hd : IsLocallyDouble I X) {u : X → ℍ[ℝ]}
    (hu : F.IsConjugation F (.refl _) (r ⁻¹' V) u) (hc : ContinuousOn u (r ⁻¹' V)) :
    ∃ g ∈ F.gaugeGroup, ∀ x, r x ∈ V → g x = u x := by
  have h0 : (OpenPartialHomeomorph.refl X).restrOpen univ isOpen_univ = .refl X :=
    OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl) (by simp)
  obtain ⟨b, hb⟩ := one_mem F.automorphisms
  have h1 : F.IsConjugation F (.refl _) (r ⁻¹' V) fun _ => 1 :=
    ⟨fun _ => norm_one, 1, hb.isCovered, fun _ _ _ => rfl, fun _ _ q => by simp⟩
  have hn := hF.isThin.isNonseparating
  rw [← h0] at h1 hu
  have hr' : proj ⁻¹' (r ⁻¹' V) ⊆ (regular : Set (Cover I X)) := fun y hy => hr y hy
  obtain ⟨s, hs⟩ := h1.exists_ratio hn hr' hu hd (subset_univ _) (subset_univ _)
    (fun x hx => hF.isSmoothAt_const hx.2) (by simpa using hc)
  simp only [univ_inter, mem_univ, true_implies, inv_one, one_mul] at hs
  have h2 : F.IsSmooth s := MetricBundle.isSmooth_iff.2 fun x => (hs x).1
  refine ⟨s, ⟨h2, fun x => ?_⟩, fun x hx => (hs x).2 hx⟩
  have h3 : Continuous fun y : Cover I X => ‖s (proj y)‖ := h2.continuous_norm.comp continuous_proj
  have h4 := congrFun (h3.ext_on hF.dense continuous_const fun y hy =>
    (congrArg norm ((hs _).2 hy)).trans (hu.norm_eq_one _)) (lift x)
  rwa [proj_lift] at h4

/-- **Two frames which fit to a lift** differ by a gauge transformation, where one of them is an
isomorphism with the bundle of a link. -/
theorem IsSphere.exists_eq_mul_of_isUnitFrame {Y : Type*} [TopologicalSpace Y] [OrbifoldSpace I Y]
    {S : MetricFrame I Y 3} {B : QuaternionBundle S} {q : X ≃ₜ Y} {g : X → ℍ[ℝ]}
    (hg : F.IsConjugation B q.toOpenPartialHomeomorph (r ⁻¹' V) g) {φ : Y → ℍ[ℝ]}
    (hφ : B.IsUnitFrame {y | r (q.symm y) ∈ V} φ) {κ : Type*} {Q : κ → Set Y}
    (hQ : ∀ k, IsOpen (Q k)) (hV : ∀ y, r (q.symm y) ∈ V → ∃ k, y ∈ Q k) {p : κ → Y → ℍ[ℝ]}
    (hp : ∀ k y, p k y ≠ 0) (hgc : ∀ k, ContinuousOn (fun x => (p k (q x))⁻¹ * g x) (q ⁻¹' Q k))
    (hφc : ∀ k, ContinuousOn (fun y => (p k y)⁻¹ * φ y) (Q k)) :
    ∃ u ∈ SingularInstanton.gaugeGroup V, ∀ x, r x ∈ V → φ (q x) = g x * u (r x) := by
  have hg0 (x) : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.norm_eq_one])
  let w (x : X) : ℍ[ℝ] := (g x)⁻¹ * φ (q x)
  have hw (x : X) : ‖w x‖ = 1 := by simp [w, hg.norm_eq_one, hφ.1]
  have hu (x : X) : Function.extend r w 1 (r x) = w x := hF.injective.extend_apply w 1 x
  obtain ⟨U, hU, -, hUg⟩ := hg.exists_isCovered
  have hO : IsOpen {y : Cover I X | r (proj y) ∈ V} := by
    have := hF.isThin.isClosed.isOpen_compl
    rwa [compl_compl] at this
  have hc (y : Cover I X) (hy : r (proj y) ∈ V) : ContinuousAt (fun y => w (proj y)) y := by
    obtain ⟨k, hk⟩ := hV (q (proj y)) (by rwa [q.symm_apply_apply])
    have h1 := (hgc k).continuousAt (((hQ k).preimage q.continuous).mem_nhds hk)
    have h2 := ((hφc k).continuousAt ((hQ k).mem_nhds hk)).comp q.continuous.continuousAt
    refine ContinuousAt.comp (g := w) ?_ continuous_proj.continuousAt
    refine ((h1.inv₀ (mul_ne_zero (inv_ne_zero (hp _ _)) (hg0 _))).mul h2).congr
      (.of_forall fun x => ?_)
    simp [w, mul_assoc, hp]
  have hs (y : Cover I X) (hy : r (proj y) ∈ V) : F.cover.IsSmoothAt (fun y => w (proj y)) y := by
    have h1 (c : ℍ[ℝ]) : F.cover.IsSmoothAt (fun y => w (proj y) * c * (w (proj y))⁻¹) y := by
      refine (MetricBundle.isSmoothAt_proj.1 (hU.isFibreMap.isSmoothAt
        (s := fun y => φ y * c * (φ y)⁻¹) (mem_univ (proj y)) (hφ.2 _
          ((congrArg (r · ∈ V) (q.symm_apply_apply (proj y))).mpr hy) c))).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hy] with z hz
      refine ((LinearIsometryEquiv.symm_apply_eq _).2 ?_).symm
      rw [hUg _ ⟨mem_univ _, hz⟩]
      simp [w, mul_assoc, hg0]
    obtain ⟨k, hk, hT⟩ := hF.isReading.exists_gauge hy
    have hk' := (T.cover.isOpen_source k).mem_nhds hk
    have h2 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (fun z : Cover I X =>
        ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (w (proj z)) (w (proj z))⁻¹) y :=
      InstantonKnot.contMDiffAt_clm_of_apply fun c =>
        ((InstantonKnot.MetricBundle.isSmoothAt_iff hk).1 (h1 c)).congr_of_eventuallyEq (by
          filter_upwards [hk'] with z hz
          exact ((hT z hz).2.2.1 _).symm)
    obtain ⟨v, hv, hvw⟩ := exists_contMDiffAt_of_dense h2 dense_univ (fun z => hw (proj z))
      (.of_forall fun z _ c => rfl)
    obtain ⟨v, hv, hvw⟩ := exists_contMDiffAt_eq (V := r ⁻¹' V) hF.isThin.isNonseparating hv
      (fun z => hw (proj z)) (.of_forall fun z hz => (hc z hz).continuousWithinAt)
        (hvw.mono fun z hz _ => hz (mem_univ z))
    refine (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2 (hv.congr_of_eventuallyEq ?_)
    filter_upwards [hk', hvw] with z hz hz'
    exact ((hT z hz).2.2.1 _).trans (hz' (hT z hz).1)
  refine ⟨Function.extend r w 1, ⟨hF.isReading.smoothOn_of_isSmoothAt (fun z hz => ?_)
    fun y hy => ?_, fun z hz => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := hF.subset_range hz
    exact ⟨lift x, congrArg r (proj_lift x)⟩
  · exact (hs y hy).congr_of_eventuallyEq (.of_forall fun z => hu (proj z))
  · obtain ⟨x, rfl⟩ := hF.subset_range hz
    rw [hu, hw]
  · rw [hu, mul_inv_cancel_left₀ (hg0 x)]

end FurtherProofs.Orbifold
