/-
Maps of bundles to products of the plane and a flat bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FlatSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder

/-!
# Maps to products with the plane

A flat bundle over an orbifold `S` gives a flat bundle over the product of the plane and `S`.  A map
to this product carries its connection to one which does not depend on the part of the map in the
plane.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.shift_eq_of_flat`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {S : Type*}
  [TopologicalSpace S] [OrbifoldSpace I S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I' X] {n : ℕ} {T : MetricFrame I S n}
  {T' : MetricFrame I' X (n + 2)} {G : QuaternionBundle T} {F : QuaternionBundle T'}
  {j j' : OpenPartialHomeomorph X (ℝ × ℝ × S)} {U U' : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {B B' : X → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} {b b' : X → PiLp 2 fun _ : Fin (n + 2) => ℍ[ℝ]}
  {x : X}

/-- Parallel sections of `G` near a point of the manifold, as sections over the product with the
plane. -/
private theorem exists_deriv_eq_zero (hG : ∀ i j x, G.curvature 0 i j x = 0) (z : Cover I S)
    (v : ℍ[ℝ]) : ∃ f : Cover I S → ℍ[ℝ], f z = v ∧ ∀ q : ℝ × ℝ × Cover I S, q.2.2 = z →
      G.cylinder.cylinder.onCover.IsDiffAt (fun q => f q.2.2) q ∧
        ∀ l, G.cylinder.cylinder.onCover.deriv l (fun q => f q.2.2) q = 0 := by
  have h0 (y : Cover I S) (i j : Fin n) : G.cover.curvatureMap i j y = 0 := by
    refine ContinuousLinearMap.ext fun p => ?_
    rw [← G.toMetricBundle.curvatureMap_proj]
    refine (G.onCover.curvatureMap_apply i j (lift (proj y)) p).trans ?_
    rw [show G.onCover.curvature 0 i j (lift (proj y)) = 0 from hG i j (proj y), Ring.lie_def,
      zero_mul, mul_zero, sub_zero]
    rfl
  obtain ⟨f, hf, h1⟩ := InstantonKnot.MetricBundle.exists_gradient_eq_zero (F := G.cover) (x := z)
    (.of_forall h0) v
  obtain ⟨h2, h3⟩ := h1.self_of_nhds
  refine ⟨f, hf, ?_⟩
  rintro ⟨s, t, z⟩ rfl
  have h4 : G.cylinder.onCover.IsSmoothAt (fun q => f q.2) (t, z) :=
    ContMDiffAt.comp (t, z) h2 contMDiffAt_snd
  have h5 : G.cylinder.cylinder.onCover.IsSmoothAt (fun q => f q.2.2) (s, t, z) :=
    ContMDiffAt.comp (f := Prod.snd) (s, t, z) h4 contMDiffAt_snd
  refine ⟨h5.isDiffAt, Fin.cases ?_ fun l => ?_⟩
  · exact (InstantonKnot.MetricBundle.cylinder_deriv_zero h5.isDiffAt).trans (deriv_const s (f z))
  · refine (InstantonKnot.MetricBundle.cylinder_deriv_succ h5.isDiffAt l).trans ?_
    refine Fin.cases ?_ (fun l => ?_) l
    · exact (InstantonKnot.MetricBundle.cylinder_deriv_zero h4.isDiffAt).trans (deriv_const t (f z))
    · exact (InstantonKnot.MetricBundle.cylinder_deriv_succ h4.isDiffAt l).trans
        (congrArg (· l) h3)

omit [I'.Boundaryless] in
/-- Regular points. -/
private theorem eq_of_flat_of_regular (hG : ∀ i j x, G.curvature 0 i j x = 0)
    (h : F.IsBundleMap G.cylinder.cylinder j U B b)
    (h' : F.IsBundleMap G.cylinder.cylinder j' U' B' b') (hx : x ∈ j.source) (hx' : x ∈ j'.source)
    (hj : ∀ᶠ y in 𝓝 x, (j y).2.2 = (j' y).2.2 ∧
      (lift y ∈ (regular : Set (Cover I' X)) → U y = U' y))
    (hr : lift x ∈ (regular : Set (Cover I' X))) : b x = b' x := by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
  obtain ⟨e', W', C', c', he'⟩ := h'.exists_lift hx'
  have hs : lift (j x).2.2 ∈ (regular : Set (Cover I S)) := by
    have h1 := (he.mem_regular_iff he.lift_mem_source).2 hr
    rw [he.apply_lift] at h1
    exact h1.2.2
  have h0 : (e (lift x)).2.2 = lift (j x).2.2 := by
    rw [he.apply_lift]
    rfl
  have h0' : (e' (lift x)).2.2 = lift (j x).2.2 := by
    rw [he'.apply_lift]
    exact congrArg lift hj.self_of_nhds.1.symm
  have hxe := e.open_source.mem_nhds he.lift_mem_source
  have hxe' := e'.open_source.mem_nhds he'.lift_mem_source
  have hjp := (continuous_proj.tendsto' (lift x : Cover I' X) x (proj_lift x)).eventually hj
  have h1 : ∀ᶠ y in 𝓝 (lift x), (e y).2.2 = (e' y).2.2 := by
    obtain ⟨O, hO, hsO, -, hinj⟩ := exists_injOn_proj hs
    have h2 : ∀ᶠ y in 𝓝 (lift x), (e y).2.2 ∈ O :=
      (continuous_snd.snd.continuousAt.comp (e.continuousAt he.lift_mem_source)).eventually
        (hO.mem_nhds (mem_of_eq_of_mem h0 hsO))
    have h2' : ∀ᶠ y in 𝓝 (lift x), (e' y).2.2 ∈ O :=
      (continuous_snd.snd.continuousAt.comp (e'.continuousAt he'.lift_mem_source)).eventually
        (hO.mem_nhds (mem_of_eq_of_mem h0' hsO))
    filter_upwards [h2, h2', hjp, hxe, hxe'] with y hy hy' hj hye hye'
    exact hinj hy hy' ((congrArg (fun q => q.2.2) (he.proj_apply hye)).trans
      (hj.1.trans (congrArg (fun q => q.2.2) (he'.proj_apply hye')).symm))
  have h2 : ∀ᶠ y in 𝓝 (lift x), W y = W' y := by
    filter_upwards [isOpen_regular.mem_nhds hr, hjp, hxe, hxe'] with y hyr hj hye hye'
    rw [(he.apply_eq hye (.inr hyr)).1, (he'.apply_eq hye' (.inr hyr)).1,
      hj.2 (lift_mem_regular_iff.2 hyr)]
  refine PiLp.ext fun i => sub_eq_zero.1
    (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie ?_ fun v => ?_)
  · rw [Quaternion.re_sub, h.re_eq_zero, h'.re_eq_zero, sub_zero]
  obtain ⟨f, hf, h3⟩ := exists_deriv_eq_zero hG (lift (j x).2.2) (W (lift x) v)
  have h4 := he.isBundleMap.deriv_comp i he.lift_mem_source (h3 _ h0).1
  have h4' := he'.isBundleMap.deriv_comp i he'.lift_mem_source (h3 _ h0').1
  have h5 : (fun y => (W y).symm (f (e y).2.2)) =ᶠ[𝓝 (lift x)]
      fun y => (W' y).symm (f (e' y).2.2) := by
    filter_upwards [h1, h2] with y hy hy'
    rw [hy, hy']
  rw [InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h5 i, h4'] at h4
  simp only [(h3 _ h0).2, (h3 _ h0').2, smul_zero, Finset.sum_const_zero, map_zero, zero_sub, h0,
    h0', hf, h2.self_of_nhds, LinearIsometryEquiv.symm_apply_apply, neg_inj] at h4
  have h6 := (he.apply_eq he.lift_mem_source (mem_insert _ _)).2.2
  have h6' := (he'.apply_eq he'.lift_mem_source (mem_insert _ _)).2.2
  rw [proj_lift] at h6 h6'
  rw [Ring.lie_def, Ring.lie_def] at h4
  rw [← h6, ← h6', Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, h4, sub_self]

/-- **The connection which a map to the product of the plane and a flat bundle gives** only depends
on the part of the map in the flat bundle and on the isomorphisms of the fibres at regular
points. -/
theorem shift_eq_of_flat (hG : ∀ i j x, G.curvature 0 i j x = 0)
    (h : F.IsBundleMap G.cylinder.cylinder j U B b)
    (h' : F.IsBundleMap G.cylinder.cylinder j' U' B' b') (hx : x ∈ j.source) (hx' : x ∈ j'.source)
    (hj : ∀ᶠ y in 𝓝 x, (j y).2.2 = (j' y).2.2 ∧
      (lift y ∈ (regular : Set (Cover I' X)) → U y = U' y)) : b x = b' x := by
  have h1 := OrbifoldSpace.eq_of_eventually_regular (h.isSmoothAt_shift hx).continuousAt
    (h'.isSmoothAt_shift hx').continuousAt ?_
  · rw [InstantonKnot.MetricBundle.read, InstantonKnot.MetricBundle.read, Function.comp_apply,
      Function.comp_apply, proj_lift] at h1
    exact (LinearIsometryEquiv.injective _) h1
  · have h2 := (continuous_proj.tendsto' (lift x : Cover I' X) x (proj_lift x)).eventually
      ((j.open_source.eventually_mem hx).and ((j'.open_source.eventually_mem hx').and
        hj.eventually_nhds))
    filter_upwards [h2] with y hy hr
    rw [InstantonKnot.MetricBundle.read, InstantonKnot.MetricBundle.read, Function.comp_apply,
      Function.comp_apply,
      eq_of_flat_of_regular hG h h' hy.1 hy.2.1 hy.2.2 (lift_mem_regular_iff.2 hr)]

end FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap
