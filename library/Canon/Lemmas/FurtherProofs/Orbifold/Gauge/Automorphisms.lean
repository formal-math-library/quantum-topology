/-
Automorphisms of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.QuaternionTrace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stabilizer
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapChange
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentityLifts
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Connected

/-!
# Automorphisms of bundles over orbifolds

If an automorphism of a bundle of quaternion algebras over an orbifold keeps a connection, then its
trace is locally constant, and so it is the identity on an open and closed set.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.isLocallyConstant_trace`: the trace of a
  parallel automorphism.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.isClopen_eq_refl`: where it is the
  identity.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

/-- If the derivative of a linear map is a commutator, then that of its trace is zero. -/
private theorem frameDeriv_trace_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {ι : Type*} (e : ι → (x : M) → TangentSpace I x) (i : ι) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : M → V →L[ℝ] V} {x : M}
    (hS : MDifferentiableAt I 𝓘(ℝ, V →L[ℝ] V) S x) {a : V →ₗ[ℝ] V}
    (h : ∀ v, frameDeriv e i (fun y => S y v) x = S x (a v) - a (S x v)) :
    frameDeriv e i (fun y => LinearMap.trace ℝ V (S y)) x = 0 := by
  let τ : (V →L[ℝ] V) →L[ℝ] ℝ :=
    (LinearMap.trace ℝ V ∘ₗ ContinuousLinearMap.coeLM ℝ).toContinuousLinearMap
  refine (frameDeriv_clm_apply e i τ hS).trans ?_
  have h1 : ((frameDeriv e i S x : V →L[ℝ] V) : V →ₗ[ℝ] V) =
      (S x : V →ₗ[ℝ] V) * a - a * (S x : V →ₗ[ℝ] V) := LinearMap.ext fun v =>
    (InstantonKnot.frameDeriv_fun_apply_const e i hS v).symm.trans (h v)
  refine (congrArg (LinearMap.trace ℝ V) h1).trans ?_
  rw [map_sub, LinearMap.trace_mul_comm, sub_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- A function on the manifold over an orbifold is constant near a point if its derivatives vanish
at the regular points. -/
private theorem eventually_eq_of_regular (T : MetricFrame I X n) {t : Cover I X → ℝ} {x : Cover I X}
    (ht : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ t y)
    (h : ∀ᶠ y in 𝓝 x, y ∈ regular → ∀ i, frameDeriv T.cover.frame i t y = 0) :
    ∀ᶠ y in 𝓝 x, t y = t x := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨O, hO', hO, hxO, hOc⟩ := PropertyP.exists_isOpen_isPreconnected (I := I) (ht.and h)
  let F := InstantonKnot.MetricBundle.trivial T.cover ℝ
  have h1 (y) (hy : y ∈ O) (i : Fin n) : frameDeriv T.cover.frame i t y = 0 := by
    have h2 : F.forms.IsSmoothAt (F.gradient t) y :=
      InstantonKnot.MetricBundle.IsSmoothAt.gradient (F := F) (hO' hy).1
    have h3 := OrbifoldSpace.eq_of_eventually_regular h2.continuousAt
      (continuousAt_const (y := 0)) ?_
    · have h4 := (LinearIsometryEquiv.map_eq_zero_iff _).1 h3
      exact (InstantonKnot.MetricBundle.deriv_trivial i t y).symm.trans
        (congrArg (fun a : PiLp 2 fun _ : Fin n => ℝ => a i) h4)
    · filter_upwards [hO.mem_nhds hy] with z hz hr
      refine (LinearIsometryEquiv.map_eq_zero_iff _).2 (PiLp.ext fun i => ?_)
      exact (InstantonKnot.MetricBundle.deriv_trivial i t z).trans ((hO' hz).2 hr i)
  have h2 (y) (hy : y ∈ O) : MDifferentiableAt I 𝓘(ℝ) t y := (hO' hy).1.mdifferentiableAt (by simp)
  filter_upwards [hO.mem_nhds hxO] with y hy
  have h3 := InstantonKnot.MetricBundle.norm_eq_of_deriv_eq_zero (F := F) (f := fun z => t z - t x)
    hO hOc (fun z hz => (h2 z hz).sub mdifferentiableAt_const) (fun z hz i => ?_) hy hxO
  · rw [sub_self, norm_zero, norm_eq_zero] at h3
    exact sub_eq_zero.1 h3
  · refine (InstantonKnot.MetricBundle.deriv_trivial i _ z).trans ?_
    have h4 := frameDeriv_fun_add T.cover.frame i (h2 z hz) (mdifferentiableAt_const (c := -t x))
    rw [h1 z hz, frameDeriv_fun_const, add_zero] at h4
    exact h4

variable {F : QuaternionBundle T} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The trace of an automorphism which keeps the reference connection. -/
private theorem isLocallyConstant_trace_symm (h : F.IsBundleMap F (.refl X) U (fun _ => 1) 0) :
    IsLocallyConstant fun x => LinearMap.trace ℝ ℍ[ℝ] (U x).symm.toLinearEquiv := by
  -- the trace at the regular points near a point
  have h1 (x : X) : ∀ᶠ y in 𝓝 x, lift y ∈ (regular : Set (Cover I X)) →
      LinearMap.trace ℝ ℍ[ℝ] (U y).symm.toLinearEquiv =
        LinearMap.trace ℝ ℍ[ℝ] (U x).symm.toLinearEquiv := by
    obtain ⟨e, W, C, c, he⟩ := h.exists_lift (x := x) trivial
    set l := T.cover.index (lift x)
    let φ (v : ℍ[ℝ]) (z : Cover I X) : ℍ[ℝ] := (F.cover.turn l z).symm v
    let S (y : Cover I X) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ((F.cover.turn l (e y)).symm.trans
      ((W y).symm.trans (F.cover.turn l y))).toContinuousLinearEquiv
    have h1 : ∀ᶠ y in 𝓝 (lift x : Cover I X), y ∈ e.source ∧ y ∈ T.cover.source l ∧ e y = y := by
      filter_upwards [e.open_source.mem_nhds he.lift_mem_source,
        he.toIsLift.eventuallyEq_id he.derivMatrix_eq,
        (T.cover.isOpen_source l).mem_nhds (T.cover.mem_source_index _)] with y h1 h2 h3
      exact ⟨h1, h3, h2⟩
    have hφ {z : Cover I X} (hz : z ∈ T.cover.source l) (v : ℍ[ℝ]) :
        F.cover.IsSmoothAt (φ v) z :=
      (InstantonKnot.MetricBundle.isSmoothAt_iff hz).2 ((contMDiffAt_const
        (c := v)).congr_of_eventuallyEq (.of_forall fun _ =>
          (F.cover.turn l _).apply_symm_apply v))
    -- the maps in the gauge
    have h2 : ∀ᶠ y in 𝓝 (lift x : Cover I X), ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ S y :=
      h1.mono fun y ⟨hy, hl, hey⟩ => InstantonKnot.contMDiffAt_clm_of_apply fun v =>
        (InstantonKnot.MetricBundle.isSmoothAt_iff hl).1
          (he.isBundleMap.isSmoothAt_comp hy (hφ (hey.symm ▸ hl) v))
    have h3 : ∀ᶠ y in 𝓝 (lift x : Cover I X), y ∈ regular → ∀ i,
        frameDeriv T.cover.frame i (fun y => LinearMap.trace ℝ ℍ[ℝ] (S y)) y = 0 := by
      filter_upwards [h1, h2] with y ⟨hy, hl, hey⟩ hS hr i
      refine frameDeriv_trace_eq_zero _ i (hS.mdifferentiableAt (by simp))
        (a := F.cover.form l i y) fun v => ?_
      have h4 := he.isBundleMap.deriv_comp i hy (hey.symm ▸ (hφ hl v).isDiffAt)
      have h5 := InstantonKnot.MetricBundle.turn_deriv hl
        (he.isBundleMap.isSmoothAt_comp hy (hey.symm ▸ hφ hl v)).isDiffAt i
      have h6 := InstantonKnot.MetricBundle.turn_deriv hl (hφ hl v).isDiffAt i
      have h7 : F.cover.read l (φ v) = fun _ => v :=
        funext fun z => (F.cover.turn l z).apply_symm_apply v
      obtain ⟨-, h8, h9⟩ := he.apply_eq hy (.inr hr)
      rw [h7, frameDeriv_fun_const, zero_add] at h6
      have h10 : F.onCover.deriv i (fun y => (W y).symm (φ v (e y))) y =
          (W y).symm (F.onCover.deriv i (φ v) (e y)) := by
        refine h4.trans ?_
        rw [h8, h9]
        simp [Matrix.one_apply, Ring.lie_def]
      rw [h10] at h5
      refine eq_sub_of_add_eq (h5.symm.trans
        (congrArg (fun q => F.cover.turn l y ((W y).symm q)) ?_))
      rw [← h6, hey]
      exact ((F.cover.turn l y).symm_apply_apply _).symm
    have h4 := eventually_eq_of_regular T (h2.mono fun y hy =>
      (LinearMap.trace ℝ ℍ[ℝ] ∘ₗ
        ContinuousLinearMap.coeLM ℝ).toContinuousLinearMap.contMDiff.contMDiffAt.comp y hy) h3
    have h5 {y : Cover I X} (hy : e y = y) (hy' : W y = U (proj y)) :
        LinearMap.trace ℝ ℍ[ℝ] (S y) =
          LinearMap.trace ℝ ℍ[ℝ] (U (proj y)).symm.toLinearEquiv := by
      have h5 : (S y : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) =
          (F.cover.turn l y).toLinearEquiv.conj (U (proj y)).symm.toLinearEquiv := by
        refine LinearMap.ext fun v => ?_
        show F.cover.turn l y ((W y).symm ((F.cover.turn l (e y)).symm v)) = _
        rw [hy, hy']
        rfl
      rw [h5, LinearMap.trace_conj']
    have h6 := h5 he.apply_lift (he.apply_eq he.lift_mem_source (mem_insert _ _)).1
    rw [proj_lift] at h6
    rw [← h6, ← proj_lift (I := I) x, ← map_proj_nhds, eventually_map]
    filter_upwards [h1, h4] with y ⟨hy, hl, hey⟩ hyt hr
    rw [lift_mem_regular_iff] at hr
    rw [proj_lift, ← hyt, h5 hey (he.apply_eq hy (.inr hr)).1]
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [(h1 x).eventually_nhds] with y hy
  have h2 : ∃ᶠ z in 𝓝 y, lift z ∈ (regular : Set (Cover I X)) := by
    rw [← proj_lift (I := I) y, ← map_proj_nhds, frequently_map]
    exact (mem_closure_iff_frequently.1 (dense_regular (lift y))).mono fun z hz =>
      lift_mem_regular_iff.2 hz
  obtain ⟨z, hz, hz1, hz2⟩ := (h2.and_eventually (hy.and (h1 y))).exists
  exact (hz2 hz).symm.trans (hz1 hz)

variable (h : F.IsBundleMap F (.refl X) U (fun _ => 1) b) {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  (hA : F.IsConnection A)
  (hUA : ∀ x, formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x = A x)
include h hA hUA

/-- **The trace of a parallel automorphism** is locally constant. -/
theorem IsBundleMap.isLocallyConstant_trace :
    IsLocallyConstant fun x => LinearMap.trace ℝ ℍ[ℝ] (U x).toLinearEquiv := by
  have h1 : (F.recentre hA.1).IsBundleMap (F.recentre hA.1) (.refl X) (fun x => (U x).symm)
      (fun _ => 1) 0 := by
    have h2 := ((h.recentre hA).symm
      (MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive).recentre hA
    simp only [inv_one] at h2
    convert h2 using 1
    · rfl
    · rfl
    · funext x
      exact (neg_add_eq_zero.2 (congrArg (formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]))
        ((add_comm _ _).trans (hUA x)))).symm
  exact isLocallyConstant_trace_symm h1

/-- **Parallel automorphisms** are the identity on an open and closed set. -/
theorem IsBundleMap.isClopen_eq_refl : IsClopen {x | U x = .refl ℝ ℍ[ℝ]} := by
  have h1 := (h.isLocallyConstant_trace hA hUA).isClopen_fiber 4
  simpa only [InstantonKnot.trace_eq_four_iff] using h1

end FurtherProofs.Orbifold.QuaternionBundle
