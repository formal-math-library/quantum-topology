/-
Functions on the ends of an orbifold, and gauge transformations of the slices as ones of the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationCurvature

/-!
# Gauge transformations which do not depend on the time

Functions on the ends of an orbifold are combined to one function on the orbifold.  A gauge
transformation of the slice of an end is one of the end, and the transforms of connections which do
not depend on the time are those of the slice.

## Main results

* `FurtherProofs.Orbifold.IsEndSystem.exists_map_eq_apply`: functions on the ends as one function
  on the orbifold.
* `FurtherProofs.Orbifold.QuaternionBundle.End.gaugeTransform_map_eq`: transforms of connections
  which do not depend on the time.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

/-- Functions on the ends as one function on the orbifold. -/
theorem IsEndSystem.exists_map_eq_apply {n : ℕ} {T : MetricFrame I M (n + 1)} {κ : Type*}
    {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ) {V : Type*} [Inhabited V]
    (f : ∀ k, ℝ × (Φ k).Slice → V) :
    ∃ v : M → V, ∀ k, ∀ p ∈ (Φ k).map.source, v ((Φ k).map p) = f k p := by
  classical
  refine ⟨fun x => if hx : ∃ k, x ∈ (Φ k).map.target then
    f hx.choose ((Φ hx.choose).map.symm x) else default, fun k p hp => ?_⟩
  have h1 : ∀ l, (Φ k).map p ∈ (Φ l).map.target → f l ((Φ l).map.symm ((Φ k).map p)) = f k p :=
    fun l hl => by
      obtain rfl : l = k := by_contra fun hlk =>
        disjoint_left.1 (h.disjoint hlk) hl ((Φ k).map.map_source hp)
      rw [(Φ l).map.left_inv hp]
  have h2 : ∃ l, (Φ k).map p ∈ (Φ l).map.target := ⟨k, (Φ k).map.map_source hp⟩
  exact (dif_pos h2).trans (h1 _ h2.choose_spec)

namespace QuaternionBundle.End

variable [I.Boundaryless] [J.Boundaryless] [MeasurableSpace E'] [BorelSpace E']
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace} (e : F.End J)
  {a : e.toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {g : e.toEnd.Slice → ℍ[ℝ]} {v : M → ℍ[ℝ]}
  {p : ℝ × e.toEnd.Slice}

/-- A gauge transformation of the slice as one of the end. -/
theorem isSmoothAt_of_eventuallyEq (hp : p ∈ e.toEnd.map.source) (hg : e.bundle.IsSmooth g)
    (hv : v ∘ e.toEnd.map =ᶠ[𝓝 p] fun q => g q.2) : F.IsSmoothAt v (e.toEnd.map p) := by
  have h1 : e.bundle.toMetricBundle.cylinder.IsSmooth fun q : ℝ × e.toEnd.Slice => g q.2 :=
    fun k => (hg k).comp contMDiff_snd.contMDiffOn fun _ hq => hq
  exact (e.isIdentification.isSmoothAt_comp_iff hp).1 ((h1.isSmoothAt p).congr_of_eventuallyEq hv)

/-- The transform of a connection which does not depend on the time. -/
theorem gaugeTransform_map_eq (hp : p ∈ e.toEnd.map.source) (hg : e.bundle.IsSmooth g)
    (hv : v ∘ e.toEnd.map =ᶠ[𝓝 p] fun q => g q.2) (hA : A (e.toEnd.map p) = liftForm (a p.2)) :
    F.gaugeTransform v A (e.toEnd.map p) = liftForm (e.bundle.gaugeTransform g a p.2) := by
  have h1 : e.bundle.toMetricBundle.cylinder.IsSmooth fun q : ℝ × e.toEnd.Slice => g q.2 :=
    fun k => (hg k).comp contMDiff_snd.contMDiffOn fun _ hq => hq
  have h2 := fun i => (e.isIdentification.deriv_comp hp
    (e.isSmoothAt_of_eventuallyEq hp hg hv).isDiffAt i).symm.trans
      (MetricBundle.deriv_congr_of_eventuallyEq hv i)
  have h3 : v (e.toEnd.map p) = g p.2 := hv.self_of_nhds
  ext i : 1
  rw [gaugeTransform_apply, hA, h2, h3]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [MetricBundle.cylinder_deriv_zero (h1.isSmoothAt p).isDiffAt]
    simp [InstantonKnot.liftForm]
  · rw [MetricBundle.cylinder_deriv_succ (h1.isSmoothAt p).isDiffAt]
    exact (e.bundle.gaugeTransform_apply g a p.2 i).symm

end QuaternionBundle.End

end FurtherProofs.Orbifold
