/-
Bundles over orbifolds with the same smooth sections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Paste

/-!
# Bundles with the same sections

Bundles over orbifolds may be compared along partial homeomorphisms without regard to their metrics
and connections.  A cylinder agrees with itself if the time is changed.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.AgreesAlong F' F j`: bundles with the same sections.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.AgreesAlong.prod`: changes of the time.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {X'' : Type*}
  [TopologicalSpace X''] [OrbifoldSpace I'' X''] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {T'' : MetricFrame I'' X'' n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- The partial homeomorphism `j` of orbifolds keeps the orientation and the smooth sections of the
bundles.  Nothing is said about metrics and connections. -/
structure AgreesAlong (F' : MetricBundle T' V) (F : MetricBundle T V)
    (j : OpenPartialHomeomorph X' X) : Prop where
  isPositive : T'.IsPositive T j
  isCovered : F'.IsCovered F j fun _ => .refl ℝ V

namespace AgreesAlong

variable {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}
  {j : OpenPartialHomeomorph X' X} {i : OpenPartialHomeomorph X'' X'}

theorem refl (F : MetricBundle T V) [FiniteDimensional ℝ V] : F.AgreesAlong F (.refl X) where
  isPositive x _ := ⟨_, isLift_refl x, contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn,
    fun y _ => ⟨1, by simp, fun i => by
      show mfderiv I I id y (T.cover.frame i y) =
        ∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l • T.cover.frame l y
      rw [mfderiv_id]
      simp [Matrix.one_apply]⟩⟩
  isCovered x _ := ⟨_, fun _ => .refl ℝ V, isLift_refl x,
    fun _ _ _ _ hk hl => F.cover.contMDiffAt_change hk hl, fun _ _ => rfl⟩

theorem trans (h : F''.AgreesAlong F' i) (h' : F'.AgreesAlong F j) :
    F''.AgreesAlong F (i.trans j) :=
  ⟨h.isPositive.trans h'.isPositive, by
    simpa only [LinearIsometryEquiv.trans_refl] using h.isCovered.trans h'.isCovered⟩

theorem symm [FiniteDimensional ℝ V] (h : F'.AgreesAlong F j) : F.AgreesAlong F' j.symm :=
  ⟨h.isPositive.symm, h.isCovered.symm⟩

/-- Part of a partial homeomorphism along which bundles agree. -/
theorem of_eqOn {j' : OpenPartialHomeomorph X' X} (h : F'.AgreesAlong F j)
    (hs : j'.source ⊆ j.source) (hj : EqOn j' j j'.source) : F'.AgreesAlong F j' := by
  have h1 {x} (hx : x ∈ j'.source) : j =ᶠ[𝓝 x] j' := by
    filter_upwards [j'.open_source.mem_nhds hx] with y hy using (hj hy).symm
  exact ⟨.of_forall fun x hx => ⟨j, hs hx, h1 hx, h.isPositive⟩,
    .of_forall fun x hx => ⟨_, .rfl, j, hs hx, h1 hx, h.isCovered⟩⟩

/-- A change of the time and a map of the slices. -/
theorem prod (h : F'.AgreesAlong F j) {τ : OpenPartialHomeomorph ℝ ℝ}
    (hτ : ContDiffOn ℝ ∞ τ τ.source) (hτ' : ContDiffOn ℝ ∞ τ.symm τ.target)
    (h0 : ∀ t ∈ τ.source, 0 < _root_.deriv τ t) : F'.cylinder.AgreesAlong F.cylinder (τ.prod j) :=
  ⟨h.isPositive.prod hτ hτ' h0, h.isCovered.prod hτ hτ'⟩

end AgreesAlong

end FurtherProofs.Orbifold.MetricBundle
