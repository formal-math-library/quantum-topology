/-
The integrals that define the operators of surfaces and of a point on instanton homology exist.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.OfficialSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.OperatorMatrices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceSign

/-!
# The integrals of the operators

The entries of the operators of surfaces and of a point on instanton homology are integrals of
classes over moduli spaces of trajectories.  Each of them exists and is unique, for all data of a
closed three-manifold.

## Main definition

* `InstantonFloer.Admissible.OrientationData.slice`: the data as a slice of a cylinder.

## Main results

* `InstantonFloer.Admissible.OrientationData.existsUnique_surfaceIntegral`: **surfaces**.
* `InstantonFloer.Admissible.OrientationData.existsUnique_pointIntegral`: **points**.
-/

open scoped Manifold ContDiff
open FurtherProofs.InstantonKnot

noncomputable section

namespace InstantonFloer.Admissible.OrientationData

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w}
  (d : OrientationData a) (e : Nonempty (Closed.OrientedFrame o)) (x y : a.CriticalClass)

/-- The data of the instanton homology of a closed three-manifold as a slice of a cylinder. -/
def slice : FloerSlice :=
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  let R := a.isAdmissible.choose
  let A : Marked :=
    { Y := M
      orientation := o
      surface := R.map
      contMDiff_surface := R.2.2.1
      norm_surface := R.2.2.2.1
      regular_surface := R.2.2.2.2
      grading := R.map
      contMDiff_grading := R.2.2.1
      norm_grading := R.2.2.2.1
      curve := w
      isTransverseCurve := a.isAdmissible.choose_spec.1
      odd_ncard := R.2.1 ▸ a.isAdmissible.choose_spec.2
      genus := 0 }
  .ofData (A := A) (a := a) d (d.exists_isParity a.isAdmissible.choose_spec.1).choose_spec e

include e

variable [T2Space M] [CompactSpace M]

/-- **The class of a surface** has exactly one integral over the moduli space of trajectories
between two generators. -/
theorem existsUnique_surfaceIntegral (R : FibreSurface (𝓡 3) M) :
    ∃! r, d.IsClassIntegral x y (IsSurfaceClassValue a.metric (d.rep x).bundle o R) r := by
  obtain ⟨-, σ, ρ, -, h, η, d', τ, ho, hc⟩ := (d.slice e).exists_isOfficial
  obtain ⟨s, rfl⟩ := (d.slice e).classEquiv.surjective x
  obtain ⟨t, rfl⟩ := (d.slice e).classEquiv.surjective y
  obtain ⟨r, -, h1, h2⟩ := ho.isClassIntegral_dualForm hc h.2.isInvariant ⟨R.2.2.1, R.2.2.2.1⟩ s t
  exact ⟨_, h1, h2⟩

/-- **The class of a point** has exactly one integral over the moduli space of trajectories between
two generators. -/
theorem existsUnique_pointIntegral :
    ∃! r, d.IsClassIntegral x y (IsPointClassValue a.metric (d.rep x).bundle o) r := by
  obtain ⟨-, σ, ρ, -, h, η, d', τ, ho, hc⟩ := (d.slice e).exists_isOfficial
  obtain ⟨s, rfl⟩ := (d.slice e).classEquiv.surjective x
  obtain ⟨t, rfl⟩ := (d.slice e).classEquiv.surjective y
  obtain ⟨r, -, h1, h2⟩ := ho.isClassIntegral_point hc h.2.isInvariant s t
  exact ⟨_, h1, h2⟩

end InstantonFloer.Admissible.OrientationData
