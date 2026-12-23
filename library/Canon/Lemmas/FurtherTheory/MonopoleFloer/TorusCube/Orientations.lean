/-
Orientations of the reducible critical points on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.OrientedEdges
import Canon.MonopoleFloer.IntegralHomology

/-!
# Orientations of the sixteen critical classes

## Main results

* `TorusCube.nonempty_orientationData`: the sixteen critical classes can be oriented.
* `TorusCube.signedCount_eq_of_isCountOf`: the count of one class of trajectories.
-/

open scoped Manifold
open MonopoleFloer Manifold Manifold.FlatTorus
open SingularInstanton (Border)

noncomputable section

namespace FurtherTheory.TorusCube

/-- The count of one element with one sign. -/
theorem signedCount_singleton {α : Type*} {P : α} {R : α → ℤ → Prop} {ε : ℤ}
    (h : ∀ σ, R P σ ↔ σ = ε) : signedCount {P} R = ε := by
  have h1 : ∃! σ, R P σ := ⟨ε, (h ε).2 rfl, fun σ => (h σ).1⟩
  rw [signedCount, if_pos (Set.finite_singleton P), finsum_mem_singleton, dif_pos h1]
  exact (h _).1 h1.choose_spec.1

variable {ν : Fin 3 → ℝ} {β : ℝ}

/-- **The sixteen critical classes can be oriented.** -/
theorem nonempty_orientationData [i : MeasurableSpace (FlatTorus 3)] [BorelSpace (FlatTorus 3)]
    (h0 : HasRates ν β) :
    Nonempty (OrientationData isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)) := by
  obtain rfl : i = FlatTorus.instMeasurableSpace :=
    BorelSpace.measurable_eq.trans BorelSpace.measurable_eq.symm
  obtain ⟨r, f, h⟩ := exists_isOriented h0
  exact ⟨⟨contMDiff_torusFrame 0, torusFrame_ne_zero 0, r, fun a => (h a).1,
    fun a => .ofFraming (h a).2⟩⟩

variable (d : OrientationData isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β))

/-- Orientation data orient the critical classes. -/
theorem isOriented : IsOriented d.representative d.framing := d.isOrientation

/-- **The count of one class of trajectories** is its sign. -/
theorem signedCount_eq_of_isCountOf {S : Set (Set (ℝ → BlownUp (FlatTorus 3)))}
    {B : (ℝ → BlownUp (FlatTorus 3)) →
      Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)) → Prop}
    {a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)} {ε : ℤ}
    (h : IsCountOf d.representative d.framing S B a b ε) :
    signedCount S (d.IsSignOf B a b) = ε := by
  obtain ⟨P, rfl, h⟩ := h
  exact signedCount_singleton h

end FurtherTheory.TorusCube
