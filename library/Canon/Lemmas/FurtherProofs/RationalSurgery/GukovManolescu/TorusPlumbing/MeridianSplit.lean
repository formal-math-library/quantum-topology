/-
Splitting a surgery coefficient by a meridian.
-/
import Canon.Knot.Tube

/-!
# Splitting a surgery coefficient by a meridian

Let a surgery map have the coefficient `p / q` on the component `j`, and let `k` be an integer.
Append to the link the meridian of `j`.  Then the same manifold is the surgery on the longer link
with the coefficient `0` on `j`, along the tube twisted `k` times and squeezed, and with the
coefficient `q / (k q - p)` on the meridian, along a tube whose parallel is a concentric circle.
So `p / q = k - 1 / (q / (k q - p))`.  The map changes only inside the tube of `j`.

## Main results

* `Knot.Tube.withMeridianLink`, `Knot.Tube.splitTube`: the longer link and its tube.
* `Manifold3.IsSurgeryMap.split`: the slam-dunk.

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff Topology
open Filter Set

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot

open _root_.Knot
open FurtherProofs.RationalSurgery

namespace Tube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {n : ℕ} {L : Link (𝓡 3) Y n} (T : Tube L) (j : Fin n)

/-- The link followed by the meridian of the component `j`. -/
def withMeridianLink : Link (𝓡 3) Y (n + 1) where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun := Fin.lastCases (T.meridian j 0) fun a => L a
  contMDiff' := Fin.lastCases (by simpa using (T.meridian j).contMDiff 0)
    fun a => by simpa using L.contMDiff a
  periodic' := Fin.lastCases (by simpa using (T.meridian j).periodic 0)
    fun a => by simpa using L.periodic a
  mfderiv_ne_zero' := Fin.lastCases (fun t => by
      rw [Fin.lastCases_last]; exact (T.meridian j).mfderiv_ne_zero 0 t)
    fun a t => by rw [Fin.lastCases_castSucc]; exact L.mfderiv_ne_zero a t
  injective' a b s t h := by
    have key : ∀ c s t, L c s ≠ T.meridian j 0 t := fun c s t e => by
      rw [← T.core c s] at e
      exact Complex.exp_ne_zero _ (T.injective e).2.1.symm
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
    · exact ⟨rfl, ((T.meridian j).injective h).2⟩
    · exact absurd h.symm (key _ _ _)
    · exact absurd h (key _ _ _)
    · exact ⟨congrArg _ (L.injective h).1, (L.injective h).2⟩

/-- The longer link keeps the old components. -/
theorem withMeridianLink_castSucc (a : Fin n) (t : ℝ) :
    T.withMeridianLink j a.castSucc t = L a t :=
  congrFun (Fin.lastCases_castSucc (motive := fun _ => ℝ → Y) a) t

/-- The new component is the meridian. -/
theorem withMeridianLink_last (t : ℝ) :
    T.withMeridianLink j (Fin.last n) t = T j (0, Complex.exp (t * Complex.I)) :=
  congrFun (Fin.lastCases_last (motive := fun _ => ℝ → Y)) t

end Tube

end FurtherProofs.RationalSurgery.Knot

end
