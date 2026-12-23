/-
Vertical ends, parametrisations kept.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Straighten

/-!
# Straight ends with parametrisations

The push that makes the ends of an upward oriented tangle vertical moves its parametrisations
along.

## Main results

* `FurtherTheory.TangleClosure.exists_straight_ends_carried`: vertical ends.
-/

open Set Metric Topology Filter
open scoped ContDiff

noncomputable section

namespace FurtherTheory

namespace TangleClosure

open Knot FloerLinks.GrigsbyNi

/-- **Vertical ends.**  An upward oriented tangle is carried, parametrisations included, by an
isotopy fixing the boundary to one with the same end points and vertical ends. -/
theorem exists_straight_ends_carried {n c : ℕ} (T : BalancedTangle n c) (hT : T.IsUpwardOriented) :
    ∃ T' : BalancedTangle n c, T.IsCarriedRelBoundary T' ∧ T'.IsUpwardOriented ∧
      (∀ i, T'.arc i 0 = T.arc i 0 ∧ T'.arc i 1 = T.arc i 1) ∧
      ∀ i, (∀ᶠ s in 𝓝 (0 : ℝ), (T'.arc i s).1 = (T'.arc i 0).1) ∧
        ∀ᶠ s in 𝓝 (1 : ℝ), (T'.arc i s).1 = (T'.arc i 1).1 := by
  obtain ⟨g, K, hg, hev⟩ := exists_push T hT
  obtain ⟨T', -, harc, hcirc⟩ := hg.exists_pushed T
  have hcarried : T.IsCarriedRelBoundary T' :=
    ⟨fun q => pushMap g q.2 q.1, ⟨hg.contDiff_pushMap_prod.contDiffOn,
      fun u hu => hg.isCylinderDiffeomorphism (abs_le.2 ⟨by linarith [hu.1], hu.2⟩),
      fun x _ => by simp [pushMap], fun u _ x hx => hg.pushMap_eq_self hx u⟩,
      fun i t _ => harc i t, hcirc⟩
  have hend : ∀ i (b : Bool), T'.arc i (bif b then 1 else 0) = T.arc i (bif b then 1 else 0) :=
    fun i b => (harc i _).trans (Prod.ext (hev i b).self_of_nhds rfl)
  have hvert : ∀ i (b : Bool), ∀ᶠ s in 𝓝 (bif b then (1 : ℝ) else 0),
      (T'.arc i s).1 = (T'.arc i (bif b then 1 else 0)).1 := fun i b => by
    filter_upwards [hev i b] with s hs
    rw [harc, hs, hend]
  exact ⟨T', hcarried,
    fun i => ⟨by rw [show T'.arc i 0 = T.arc i 0 from hend i false]; exact (hT i).1,
      by rw [show T'.arc i 1 = T.arc i 1 from hend i true]; exact (hT i).2⟩,
    fun i => ⟨hend i false, hend i true⟩, fun i => ⟨hvert i false, hvert i true⟩⟩

end TangleClosure

end FurtherTheory
