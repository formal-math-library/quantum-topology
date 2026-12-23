/-
Meridian circles of the unit circle at any angles, and the official key chain.
-/
import Canon.Lemmas.FurtherTheory.KeyChainDunk

/-!
# Key chains with keys at any places

`Knot.MeridianKeys.keys` is the unit circle with meridian circles at distinct angles, of any radii
below one and with shifted parameters.  The official `Knot.keyChain` has its keys at equal distances
and of radius `1/2`.  The two links are isotopic.

## Main results

* `Published3.Links.isotopicB_keys_keyChain`: the agreement.
-/

noncomputable section

namespace Published3.Links

open Knot MeridianKeys

/-- **Every link of keys is the official key chain**, up to an isotopy that keeps the order of the
components and their orientations. -/
theorem isotopicB_keys_keyChain {m : ℕ} {θ r : Fin m → ℝ} (c : Fin m → ℝ) (hθ : Apart θ)
    (hr : IsSmall r) : (keys θ r c hθ hr).IsotopicB (keyChain m) := by
  have h : Apart fun i : Fin m => 2 * Real.pi * (i : ℕ) / m := fun i j hij k hk =>
    hij (KeyChainRound.eq_of_angle_sub_eq (k := k) hk)
  have hr' : IsSmall fun _ : Fin m => (1 / 2 : ℝ) := fun _ => by norm_num
  rw [keyChain_eq_keys m h hr']
  exact (isotopicB_radii hθ hr hr').trans (FurtherTheory.KeyChain.isotopicB_keys_of_apart hθ h hr')

end Published3.Links
