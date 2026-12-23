import Canon.Lemmas.FloerTheory.PoincareTopology.TwistBlocks
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.PoincareTopology.Proofs.Tube

/-!
# Moving twists between the components of the key chain

With blocks on the surgery, a turn of the fibre coordinate moves whole twists from the third
coefficient to the first.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.PoincareTopology.isOrientedDehnSurgery_keyChain_shift`: the
  same manifold. -/

open scoped Manifold ContDiff

open Set Metric Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.PoincareTopology

open _root_.FloerTheory _root_.FloerTheory.PoincareTopology

/-- **The shift of the coefficients on the key chain.**  The coefficient `p₀ / q₀` gains `k` and
the inverse of the coefficient `p₂ / q₂` gains `k`. -/
theorem isOrientedDehnSurgery_keyChain_shift {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {p q : Fin 3 → ℤ} (k : ℤ)
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) KeyChain.tube p q oY) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) KeyChain.tube ![p 0 + k * q 0, p 1, p 2]
      ![q 0, q 1, q 2 + k * p 2] oY := by
  have := h.1
  obtain ⟨-, -, -, -, r, s, -, -, -, -, -, -, hdet, -⟩ := id h
  obtain ⟨Z, _, _, _, _, _, oZ, ⟨B⟩⟩ := KeyChain.exists_seifertBlocks ![p 0, -q 1, -q 2]
    ![q 0, p 1, p 2] ![r 0, -s 1, -s 2] ![s 0, r 1, r 2] fun i => by
      have := hdet i
      fin_cases i <;> simp at this ⊢ <;> linarith
  obtain ⟨B'⟩ := blocks_twist B (k := ![-k, 0, k]) (by simp)
  have hZ : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) KeyChain.tube p q oZ := by
    convert PoincareFilling.isOrientedDehnSurgery_keyChain B using 1 <;>
      funext i <;> fin_cases i <;> simp
  obtain ⟨φ, hφ⟩ := hZ.exists_diffeomorph h
  refine isOrientedDehnSurgery_of_diffeomorph ?_ φ hφ
  convert PoincareFilling.isOrientedDehnSurgery_keyChain B' using 1 <;>
    funext i <;> fin_cases i <;> simp
  ring

end FurtherProofs.DInvariant.FloerTheory.PoincareTopology

end
