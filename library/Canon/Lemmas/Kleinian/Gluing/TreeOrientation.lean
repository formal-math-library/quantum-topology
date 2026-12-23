/-
The orientation behaviour of the representation given by a solution of a gluing problem.
-/
import Canon.Lemmas.Hyperbolic.OrientationSign
import Canon.Lemmas.Kleinian.Gluing.TreeRepresentation

/-!
# Orientation in a representation along a tree

A representation which is conjugate to the deformed groups on the stabilisers of the vertices and
to the gluing isometries across the edges has the orientation behaviour of the given groups: a
character that is the orientation character on the stabilisers and trivial on the elements
crossing the edges is that of the representation, whatever the orientations of the conjugating
isometries.

## Main results

* `Kleinian.Gluing.GluingData.IsTreeModel.mem_orientationPreserving_iff`
-/

open Hyperbolic

noncomputable section

namespace Kleinian.Gluing.GluingData.IsTreeModel

variable {I J : Type*} {𝒢 : GluingData I J} {W V : Type*} [Group W] [MulAction W V]
  {T : SimpleGraph V} {ι : ∀ i, 𝒢.G i →* W} {t : J → W} {v : I → V} {N : Subgroup W}

/-- **Orientation along a tree.** A character of the group which gives the orientation on every
vertex group and is trivial on the crossing elements gives that of the representation. -/
theorem mem_orientationPreserving_iff (hM : 𝒢.IsTreeModel T ι t v N)
    (hC : IsComplete 𝒢 T ι t v) (sol : 𝒢.Solution)
    {φ : W →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {cj : I → UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hstab : ∀ i g, φ (ι i g) = cj i * sol.ρ i g * (cj i)⁻¹)
    (hmove : ∀ j, φ (t j)⁻¹ =
      cj (𝒢.piece j) * sol.s (𝒢.τ j) * (cj (𝒢.piece (𝒢.τ j)))⁻¹)
    (χ : W →* ℤˣ)
    (hr : ∀ i (g : 𝒢.G i),
      (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving ↔ χ (ι i g) = 1)
    (hχ : ∀ j, χ (t j) = 1) (w : W) : φ w ∈ orientationPreserving ↔ χ w = 1 := by
  set s := (orientationSign.comp φ) * χ with hs
  have hsv : ∀ w, s w = orientationSign (φ w) * χ w := fun _ => rfl
  have hst : ∀ i (g : 𝒢.G i), s (ι i g) = 1 := fun i g => by
    have h : orientationSign (sol.ρ i g) = 1 ↔ χ (ι i g) = 1 := by
      rw [orientationSign_eq_one_iff, sol.orientation, hr]
    rw [hsv, hstab, map_mul, map_mul, map_inv, mul_right_comm (orientationSign (cj i)),
      mul_inv_cancel, one_mul]
    rcases Int.units_eq_one_or (χ (ι i g)) with hw | hw
    · rw [h.2 hw, hw, one_mul]
    · have h₁ : orientationSign (sol.ρ i g) = -1 :=
        (Int.units_eq_one_or _).resolve_left fun h' => by simp [h.1 h'] at hw
      rw [h₁, hw, Int.units_mul_self]
  have hmv : ∀ j, s (t j)⁻¹ * orientationSign (cj (𝒢.piece (𝒢.τ j))) =
      orientationSign (cj (𝒢.piece j)) := fun j => by
    rw [hsv, hmove, map_inv χ, hχ, inv_one, mul_one, map_mul, map_mul, map_inv,
      inv_mul_cancel_right, orientationSign_eq_one_iff.2 (sol.s_orientation _), mul_one]
  have same : ∀ {x} {i i' : I} {a a' : W}, a • v i = x → a' • v i' = x →
      s a * orientationSign (cj i) = s a' * orientationSign (cj i') := by
    intro x i i' a a' ha ha'
    obtain rfl := hC.eq_of_smul_eq i i' (a'⁻¹ * a) (by rw [mul_smul, ha, inv_smul_eq_iff, ha'])
    obtain ⟨g, hg⟩ := hC.exists_eq i (a'⁻¹ * a)
      (by rw [mul_smul, ha, inv_smul_eq_iff, ha'])
    have h1 := hst i g
    rw [hg, map_mul, map_inv, inv_mul_eq_one] at h1
    rw [h1]
  suffices key : ∀ {x y} (_ : T.Walk x y) {i i' : I} {a a' : W},
      a • v i = x → a' • v i' = y →
      s a * orientationSign (cj i) = s a' * orientationSign (cj i') by
    obtain ⟨x⟩ := hM.isTree.connected.nonempty
    obtain ⟨i, -, -⟩ := hC.exists_vert x
    obtain ⟨p⟩ := hM.isTree.connected.preconnected (v i) (w • v i)
    have h := key p (one_smul W _) rfl
    rw [map_one, one_mul, right_eq_mul, hsv] at h
    rw [← orientationSign_eq_one_iff, mul_eq_one_iff_eq_inv.1 h, inv_eq_one]
  intro x y p
  induction p with
  | nil => exact same
  | @cons x z y hxz _ ih =>
    intro i i' a a' ha ha'
    obtain ⟨j, h, hx, hz⟩ := hC.exists_edge x z hxz
    rw [same ha hx, ← ih (a := h * (t j)⁻¹) (i := 𝒢.piece (𝒢.τ j))
      (by rw [mul_smul, hz]) ha', map_mul, mul_assoc, hmv]

end Kleinian.Gluing.GluingData.IsTreeModel
