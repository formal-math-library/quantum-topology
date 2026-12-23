/-
Chains of self-maps of the ring and isotopies, on links beside the dotted circle.
-/
import Canon.Lemmas.Kirby.DualHandles.IsotopyStep
import Canon.Lemmas.Kirby.DualHandles.PagePoint
import Canon.Lemmas.Kirby.DualHandles.SquareAngle

/-!
# Chains

A link of `ℝ³` is dotted when its component `0` is the unit circle of the plane `z = 0` and the
others lie where `1/2 < r` on the sphere.  Two links are related when they are isotopic to dotted
links that a self-map of the ring carries into each other off the circle.  An isotopy between
dotted links is such a map, so the relation is transitive and only sees isotopy classes.

## Main definitions

* `Kirby.DualHandles.IsDotted`, `Kirby.DualHandles.Carries`, `Kirby.DualHandles.IsRingRelated`.

## Main results

* `Kirby.DualHandles.IsDotted.exists_carries`: isotopic dotted links.
* `Kirby.DualHandles.IsRingRelated.trans`, `Kirby.DualHandles.IsRingRelated.exists_carries`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.DualHandles

variable {n : ℕ}

/-- The component `0` is the unit circle, the others lie where `1/2 < r`. -/
structure IsDotted (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) : Prop where
  /-- The dotted component is the unit circle. -/
  circle : ∀ t, L 0 t = circlePt t
  /-- The other components lie where `1/2 < r`. -/
  half_lt : ∀ (i : Fin n) t, 1 / 2 < ‖zPart (ringSphere (L i.succ t))‖

/-- `Φ` carries the components after the first of `L` to those of `L'`. -/
def Carries (Φ : RingMap) (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) : Prop :=
  ∀ (i : Fin n) t, Φ (ringSphere (L i.succ t)) = ringSphere (L' i.succ t)

/-- The links are isotopic to dotted links that a self-map of the ring carries into each other. -/
def IsRingRelated (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) : Prop :=
  ∃ (L₀ L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) (Φ : RingMap),
    L.IsotopicB L₀ ∧ IsDotted L₀ ∧ Carries Φ L₀ L₁ ∧ IsDotted L₁ ∧ L₁.IsotopicB L'

/-- The sphere point of a point of space is the inverse stereographic image with the two complex
coordinates exchanged. -/
theorem ringSphere_eq_swapPairs (X : EuclideanSpace ℝ (Fin 3)) :
    ringSphere X = Manifold.swapPairs (Knot.stereoInv X : EuclideanSpace ℝ (Fin 4)) := by
  rw [ringSphere_eq_stereoInv, Manifold.swapPairs_apply]
  rfl

/-- The unit circle goes to the great circle. -/
theorem stereoInv_circlePt (t : ℝ) :
    Knot.stereoInv (circlePt t) = Knot.SphereTube.greatCircle 0 t := by
  refine Subtype.ext ?_
  have h : ‖circlePt t‖ ^ 2 = 1 := by
    rw [Knot.norm_sq_eq_sum_three]
    simp only [circlePt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [Knot.SphereTube.coe_greatCircle, Knot.stereoInv_apply, h]
  ext k
  fin_cases k <;> norm_num [circlePt]
  rfl

/-- The components after the first of a dotted link lie in the ring. -/
theorem IsDotted.mem_solidRing {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    (h : IsDotted L) (i : Fin n) (t : ℝ) : ringSphere (L i.succ t) ∈ solidRing :=
  (mem_ring_iff_of_half_le (h.half_lt i t).le).2 (norm_ringSphere _).le

/-- Isotopic dotted links are carried into each other by a self-map of the ring. -/
theorem IsDotted.exists_carries {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    (h : IsDotted L) (h' : IsDotted L') (hiso : L.IsotopicB L') :
    ∃ Φ : RingMap, Carries Φ L L' := by
  have hr := h.half_lt
  have hr' := h'.half_lt
  simp only [ringSphere_eq_swapPairs] at hr hr'
  obtain ⟨Φ, hΦ⟩ := RingMap.exists_of_isotopicB hiso.toSphere
    (fun t => by rw [Knot.Link.toSphere_apply, h.circle, stereoInv_circlePt])
    (fun t => by rw [Knot.Link.toSphere_apply, h'.circle, stereoInv_circlePt])
    (fun i t => by rw [Knot.Link.toSphere_apply]; exact hr i t)
    (fun i t => by rw [Knot.Link.toSphere_apply]; exact hr' i t)
  exact ⟨Φ, fun i t => by
    simpa only [Knot.Link.toSphere_apply, ringSphere_eq_swapPairs] using hΦ i t⟩

/-- The composite carries. -/
theorem Carries.trans {Φ Ψ : RingMap}
    {L L' L'' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    (h : Carries Φ L L') (h' : Carries Ψ L' L'') : Carries (Φ.trans Ψ) L L'' := fun i t => by
  show Ψ (Φ _) = _
  rw [h, h']

/-- The inverse carries back. -/
theorem Carries.symm {Φ : RingMap} {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    (h : Carries Φ L L') (hL : IsDotted L) : Carries Φ.symm L' L := fun i t => by
  rw [← h i t]
  exact Φ.left_inv _ (hL.mem_solidRing i t)

namespace IsRingRelated

variable {L L' L'' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}

/-- The relation is transitive. -/
theorem trans (h : IsRingRelated L L') (h' : IsRingRelated L' L'') : IsRingRelated L L'' := by
  obtain ⟨L₀, L₁, Φ, hiso, h₀, hΦ, h₁, hiso₁⟩ := h
  obtain ⟨M₀, M₁, Ψ, hiso', k₀, hΨ, k₁, hiso₂⟩ := h'
  obtain ⟨Θ, hΘ⟩ := h₁.exists_carries k₀ (hiso₁.trans hiso')
  exact ⟨L₀, M₁, (Φ.trans Θ).trans Ψ, hiso, h₀, (hΦ.trans hΘ).trans hΨ, k₁, hiso₂⟩

/-- The relation is symmetric. -/
theorem symm (h : IsRingRelated L L') : IsRingRelated L' L := by
  obtain ⟨L₀, L₁, Φ, hiso, h₀, hΦ, h₁, hiso₁⟩ := h
  exact ⟨L₁, L₀, Φ.symm, hiso₁.symm, h₁, hΦ.symm h₀, h₀, hiso.symm⟩

/-- The relation is kept by isotopies. -/
theorem of_isotopicB (h : IsRingRelated L L')
    {M M' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    (hM : M.IsotopicB L) (hM' : L'.IsotopicB M') : IsRingRelated M M' := by
  obtain ⟨L₀, L₁, Φ, hiso, h₀, hΦ, h₁, hiso₁⟩ := h
  exact ⟨L₀, L₁, Φ, hM.trans hiso, h₀, hΦ, h₁, hiso₁.trans hM'⟩

/-- Related dotted links are carried into each other by one self-map of the ring. -/
theorem exists_carries (h : IsRingRelated L L') (hL : IsDotted L) (hL' : IsDotted L') :
    ∃ Φ : RingMap, Carries Φ L L' := by
  obtain ⟨L₀, L₁, Φ, hiso, h₀, hΦ, h₁, hiso₁⟩ := h
  obtain ⟨Θ, hΘ⟩ := hL.exists_carries h₀ hiso
  obtain ⟨Θ', hΘ'⟩ := h₁.exists_carries hL' hiso₁
  exact ⟨(Θ.trans Φ).trans Θ', (hΘ.trans hΦ).trans hΘ'⟩

end IsRingRelated

end Kirby.DualHandles

end
