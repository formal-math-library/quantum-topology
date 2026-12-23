/-
The nearest-point retraction commutes with the isometries that keep the convex cone.
-/
import Canon.Lemmas.Hyperbolic.VisualSphere.OnePoint
import Canon.Lemmas.Kleinian.NearestPoint.Contraction

/-!
# Equivariance of the nearest-point retraction

The Lorentz transformation of an isometry of hyperbolic 3-space keeps the pairing and the future
cone. If it maps a convex future cone onto itself, it commutes with the nearest-point retraction
onto the convex set of the cone, for points of the space as for points at infinity.

## Main results

* `Kleinian.toHyperboloid_eq_sheetVector`: the two hyperboloid coordinates agree.
* `Kleinian.retract_lorentzMap`: equivariance.
-/

noncomputable section

open Set
open UpperHalfSpace (minkowskiPairing minkowskiPairing_comm minkowskiPairing_smul_left)
open Hyperbolic Hyperbolic.UpperHalfSpace

namespace Kleinian

/-- The Lorentz product is minus the Minkowski pairing. -/
theorem lorentz_eq_neg_minkowskiPairing (x y : Fin 4 → ℝ) :
    lorentz x y = -minkowskiPairing x y := by
  simp [lorentz_apply, minkowskiPairing]
  ring

/-- The hyperboloid coordinates of a point are its sheet vector. -/
theorem toHyperboloid_eq_sheetVector (X : Hyperbolic.UpperHalfSpace) :
    toHyperboloid X = sheetVector X := by
  obtain ⟨q, rfl⟩ := _root_.UpperHalfSpace.toCoord.surjective X
  rw [sheetVector, MeasurableEquiv.symm_apply_apply]
  funext i
  fin_cases i <;> simp [toHyperboloid, _root_.UpperHalfSpace.toMinkowski,
    _root_.UpperHalfSpace.toCoord_z, _root_.UpperHalfSpace.toCoord_t, Complex.normSq_apply] <;>
    ring

variable (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)

/-- The Lorentz transformation of an isometry moves the sheet vectors as the isometry moves the
points. -/
theorem lorentzMap_sheetVector (X : Hyperbolic.UpperHalfSpace) :
    lorentzMap g (sheetVector X) = sheetVector (g X) := by
  rw [← toHyperboloid_eq_sheetVector, ← toHyperboloid_eq_sheetVector, lorentzMap_toHyperboloid]

/-- The Lorentz transformation of an isometry keeps the pairing. -/
theorem minkowskiPairing_lorentzMap (x y : Fin 4 → ℝ) :
    minkowskiPairing (lorentzMap g x) (lorentzMap g y) = minkowskiPairing x y := by
  simpa [lorentz_eq_neg_minkowskiPairing] using lorentz_lorentzMap g x y

/-- The Lorentz transformation of an isometry keeps the future. -/
theorem lorentzMap_time_pos {u : Fin 4 → ℝ} (hne : u ≠ 0) (hu : 0 ≤ minkowskiPairing u u)
    (hu0 : 0 ≤ u 0) : 0 < lorentzMap g u 0 := by
  set X₀ := Hyperbolic.UpperHalfSpace.mk 0 1 one_pos
  have h := UpperHalfSpace.minkowskiPairing_pos hu (time_pos hne hu hu0)
    ((sheetVector_self X₀).symm ▸ one_pos) (sheetVector_zero_pos X₀)
  rw [← minkowskiPairing_lorentzMap g, lorentzMap_sheetVector] at h
  have hc : 0 ≤ minkowskiPairing (lorentzMap g u) (lorentzMap g u) := by
    rwa [minkowskiPairing_lorentzMap]
  by_contra! hle
  have hneg : 0 ≤ minkowskiPairing (-lorentzMap g u) (sheetVector (g X₀)) := by
    refine minkowskiPairing_nonneg ?_ ?_ ((sheetVector_self _).symm ▸ zero_le_one)
      (sheetVector_zero_pos _).le
    · simpa [minkowskiPairing] using hc
    · simpa using hle
  rw [show -lorentzMap g u = (-1 : ℝ) • lorentzMap g u by simp, minkowskiPairing_smul_left] at hneg
  linarith

variable {g} {C : Set (Fin 4 → ℝ)} {u y : Fin 4 → ℝ}

/-- The Lorentz transformation of an isometry keeping the cone keeps the vectors that see it. -/
theorem lorentzMap_mem_sees (hgC : lorentzMap g '' C = C) (h : u ∈ sees C) :
    lorentzMap g u ∈ sees C := by
  obtain ⟨hne, hu, hu0, hor⟩ := h
  have hpos := lorentzMap_time_pos g hne hu hu0
  refine ⟨fun e => by simp [e] at hpos, by rwa [minkowskiPairing_lorentzMap], hpos.le, ?_⟩
  rcases hor with hor | hor
  · exact Or.inl (by rwa [minkowskiPairing_lorentzMap])
  · refine Or.inr fun hmem => hor ?_
    rw [← hgC] at hmem
    obtain ⟨v, hv, e⟩ := hmem
    rwa [← (lorentzMap g).injective e]

/-- **Equivariance of the retraction.** -/
theorem retract_lorentzMap (hC : IsFutureCone C) (hgC : lorentzMap g '' C = C) (h : u ∈ sees C) :
    retract C (lorentzMap g u) = g (retract C u) := by
  have hg := lorentzMap_mem_sees hgC h
  refine sheetVector_injective ?_
  refine (isNearest_retract hC hg).unique hC ?_ hg.1 hg.2.1 hg.2.2.1
  rw [← lorentzMap_sheetVector]
  exact (isNearest_retract hC h).map (lorentzMap g : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ)
    (minkowskiPairing_lorentzMap g) hgC

/-- Positive multiples of vectors that see the cone see it. -/
theorem smul_mem_sees (hC : IsFutureCone C) {t : ℝ} (ht : 0 < t) (h : u ∈ sees C) :
    t • u ∈ sees C := by
  obtain ⟨hne, hu, hu0, hor⟩ := h
  refine ⟨smul_ne_zero ht.ne' hne, ?_, by simpa using mul_nonneg ht.le hu0, ?_⟩
  · rw [minkowskiPairing_smul_left, UpperHalfSpace.minkowskiPairing_smul_right]
    positivity
  rcases hor with hor | hor
  · refine Or.inl ?_
    rw [minkowskiPairing_smul_left, UpperHalfSpace.minkowskiPairing_smul_right]
    positivity
  · refine Or.inr fun hmem => hor ?_
    simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using hC.smul_mem t⁻¹ (by positivity) _ hmem

/-- Positive multiples have the same retraction. -/
theorem retract_smul (hC : IsFutureCone C) {t : ℝ} (ht : 0 < t) (h : u ∈ sees C) :
    retract C (t • u) = retract C u :=
  have ht' := smul_mem_sees hC ht h
  sheetVector_injective <|
    (isNearest_retract hC ht').unique hC ((isNearest_retract hC h).smul ht.le) ht'.1 ht'.2.1
      ht'.2.2.1

end Kleinian
