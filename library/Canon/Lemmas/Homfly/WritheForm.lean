/-
A linear form on the skein of a surface that reads off the writhe.
-/
import Canon.Lemmas.Homfly.PlaneValue.Circle
import Canon.Lemmas.Homfly.Writhe.Crossing
import Canon.Lemmas.Homfly.Writhe.Twist

/-!
# The writhe form

For `z = v⁻¹ - v` the power `(x v⁻¹) ^ w` of the writhe `w` satisfies the three relations of the
skein: resolving a crossing moves the writhe by one, a positive curl raises it by one and a trivial
circle keeps it.

## Main results

* `Homfly.exists_writheForm`: the linear form.
-/

noncomputable section

namespace Homfly

open Set

variable {R : Type*} [CommRing R] (x v : Rˣ) {z : R} {F : Set ℂ}

/-- For `z = v⁻¹ - v` one linear form takes every framed link to `x v⁻¹` to the power of its
writhe. -/
theorem exists_writheForm (hz : z = (↑v⁻¹ : R) - v) :
    ∃ f : ClosedSkein F x v z →ₗ[R] R,
      ∀ L, f (ClosedSkein.mk x v z L) = (((x * v⁻¹) ^ L.1.writhe : Rˣ) : R) := by
  let e : Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) → R :=
    Quot.lift (fun L => (((x * v⁻¹) ^ L.1.writhe : Rˣ) : R)) fun T T' h => by
      rw [writhe_eq_of_isotopic h]
  have hle : Submodule.span R (skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) x v z ∪
      circleRelators F v z) ≤ LinearMap.ker (Finsupp.linearCombination R e) := by
    refine Submodule.span_le.2 ?_
    rintro w ((⟨φ, Tp, Tm, T₀, hφ, hp, hm, h₀, ham, ha₀, rfl⟩ | ⟨φ, T, T', hφ, h, h', ha, rfl⟩) |
      ⟨φ, T, T', hφ, h, h', ha, rfl⟩) <;>
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
        smul_eq_mul, e]
    · have wp := writhe_sub_of_positiveCrossing hφ.1 Tp.2 T₀.2 hp h₀ ha₀
      have wm := writhe_sub_of_negativeCrossing hφ.1 Tm.2 T₀.2 hm h₀ (ham.symm.trans ha₀)
      have ep : Tp.1.writhe = T₀.1.writhe + 1 := by omega
      have em : Tm.1.writhe = T₀.1.writhe + -1 := by omega
      simp only [ep, em, zpow_add, zpow_neg, zpow_one, mul_inv, inv_inv, Units.val_mul, hz]
      linear_combination ((((x * v⁻¹) ^ T₀.1.writhe : Rˣ) : R)) * ((↑v⁻¹ : R) - v) * x.inv_mul
    · have e' : T.1.writhe = T'.1.writhe + 1 := by
        have := writhe_sub_of_twistedStrand hφ.1 T.2 T'.2 h h' ha
        omega
      simp only [e', zpow_add, zpow_one, Units.val_mul]
      ring
    · simp only [writhe_eq_of_trivialCircle hφ.1 h h' ha, hz]
      ring
  exact ⟨Submodule.liftQ _ _ hle, fun L =>
    (Submodule.liftQ_apply _ _ _).trans (by simp [e])⟩

end Homfly

end
