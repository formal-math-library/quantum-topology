/-
Maps of sutured annular chains that induce maps of representations of the current algebra.
-/
import Canon.Khovanov.AnnularAction
import Canon.Lemmas.FurtherTheory.AnnularCurrent.Chains

/-!
# Maps that commute with the action of `sl₂(∧)`

A chain map of sutured annular complexes that commutes with the operators of `sl₂`, and with `∂₋`
and `∂₊^Lee` up to homotopy, induces a map of representations of `sl₂(∧)` on homology.

## Main definitions and results

* `FurtherTheory.AnnularCurrent.IsCurrentMap`: the condition on the chains.
* `FurtherTheory.AnnularCurrent.IsCurrentMap.skhMap`: the map on homology.
* `FurtherTheory.AnnularCurrent.IsCurrentMap.skhMap_annularAction`: it commutes with the action.
-/

noncomputable section

namespace FurtherTheory.AnnularCurrent

open KhovanovB Diagram

variable {A B : AnnularPD}

/-- The matrix of `KhovanovB.kComponent`: the entries of the cube of resolutions that raise the
annular degree by `r`. -/
def partMatrix (m Δ : Bool → Bool → Bool → ℤ) (A : AnnularPD) (r : ℤ) :
    Matrix (EnhancedState A.toPD) (EnhancedState A.toPD) ℂ :=
  Matrix.of fun x y =>
    if kDegree A y = kDegree A x + r then (cubeIncidence m Δ A.toPD x y : ℂ) else 0

/-- A chain map of sutured annular complexes that commutes with the operators of `sl₂`, and with
the operators `∂₋` and `∂₊^Lee` on cycles up to boundaries. -/
structure IsCurrentMap (A B : AnnularPD)
    (φ : (EnhancedState A.toPD → ℂ) →ₗ[ℂ] (EnhancedState B.toPD → ℂ)) : Prop where
  /-- The map is a chain map. -/
  differential : ∀ z, φ (annularDifferential ℂ A z) = annularDifferential ℂ B (φ z)
  /-- The map commutes with `sl₂`. -/
  even : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M 1 1 = -M 0 0 → ∀ z,
    φ (evenOperator ℂ A M z) = evenOperator ℂ B M (φ z)
  /-- The map commutes with `∂₋` up to homotopy. -/
  lower : ∀ z, annularDifferential ℂ A z = 0 →
    φ (lowerOperator A z) - lowerOperator B (φ z) ∈ LinearMap.range (annularDifferential ℂ B)
  /-- The map commutes with `∂₊^Lee` up to homotopy. -/
  raise : ∀ z, annularDifferential ℂ A z = 0 →
    φ (raiseOperator A z) - raiseOperator B (φ z) ∈ LinearMap.range (annularDifferential ℂ B)

namespace IsCurrentMap

variable {φ : (EnhancedState A.toPD → ℂ) →ₗ[ℂ] (EnhancedState B.toPD → ℂ)}
  (hφ : IsCurrentMap A B φ)

include hφ

/-- On cycles the map commutes with the operators of `sl₂(∧)` up to boundaries. -/
theorem current (x : SlTwoWedge) {z : EnhancedState A.toPD → ℂ}
    (hz : annularDifferential ℂ A z = 0) :
    φ (currentOperator A x z) - currentOperator B x (φ z) ∈
      LinearMap.range (annularDifferential ℂ B) := by
  have hE : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -!![0, 1; 0, 0] 0 0 := by simp
  have hc : ∀ (C : AnnularPD) v, annularDifferential ℂ C (evenOperator ℂ C !![0, 1; 0, 0] v) =
      evenOperator ℂ C !![0, 1; 0, 0] (annularDifferential ℂ C v) := fun C v =>
    (LinearMap.congr_fun (annular_relations C).e_d₀.eq v).symm
  have hm : φ (middleOperator A z) - middleOperator B (φ z) ∈
      LinearMap.range (annularDifferential ℂ B) := by
    obtain ⟨u, hu⟩ := hφ.lower z hz
    have h : φ (middleOperator A z) - middleOperator B (φ z) =
        evenOperator ℂ B !![0, 1; 0, 0] (φ (lowerOperator A z) - lowerOperator B (φ z)) -
          (φ (lowerOperator A (evenOperator ℂ A !![0, 1; 0, 0] z)) -
            lowerOperator B (φ (evenOperator ℂ A !![0, 1; 0, 0] z))) := by
      simp only [middleOperator, LinearMap.sub_apply, Module.End.mul_apply, map_sub,
        hφ.even _ hE]
      abel
    rw [h, ← hu, ← hc]
    exact sub_mem ⟨_, rfl⟩ (hφ.lower _ (by rw [hc, hz, map_zero]))
  have h : φ (currentOperator A x z) - currentOperator B x (φ z) =
      x.2.1 0 1 • (φ (raiseOperator A z) - raiseOperator B (φ z)) +
        x.2.1 1 0 • (φ (lowerOperator A z) - lowerOperator B (φ z)) +
        x.2.1 0 0 • (φ (middleOperator A z) - middleOperator B (φ z)) := by
    have hx : ∀ C : AnnularPD, currentOperator C x = evenOperator ℂ C x.1.1 +
        (x.2.1 0 1 • raiseOperator C + x.2.1 1 0 • lowerOperator C +
          x.2.1 0 0 • middleOperator C) := fun _ => rfl
    rw [hx, hx]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      hφ.even _ (CurrentRelations.sl_diag x.1)]
    module
  rw [h]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (hφ.raise z hz))
    (Submodule.smul_mem _ _ (hφ.lower z hz))) (Submodule.smul_mem _ _ hm)

/-- The image of a cycle is a cycle. -/
theorem mem_ker {z : EnhancedState A.toPD → ℂ} (hz : z ∈ LinearMap.ker (annularDifferential ℂ A)) :
    φ z ∈ LinearMap.ker (annularDifferential ℂ B) := by
  rw [LinearMap.mem_ker, ← hφ.differential, LinearMap.mem_ker.1 hz, map_zero]

/-- The map on sutured annular Khovanov homology. -/
def skhMap : SKh ℂ A →ₗ[ℂ] SKh ℂ B :=
  Submodule.mapQ _ _ (φ.restrict fun _ => hφ.mem_ker) (by
    rintro z ⟨u, hu⟩
    exact ⟨φ u, by rw [← hφ.differential, hu]; rfl⟩)

/-- The class of a cycle goes to the class of its image. -/
theorem skhMap_class (z : LinearMap.ker (annularDifferential ℂ A)) :
    hφ.skhMap (SKh.class ℂ A z) = SKh.class ℂ B ⟨φ z.1, hφ.mem_ker z.2⟩ :=
  rfl

/-- **The map on homology commutes with the action of `sl₂(∧)`.** -/
theorem skhMap_annularAction (x : SlTwoWedge) (v : SKh ℂ A) :
    hφ.skhMap (annularAction A x v) = annularAction B x (hφ.skhMap v) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact (Submodule.Quotient.eq _).2 (hφ.current x z.2)

end IsCurrentMap

end FurtherTheory.AnnularCurrent

end
