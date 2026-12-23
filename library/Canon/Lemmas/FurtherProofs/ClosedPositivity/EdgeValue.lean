import Canon.Lemmas.FurtherProofs.ClosedPositivity.ArcValue
import Canon.Lemmas.FurtherProofs.ClosedPositivity.Darts
import Canon.Lemmas.FurtherProofs.ClosedPositivity.DiscRegions

/-!
# Values of the edges of the map of two systems of curves

Let `Φ` be a multiplicative value of classes of paths on a surface. The edges of the map drawn by
two transverse systems of curves have values; the value of a closed walk along edges is their
product.

## Main definitions and results

* `CrossingMap.hol Φ M h d`: the value of the edge of the dart `d`;
* `CrossingMap.arcValue_orbitLoop`: the value of a closed walk;
* `CrossingMap.IsDiscFace M d`: the boundary walk of the face of `d` is null-homotopic;
* `CrossingMap.IsDiscFace.turn_eq_one`: the values round such a face have the product one.
-/

noncomputable section

open Function Surface
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

namespace FurtherProofs.ClosedPositivity

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {m n : ℕ} {x : Fin m → ℝ → F} {y : Fin n → ℝ → F}
  {o : Manifold.Orientation (𝓡∂ 2) F} {C G : Type*} [Group G] {Φ : ∀ {a b : F}, Quotient a b → G}

namespace CrossingMap

variable (M : CrossingMap o x y C) (h : IsTransversePair x y)

/-- The curve that leaves a crossing along a dart, as a continuous map. -/
def rayMap (d : C × ZMod 4) : C(ℝ, F) where
  toFun := M.ray o d
  continuous_toFun := by
    refine ((h.isDiagram.contMDiff (M.idx d)).continuous.comp
      (by fun_prop : Continuous fun u => M.time d + M.dir o d * u)).congr fun u => ?_
    exact (M.ray_eq d u).symm

variable (Φ) in
/-- The value of the edge of a dart. -/
def hol (d : C × ZMod 4) : G := arcValue Φ (M.rayMap h d) 0 (M.len d)

include h in
/-- The closed curve through the edges of an orbit is continuous. -/
theorem continuous_orbitLoop {σ : Equiv.Perm (C × ZMod 4)} (hσ : ∀ d, (σ d).1 = (M.e d).1)
    (d : C × ZMod 4) : Continuous (orbitLoop σ M.edge d) := by
  refine ClosedPositivity.continuous_orbitLoop (fun d => ?_) (fun d => ?_) d
  · exact ((M.rayMap h d).continuous.comp (continuous_const.mul continuous_id)).continuousOn
  · rw [edge, edge, mul_one, mul_zero, M.ray_len, M.ray_zero, hσ]

section Character

variable (hΦ : IsPathCharacter Φ)
include hΦ

/-- The other end of an edge sees the inverse value. -/
theorem hol_e (d : C × ZMod 4) : M.hol Φ h (M.e d) = (M.hol Φ h d)⁻¹ := by
  have h1 : M.rayMap h (M.e d) = (M.rayMap h d).comp ⟨fun u => M.len d - u, by fun_prop⟩ :=
    ContinuousMap.ext fun u => M.ray_e d u
  rw [hol, h1, arcValue_comp, M.len_e, hol, ← arcValue_symm hΦ]
  simp

/-- **The value of a closed walk** along edges is the product of their values. -/
theorem arcValue_orbitLoop [Finite C] {σ : Equiv.Perm (C × ZMod 4)}
    (hσ : ∀ d, (σ d).1 = (M.e d).1) (d : C × ZMod 4) :
    arcValue Φ ⟨_, M.continuous_orbitLoop h hσ d⟩ 0 1 = turn σ (M.hol Φ h) d := by
  have h1 : ∀ d, M.hol Φ h d =
      arcValue Φ ((M.rayMap h d).comp ⟨fun u => M.len d * u, by fun_prop⟩) 0 1 := fun d => by
    rw [arcValue_comp]
    simp [hol]
  rw [funext h1]
  refine ClosedPositivity.arcValue_orbitLoop hΦ (fun d => ?_) fun u => rfl
  change M.ray o d (M.len d * 1) = M.ray o (σ d) (M.len (σ d) * 0)
  rw [mul_one, mul_zero, M.ray_len, M.ray_zero, hσ]

end Character

/-- The boundary walk of the face of a dart is null-homotopic. -/
def IsDiscFace (d : C × ZMod 4) : Prop :=
  ∃ z, LoopHomotopic (orbitLoop (facePerm M.e_e) M.edge d) fun _ => z

/-- The values round a face with null-homotopic boundary have the product one. -/
theorem IsDiscFace.turn_eq_one [Finite C] {M : CrossingMap o x y C} {d : C × ZMod 4}
    (hd : M.IsDiscFace d) (h : IsTransversePair x y) (hΦ : IsPathCharacter Φ) :
    turn (faceNext M.e) (M.hol Φ h) d = 1 := by
  obtain ⟨z, hz⟩ := hd
  have h1 := isConj_arcValue hΦ (f := ⟨_, M.continuous_orbitLoop h (σ := facePerm M.e_e)
    (fun _ => rfl) d⟩) (g := .const ℝ z) hz
  rwa [M.arcValue_orbitLoop h hΦ (fun _ => rfl), arcValue_const hΦ, isConj_one_left] at h1

end CrossingMap

end FurtherProofs.ClosedPositivity
