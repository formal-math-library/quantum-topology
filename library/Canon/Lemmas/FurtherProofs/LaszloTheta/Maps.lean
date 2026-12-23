/-
Maps of flat bundles and the equations on their sections.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.SectionCovectors
import Canon.Lemmas.FurtherProofs.LaszloTheta.UnitarySystem

/-!
# Maps of bundles and equations

A map of flat bundles acts on the sections with a pole and respects the equations at points.  So
the equations have no solution but zero in the sections of a unitary bundle if they have none in
those of its irreducible parts.

## Main definitions

* `LaszloTheta.sectionMap`: the action of a map of bundles on sections.

## Main results

* `LaszloTheta.UnitaryDecomposition.ker_sectionEquations_eq_bot`.
-/

noncomputable section

open FlatConnection Matrix UpperHalfPlane
open scoped MatrixGroups

namespace LaszloTheta

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {N n q r : ℕ}

/-- A map of flat bundles on the sections with a pole. -/
def sectionMap (h : SurfaceGroupExtension g →* SL(2, ℝ)) (n : ℕ) {M M' : ℕ}
    {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ} {R' : Fin g × Fin 2 → Matrix (Fin M') (Fin M') ℂ}
    (A : Matrix (Fin M') (Fin M) ℂ) (hA : ∀ x, R' x * A = A * R x) :
    polarSections h R n →ₗ[ℂ] polarSections h R' n where
  toFun f := ⟨fun z => A.mulVec (f.1 z), mulVec_mem_polarSections hA f.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ => A.mulVec_add _ _)
  map_smul' c _ := Subtype.ext (funext fun _ => A.mulVec_smul c _)

/-- The equations on the image of sections under a map of bundles. -/
theorem sectionEquations_sectionMap {M M' : ℕ} {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ}
    {R' : Fin g × Fin 2 → Matrix (Fin M') (Fin M') ℂ} {A : Matrix (Fin M') (Fin M) ℂ}
    (hA : ∀ x, R' x * A = A * R x) (x : Fin q → ℍ) (lam : Fin q → Fin r → ℂ)
    (u : Fin r → polarSections h R n) (i : Fin q) :
    sectionEquations h R' n x lam (fun l => sectionMap h n A hA (u l)) i =
      A.mulVec (sectionEquations h R n x lam u i) := by
  rw [sectionEquations_apply, sectionEquations_apply, ← mulVecLin_apply, map_sum]
  simp only [map_smul, mulVecLin_apply]
  rfl

variable {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}

/-- The projections on the irreducible parts are maps of bundles. -/
theorem UnitaryDecomposition.part_mul_conjTranspose (D : UnitaryDecomposition R)
    (hR : ∀ x, R x ∈ unitaryGroup (Fin N) ℂ) (j : D.index) (x : Fin g × Fin 2) :
    D.part j x * (D.embed j)ᴴ = (D.embed j)ᴴ * R x := by
  have h1 := congrArg conjTranspose (D.mul_embed j x)
  rw [conjTranspose_mul, conjTranspose_mul] at h1
  calc D.part j x * (D.embed j)ᴴ = D.part j x * ((D.embed j)ᴴ * (R x)ᴴ) * R x := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, show (R x)ᴴ * R x = 1 from
          mem_unitaryGroup_iff'.1 (hR x), Matrix.mul_one]
    _ = _ := by
      rw [h1, ← Matrix.mul_assoc, show D.part j x * (D.part j x)ᴴ = 1 from
        mem_unitaryGroup_iff.1 (D.unitary j x), Matrix.one_mul]

/-- **Equations on the sections of a unitary bundle** have no solution but zero if they have none on
those of its irreducible parts. -/
theorem UnitaryDecomposition.ker_sectionEquations_eq_bot (D : UnitaryDecomposition R)
    (hR : ∀ x, R x ∈ unitaryGroup (Fin N) ℂ) {x : Fin q → ℍ} {lam : Fin q → Fin r → ℂ}
    (hker : ∀ j, (sectionEquations h (D.part j) n x lam).ker = ⊥) :
    (sectionEquations h R n x lam).ker = ⊥ := by
  refine LinearMap.ker_eq_bot'.2 fun u hu => ?_
  have h1 : ∀ j l z, (D.embed j)ᴴ.mulVec ((u l).1 z) = 0 := fun j l z => by
    have h2 := LinearMap.ker_eq_bot'.1 (hker j)
      (fun l => sectionMap h n (D.embed j)ᴴ (D.part_mul_conjTranspose hR j) (u l)) <|
      funext fun i => by
        rw [sectionEquations_sectionMap, hu, Pi.zero_apply, mulVec_zero, Pi.zero_apply]
    exact congrFun (congrArg Subtype.val (congrFun h2 l)) z
  refine funext fun l => Subtype.ext (funext fun z => ?_)
  rw [← one_mulVec ((u l).1 z), ← D.sum_eq, sum_mulVec]
  exact Finset.sum_eq_zero fun j _ => by rw [← mulVec_mulVec, h1, mulVec_zero]

end LaszloTheta
