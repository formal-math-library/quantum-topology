/-
The matrix by which a self-map of the torus acts on the classes of loops.
-/
import Canon.Lemmas.Topology.TorusExponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The matrix of a self-map of the torus

Every continuous self-map of the torus `Circle × Circle` is homotopic to the monomial map of one
integer matrix, the matrix by which it acts on the classes of loops.

## Main definitions and results

* `Torus.loopMatrix f`: the matrix, with the classes of the images of the two coordinate circles
  as columns.
* `Torus.homotopic_monomialMap_loopMatrix`: the map is homotopic to the monomial map.
* `Torus.loopClass_comp`: the action on classes of loops.
* `Torus.loopMatrix_comp`: composites go to products.
-/

open Matrix

noncomputable section

namespace Torus

variable {f g : C(Circle × Circle, Circle × Circle)} {A : Matrix (Fin 2) (Fin 2) ℤ}

/-- The matrix by which a self-map of the torus acts on the classes of loops: its columns are the
classes of the images of the two coordinate circles. -/
def loopMatrix (f : C(Circle × Circle, Circle × Circle)) : Matrix (Fin 2) (Fin 2) ℤ :=
  .of fun i j => loopClass (f.comp (![loopFst, loopSnd] j)) i

/-- A self-map of the torus is homotopic to the monomial map of its matrix. -/
theorem homotopic_monomialMap_loopMatrix (f : C(Circle × Circle, Circle × Circle)) :
    f.Homotopic (monomialMap (loopMatrix f)) := by
  obtain ⟨G₁, h₁⟩ := exists_eq_zpow_mul_zpow_mul_exp (ContinuousMap.fst.comp f)
  obtain ⟨G₂, h₂⟩ := exists_eq_zpow_mul_zpow_mul_exp (ContinuousMap.snd.comp f)
  refine ⟨⟨⟨fun p => monomialMap (loopMatrix f) p.2 *
    (Circle.exp ((1 - p.1) * G₁ p.2), Circle.exp ((1 - p.1) * G₂ p.2)), by fun_prop⟩, fun x => ?_,
    fun x => ?_⟩⟩
  · refine Prod.ext ((h₁ x).trans ?_).symm ((h₂ x).trans ?_).symm <;>
      simp [monomialMap_apply, loopMatrix, loopClass, ContinuousMap.comp_assoc]
  · simp

/-- A self-map of the torus acts on the classes of loops by its matrix. -/
theorem loopClass_comp (f : C(Circle × Circle, Circle × Circle)) (γ : C(Circle, Circle × Circle)) :
    loopClass (f.comp γ) = loopMatrix f *ᵥ loopClass γ :=
  loopClass_comp_of_homotopic (homotopic_monomialMap_loopMatrix f) γ

/-- Two self-maps of the torus have the same matrix exactly when they are homotopic. -/
theorem loopMatrix_eq_iff : loopMatrix f = loopMatrix g ↔ f.Homotopic g := by
  rw [← monomialMap_homotopic_iff]
  have hf := homotopic_monomialMap_loopMatrix f
  have hg := homotopic_monomialMap_loopMatrix g
  exact ⟨fun h => hf.trans (h.trans hg.symm), fun h => hf.symm.trans (h.trans hg)⟩

/-- The matrix of a monomial map. -/
@[simp]
theorem loopMatrix_monomialMap (A : Matrix (Fin 2) (Fin 2) ℤ) : loopMatrix (monomialMap A) = A :=
  (monomialMap_homotopic_iff.1 (homotopic_monomialMap_loopMatrix _)).symm

/-- The matrix is the only one by which the map acts on the classes of loops. -/
theorem loopMatrix_eq_of_forall (h : ∀ γ, loopClass (f.comp γ) = A *ᵥ loopClass γ) :
    loopMatrix f = A := by
  have h₁ := (loopClass_comp f loopFst).symm.trans (h loopFst)
  have h₂ := (loopClass_comp f loopSnd).symm.trans (h loopSnd)
  rw [loopClass_loopFst] at h₁
  rw [loopClass_loopSnd] at h₂
  ext i j
  fin_cases j
  · simpa [mulVec, dotProduct] using congrFun h₁ i
  · simpa [mulVec, dotProduct] using congrFun h₂ i

@[simp]
theorem loopMatrix_id : loopMatrix (ContinuousMap.id (Circle × Circle)) = 1 := by
  rw [← monomialMap_one, loopMatrix_monomialMap]

/-- Composites of maps go to products of matrices. -/
theorem loopMatrix_comp (f g : C(Circle × Circle, Circle × Circle)) :
    loopMatrix (f.comp g) = loopMatrix f * loopMatrix g :=
  loopMatrix_eq_of_forall fun γ => by
    rw [ContinuousMap.comp_assoc, loopClass_comp, loopClass_comp, mulVec_mulVec]

/-- The matrix of a composite of homeomorphisms. -/
theorem loopMatrix_trans (h k : Circle × Circle ≃ₜ Circle × Circle) :
    loopMatrix (h.trans k) = loopMatrix k * loopMatrix h :=
  loopMatrix_comp k h

/-- A translation after a map does not change the matrix. -/
theorem loopMatrix_trans_mulLeft (h : Circle × Circle ≃ₜ Circle × Circle) (c : Circle × Circle) :
    loopMatrix (h.trans (Homeomorph.mulLeft c)) = loopMatrix h := by
  let p := PathConnectedSpace.somePath c 1
  exact loopMatrix_eq_iff.2 ⟨⟨⟨fun x => p x.1 * h x.2, by fun_prop⟩, fun x => by simp,
    fun x => by simp⟩⟩

/-- The matrix of the inverse homeomorphism. -/
theorem loopMatrix_mul_symm (h : Circle × Circle ≃ₜ Circle × Circle) :
    loopMatrix h * loopMatrix h.symm = 1 := by
  rw [← loopMatrix_trans, ← loopMatrix_id]
  exact congrArg _ (ContinuousMap.ext h.apply_symm_apply)

/-- The determinant of a homeomorphism is a sign. -/
theorem det_loopMatrix_homeomorph (h : Circle × Circle ≃ₜ Circle × Circle) :
    (loopMatrix h).det = 1 ∨ (loopMatrix h).det = -1 :=
  Int.eq_one_or_neg_one_of_mul_eq_one
    ((det_mul _ _).symm.trans ((congrArg det (loopMatrix_mul_symm h)).trans det_one))

end Torus
