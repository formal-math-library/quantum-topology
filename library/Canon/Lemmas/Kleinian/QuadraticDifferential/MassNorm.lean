/-
The mass norm on the invariant differentials of a tiling.
-/
import Canon.Lemmas.Kleinian.QuadraticDifferential.Invariant
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# The normed space of invariant differentials

The invariant differentials of a tiling form a normed space under the mass on the fundamental set,
as a differential without mass vanishes.

## Main definitions

* `Kleinian.QuadraticDifferential.MassSpace h`: the normed space of the tiling `h`.
-/

open MeasureTheory Set Function
open Kleinian.PoincareSeries

noncomputable section

namespace Kleinian.QuadraticDifferential

variable {Γ : Type*} [Group Γ] [Countable Γ] {T : Γ → ℂ → ℂ} {U F : Set ℂ}

/-- The invariant differentials of a tiling, with the mass on the fundamental set as norm. -/
def MassSpace (_ : IsTiling T U F) : Type := invariantDifferentials T U F

variable (h : IsTiling T U F)

/-- A differential as a function. -/
def MassSpace.val {h : IsTiling T U F} (φ : MassSpace h) : ℂ → ℂ := Subtype.val φ

omit [Countable Γ] in
/-- It is an invariant differential. -/
theorem MassSpace.property {h : IsTiling T U F} (φ : MassSpace h) :
    φ.val ∈ invariantDifferentials T U F :=
  Subtype.property φ

instance : AddCommGroup (MassSpace h) :=
  inferInstanceAs (AddCommGroup (invariantDifferentials T U F))

instance : Module ℂ (MassSpace h) :=
  inferInstanceAs (Module ℂ (invariantDifferentials T U F))

omit [Countable Γ] in
@[simp] theorem MassSpace.val_zero : (0 : MassSpace h).val = 0 := rfl

omit [Countable Γ] in
@[simp] theorem MassSpace.val_add (φ ψ : MassSpace h) : (φ + ψ).val = φ.val + ψ.val := rfl

omit [Countable Γ] in
@[simp] theorem MassSpace.val_neg (φ : MassSpace h) : (-φ).val = -φ.val := rfl

omit [Countable Γ] in
@[simp] theorem MassSpace.val_smul (c : ℂ) (φ : MassSpace h) : (c • φ).val = c • φ.val := rfl

/-- The mass as a norm. -/
def massGroupNorm : AddGroupNorm (MassSpace h) where
  toFun φ := mass φ.val F
  map_zero' := by simp [mass]
  add_le' φ ψ := by
    rw [mass, mass, mass, ← integral_add φ.property.2.1.norm ψ.property.2.1.norm]
    exact integral_mono (φ.property.2.1.add ψ.property.2.1).norm
      (φ.property.2.1.norm.add ψ.property.2.1.norm) fun z => norm_add_le _ _
  neg' φ := by simp [mass]
  eq_zero_of_map_eq_zero' φ hφ := Subtype.ext (eq_zero_of_mass_eq_zero h φ.property hφ)

instance : NormedAddCommGroup (MassSpace h) :=
  (massGroupNorm h).toNormedAddCommGroup

/-- The norm is the mass. -/
theorem norm_eq_mass (φ : MassSpace h) : ‖φ‖ = mass φ.val F :=
  rfl

instance : NormedSpace ℂ (MassSpace h) where
  norm_smul_le c φ := by
    rw [norm_eq_mass, norm_eq_mass, mass, mass, MassSpace.val_smul, ← integral_const_mul]
    exact le_of_eq (setIntegral_congr_fun h.measurableSet fun z _ => norm_mul c _)

end Kleinian.QuadraticDifferential
