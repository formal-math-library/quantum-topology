/-
The covariantly constant sections of an empty marked surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.EmptySurface
import Canon.Lemmas.FurtherProofs.LevelVacua.FlatSections

/-!
# The sections of the empty surface

The covariantly constant sections of an empty marked surface are the multiples of the section of
value `1`.

## Main definitions and results

* `LevelVacua.EmptySurface.constantSection`: the section of a given value.
* `LevelVacua.EmptySurface.eq_constantSection`: every section is one of these.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open BordismB CFT FarTopology.ConformalBlocks FarTopology.ConformalBlocks.EmptySurface

namespace LevelVacua.EmptySurface

variable (S : MarkedSurface) [IsEmpty S.surface.carrier]

variable {S}

variable (D : LevelData) (l : S.points → D.Label)

/-- The constant form without arguments, and zero with arguments. -/
def constantForm (m : ℕ) (a : ℂ) :
    MultilinearMap ℂ (fun i : PointIndex S m => D.module (pointWeight D l i)) ℂ :=
  if h : m = 0 then
    have : IsEmpty (PointIndex S m) := by
      subst h
      exact isEmpty_pointIndex S
    MultilinearMap.constOfIsEmpty ℂ _ a
  else 0

/-- The section of value `a` on an empty surface, covariantly constant. -/
def constantSection (a : ℂ) : flatSections D l :=
  ⟨fun m _ => PiTensorProduct.lift (constantForm D l m a), by
    have := isEmpty_points (S := S)
    refine ⟨fun m c => ?_, fun m m' j c c' _ u u' _ _ _ => ?_, fun m c _ t V ℓ σ _ _ u => ?_⟩
    · obtain rfl := eq_zero c
      refine (Submodule.mem_dualAnnihilator _).2 fun w hw => ?_
      induction hw using Submodule.span_induction with
      | mem x hx => obtain ⟨_, _, _, _, _, _, rfl⟩ := hx; simp
      | zero => simp
      | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul r _ _ hx => rw [map_smul, hx, smul_zero]
    · obtain rfl := eq_zero c
      obtain rfl := eq_zero c'
      simp [constantForm]
    · obtain rfl := eq_zero (c t)
      have h : connectionOperator D l ℓ σ = 0 := by simp [connectionOperator, motionOperator]
      rw [h, LinearMap.zero_apply, map_zero]
      exact hasDerivAt_const t _⟩

/-- The value of a constant section. -/
theorem constantSection_apply (a : ℂ) (c : PointedCurve S 0)
    (v : ∀ i : PointIndex S 0, D.module (pointWeight D l i)) :
    (constantSection D l a).1 0 c (PiTensorProduct.tprod ℂ v) = a := by
  simp [constantSection, constantForm]

/-- A covariantly constant section takes one value on all pointed curves of an empty surface. -/
theorem apply_eq_apply_curve (Φ : flatSections D l) (c : PointedCurve S 0)
    (v v' : ∀ i : PointIndex S 0, D.module (pointWeight D l i)) :
    Φ.1 0 c (PiTensorProduct.tprod ℂ v) = Φ.1 0 (curve S) (PiTensorProduct.tprod ℂ v') :=
  Φ.2.2.1 0 0 (Function.Embedding.refl _) (curve S) c
    ⟨fun x => isEmptyElim (α := S.surface.carrier) x,
      (isEmpty_pointIndex S).elim⟩
    v' v (fun p => isEmptyElim (α := S.surface.carrier) p.1) isEmptyElim
    fun k => isEmptyElim k

/-- Every covariantly constant section is the constant one of its value. -/
theorem eq_constantSection (Φ : flatSections D l)
    (v : ∀ i : PointIndex S 0, D.module (pointWeight D l i)) :
    Φ = constantSection D l (Φ.1 0 (curve S) (PiTensorProduct.tprod ℂ v)) := by
  refine Subtype.ext (funext fun m => funext fun c => ?_)
  obtain rfl := eq_zero c
  refine PiTensorProduct.ext (MultilinearMap.ext fun w => ?_)
  simpa [constantSection_apply] using apply_eq_apply_curve D l Φ c w v

end LevelVacua.EmptySurface

end
