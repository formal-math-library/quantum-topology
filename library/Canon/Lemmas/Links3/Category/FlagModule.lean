import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.LinearAlgebra.Prod

/-!
# A module whose two simple factors occur in one order only

The plane `ℚ²` is a module over the ring of its endomorphisms that send the first axis to itself.
The axis is a submodule; it and the quotient by it are simple, and the axis is not a quotient of the
plane.

## Main definitions and results

* `Published3.FlagModule.flagEnd`: the ring of these endomorphisms.
* `Published3.FlagModule.axis`: the axis, as a submodule of the plane.
* `Published3.FlagModule.eq_zero_of_hom`: every homomorphism from the plane to the axis is zero.
-/

namespace Published3.FlagModule

/-- The ring of the endomorphisms of the plane `ℚ²` that send the first axis to itself. -/
def flagEnd : Subring (Module.End ℚ (ℚ × ℚ)) where
  carrier := {f | ∀ v : ℚ × ℚ, v.2 = 0 → (f v).2 = 0}
  mul_mem' hf hg v hv := hf _ (hg v hv)
  add_mem' hf hg v hv := by simp [hf v hv, hg v hv]
  zero_mem' v hv := rfl
  one_mem' v hv := hv
  neg_mem' hf v hv := by simp [hf v hv]

/-- The first axis, as a module over this ring. -/
def axis : Submodule flagEnd (ℚ × ℚ) where
  carrier := {v | v.2 = 0}
  add_mem' hv hw := by simp_all
  zero_mem' := rfl
  smul_mem' f v hv := f.2 v hv

/-- The multiplication by a rational number. -/
def scalar (c : ℚ) : flagEnd :=
  ⟨c • 1, fun v hv => by simp [hv]⟩

/-- The endomorphism that sends `(x, y)` to `y • v`. -/
def column (v : ℚ × ℚ) : flagEnd :=
  ⟨(LinearMap.snd ℚ ℚ ℚ).smulRight v, fun w hw => by simp [hw]⟩

instance : IsSimpleModule flagEnd axis := by
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨?_, fun v hv w => ?_⟩
  · exact ⟨⟨⟨(1, 0), rfl⟩, 0, fun h => one_ne_zero (congrArg (fun v : axis => v.1.1) h)⟩⟩
  · have hv1 : v.1.1 ≠ 0 := fun h => hv (Subtype.ext (Prod.ext h v.2))
    refine ⟨scalar (w.1.1 / v.1.1), Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact div_mul_cancel₀ _ hv1
    · exact (congrArg (w.1.1 / v.1.1 * ·) v.2).trans ((mul_zero _).trans w.2.symm)

instance : IsSimpleModule flagEnd ((ℚ × ℚ) ⧸ axis) := by
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨?_, fun x hx y => ?_⟩
  · refine ⟨⟨axis.mkQ (0, 1), 0, fun h => ?_⟩⟩
    exact one_ne_zero ((Submodule.Quotient.mk_eq_zero axis).1 h)
  · obtain ⟨v, rfl⟩ := axis.mkQ_surjective x
    obtain ⟨w, rfl⟩ := axis.mkQ_surjective y
    have hv : v.2 ≠ 0 := fun h => hx ((Submodule.Quotient.mk_eq_zero axis).2 h)
    refine ⟨scalar (w.2 / v.2), (Submodule.Quotient.eq axis).2 ?_⟩
    exact sub_eq_zero.2 (div_mul_cancel₀ _ hv)

/-- There is no non-zero homomorphism from the plane to the axis. -/
theorem eq_zero_of_hom (f : (ℚ × ℚ) →ₗ[flagEnd] axis) : f = 0 := by
  refine LinearMap.ext fun v => ?_
  have h1 : v = column v • ((0, 1) : ℚ × ℚ) := (one_smul ℚ v).symm
  have h2 : ((0, 1) : ℚ × ℚ) = column (0, 1) • ((0, 1) : ℚ × ℚ) := (one_smul ℚ _).symm
  have h3 : column (0, 1) • f (0, 1) = 0 := Subtype.ext (by
    refine (congrArg (fun c : ℚ => c • ((0, 1) : ℚ × ℚ)) (f (0, 1)).2).trans (zero_smul ℚ _))
  rw [h1, h2, map_smul, map_smul, h3, smul_zero, LinearMap.zero_apply]

end Published3.FlagModule
