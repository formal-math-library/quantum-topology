/-
The symmetric algebra of a Lie superalgebra by those of its two parts.
-/
import Canon.Lemmas.LieSuper.SymmetricAlgebra

/-!
# The symmetric algebra of a Lie superalgebra by its two parts

The even elements of a Lie superalgebra are central in its symmetric algebra and the odd ones
anticommute.  The symmetric algebra is therefore the symmetric algebra of the even part tensored
with the exterior algebra of the odd part.

## Main result

* `LieSuper.SuperSymmetricAlgebra.exists_algEquiv_tensorProduct`: the isomorphism.
-/

open scoped TensorProduct

noncomputable section

namespace LieSuper.SuperSymmetricAlgebra

variable {R : Type*} {L : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L]
  (g : LieSuperalgebraB R L)

/-- The canonical map of the even part, with values in the centre of `S(g)`. -/
def evenToCenter : g.part 0 →ₗ[R] Subalgebra.center R (SuperSymmetricAlgebra g) :=
  ((ι g).comp (g.part 0).subtype).codRestrict
    (Subalgebra.toSubmodule (Subalgebra.center R (SuperSymmetricAlgebra g)))
    fun x => (Subalgebra.mem_center_iff (R := R)).2 fun a => (commute_ι_of_even_left x.2 a).symm

/-- The map from the symmetric algebra of the even part tensored with the exterior algebra of the
odd part to `S(g)`. -/
def ofTensorProduct :
    SymmetricAlgebra R (g.part 0) ⊗[R] ExteriorAlgebra R (g.part 1) →ₐ[R] SuperSymmetricAlgebra g :=
  Algebra.TensorProduct.lift
    ((Subalgebra.center R _).val.comp (SymmetricAlgebra.lift (evenToCenter g)))
    (ExteriorAlgebra.lift R ⟨(ι g).comp (g.part 1).subtype, fun y => ι_mul_self_of_odd y.2⟩)
    fun a _ => (Subalgebra.mem_center_iff.1 (SymmetricAlgebra.lift (evenToCenter g) a).2 _).symm

theorem ofTensorProduct_even (x : g.part 0) :
    ofTensorProduct g (SymmetricAlgebra.ι R _ x ⊗ₜ 1) = ι g x := by
  refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
  rw [map_one, mul_one, AlgHom.comp_apply, SymmetricAlgebra.lift_ι_apply]
  rfl

theorem ofTensorProduct_odd (y : g.part 1) :
    ofTensorProduct g (1 ⊗ₜ ExteriorAlgebra.ι R y) = ι g y := by
  refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
  rw [map_one, one_mul, ExteriorAlgebra.lift_ι_apply]
  rfl

/-- The two canonical maps of the parts of `g`, together. -/
def partsMap : L →ₗ[R] SymmetricAlgebra R (g.part 0) ⊗[R] ExteriorAlgebra R (g.part 1) :=
  LinearMap.ofIsCompl g.isCompl
    (Algebra.TensorProduct.includeLeft.toLinearMap.comp (SymmetricAlgebra.ι R _))
    (Algebra.TensorProduct.includeRight.toLinearMap.comp (ExteriorAlgebra.ι R))

omit [Invertible (2 : R)] in
theorem partsMap_even (x : g.part 0) : partsMap g x = SymmetricAlgebra.ι R _ x ⊗ₜ 1 :=
  LinearMap.ofIsCompl_apply_left _ _

omit [Invertible (2 : R)] in
theorem partsMap_odd (y : g.part 1) : partsMap g y = 1 ⊗ₜ ExteriorAlgebra.ι R y :=
  LinearMap.ofIsCompl_apply_right _ _

/-- The map from `S(g)` to the symmetric algebra of the even part tensored with the exterior algebra
of the odd part. -/
def toTensorProduct :
    SuperSymmetricAlgebra g →ₐ[R] SymmetricAlgebra R (g.part 0) ⊗[R] ExteriorAlgebra R (g.part 1) :=
  UniversalEnveloping.lift (g := LieSuperalgebraB.abelian g.part g.isCompl) (partsMap g) (by
    intro i j x y hx hy
    have hcases : ∀ l : ZMod 2, l = 0 ∨ l = 1 := by decide
    have hb : (LieSuperalgebraB.abelian g.part g.isCompl).bracket x y = 0 := rfl
    rw [hb, map_zero, add_zero]
    change x ∈ g.part i at hx
    change y ∈ g.part j at hy
    rcases hcases i with rfl | rfl <;> rcases hcases j with rfl | rfl <;>
      lift x to g.part _ using hx <;> lift y to g.part _ using hy
    · simp [partsMap_even, mul_comm]
    · simp [partsMap_even, partsMap_odd]
    · simp [partsMap_even, partsMap_odd]
    · rw [partsMap_odd, partsMap_odd, ZMod.val_one, mul_one, pow_one,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      refine (congrArg _ ?_).trans (TensorProduct.tmul_smul _ _ _)
      rw [neg_one_smul]
      exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y))

theorem toTensorProduct_ι (x : L) : toTensorProduct g (ι g x) = partsMap g x :=
  UniversalEnveloping.lift_ι _ _ x

/-- **The symmetric algebra of a Lie superalgebra** is the symmetric algebra of its even part
tensored with the exterior algebra of its odd part. -/
theorem exists_algEquiv_tensorProduct :
    ∃ e : SuperSymmetricAlgebra g ≃ₐ[R]
        SymmetricAlgebra R (g.part 0) ⊗[R] ExteriorAlgebra R (g.part 1),
      (∀ x : g.part 0, e (ι g x) = SymmetricAlgebra.ι R _ x ⊗ₜ 1) ∧
        ∀ y : g.part 1, e (ι g y) = 1 ⊗ₜ ExteriorAlgebra.ι R y := by
  refine ⟨AlgEquiv.ofAlgHom (toTensorProduct g) (ofTensorProduct g) ?_ ?_,
    fun x => (toTensorProduct_ι g x).trans (partsMap_even g x),
    fun y => (toTensorProduct_ι g y).trans (partsMap_odd g y)⟩
  · refine Algebra.TensorProduct.ext ?_ ?_
    · refine (AlgHom.cancel_right (SymmetricAlgebra.algHom_surjective R _)).1
        (TensorAlgebra.hom_ext (LinearMap.ext fun x => ?_))
      change toTensorProduct g (ofTensorProduct g (SymmetricAlgebra.ι R _ x ⊗ₜ 1)) =
        SymmetricAlgebra.ι R _ x ⊗ₜ 1
      rw [ofTensorProduct_even, toTensorProduct_ι, partsMap_even]
    · refine ExteriorAlgebra.hom_ext (LinearMap.ext fun y => ?_)
      change toTensorProduct g (ofTensorProduct g (1 ⊗ₜ ExteriorAlgebra.ι R y)) =
        1 ⊗ₜ ExteriorAlgebra.ι R y
      rw [ofTensorProduct_odd, toTensorProduct_ι, partsMap_odd]
  · refine UniversalEnveloping.hom_ext (LinearMap.ext fun x => ?_)
    change ofTensorProduct g (toTensorProduct g (ι g x)) = ι g x
    have h : ∀ i, (i = 0 ∨ i = 1) → ∀ x ∈ g.part i,
        ofTensorProduct g (toTensorProduct g (ι g x)) = ι g x := by
      rintro i (rfl | rfl) x hx <;> lift x to g.part _ using hx <;> rw [toTensorProduct_ι]
      · rw [partsMap_even, ofTensorProduct_even]
      · rw [partsMap_odd, ofTensorProduct_odd]
    rw [← Submodule.projection_add_projection_eq_self g.isCompl x, map_add, map_add, map_add,
      h 0 (.inl rfl) _ (Submodule.projection_apply_mem _ _),
      h 1 (.inr rfl) _ (Submodule.projection_apply_mem _ _)]

end LieSuper.SuperSymmetricAlgebra

end
