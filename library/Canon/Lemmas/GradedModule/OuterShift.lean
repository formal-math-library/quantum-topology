/-
Outer tensor products of shifted graded modules and of the regular modules.
-/
import Canon.GradedModule.Shift
import Canon.Lemmas.GradedModule.Examples
import Canon.Lemmas.GradedModule.OuterProjective
import Canon.Lemmas.GradedModule.Shift

/-!
# Outer tensor products, shifts and the regular module

For graded algebras `A` and `B` over a commutative ring `k`, the outer tensor product of
graded modules turns shifts into shifts, `M{a} ⊠ N{b} ≅ (M ⊠ N){a + b}`, and the outer tensor
product of the regular modules of `A` and `B` is the regular module of `A ⊗ B`.
-/

universe u v

open CategoryTheory

open scoped TensorProduct

namespace Submodule

variable {k : Type*} [CommRing k] {Λ : Type*} [AddCommGroup Λ] {M N M' N' : Type*}
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup M'] [Module k M']
  [AddCommGroup N'] [Module k N']

/-- The tensor product of two linear maps that shift the degree by `a` and by `b` shifts the
degree by `a + b`. -/
theorem map_mem_tensorGrading_add {P : Λ → Submodule k M} {Q : Λ → Submodule k N}
    {P' : Λ → Submodule k M'} {Q' : Λ → Submodule k N'} {f : M →ₗ[k] M'} {g : N →ₗ[k] N'}
    {a b : Λ} (hf : ∀ i, ∀ v ∈ P i, f v ∈ P' (i + a)) (hg : ∀ j, ∀ w ∈ Q j, g w ∈ Q' (j + b))
    {x : Λ} {t : M ⊗[k] N} (ht : t ∈ tensorGrading P Q x) :
    TensorProduct.map f g t ∈ tensorGrading P' Q' (x + (a + b)) := by
  refine tensorGrading_induction
    (p := fun t => TensorProduct.map f g t ∈ tensorGrading P' Q' (x + (a + b))) ?_ ?_ ?_ ?_ ht
  · rw [map_zero]; exact zero_mem _
  · rintro i j rfl v hv w hw
    have h : i + j + (a + b) = i + a + (j + b) := by abel
    rw [TensorProduct.map_tmul, h]
    exact tmul_mem_tensorGrading (hf i v hv) (hg j w hw)
  · intro s t hs ht
    rw [map_add]; exact add_mem hs ht
  · intro c t ht
    rw [map_smul]; exact smul_mem _ c ht

end Submodule

namespace GradedModuleCatB

variable {k : Type v} {A B : Type u} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

section Shift

/-- A shifted graded module over a graded `k`-algebra, as a module over `k`, is the module
itself. -/
def Base.shiftEquiv (M : GradedModuleCatB 𝒜) (a : ℤ) : Base (M.shift a) ≃ₗ[k] Base M where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identification of a shifted module with the module commutes with the action of the
algebra. -/
theorem Base.shiftEquiv_smul (M : GradedModuleCatB 𝒜) (a : ℤ) (r : A) (x : Base (M.shift a)) :
    Base.shiftEquiv M a (r • x) = r • Base.shiftEquiv M a x :=
  rfl

/-- The identification of a module with its shift commutes with the action of the algebra. -/
theorem Base.shiftEquiv_symm_smul (M : GradedModuleCatB 𝒜) (a : ℤ) (r : A) (x : Base M) :
    (Base.shiftEquiv M a).symm (r • x) = r • (Base.shiftEquiv M a).symm x :=
  rfl

/-- The `k`-linear identification of the tensor product of two shifted modules with the
tensor product of the modules. -/
noncomputable def Base.outerShiftEquiv (M : GradedModuleCatB 𝒜) (N : GradedModuleCatB ℬ)
    (a b : ℤ) : Base (M.shift a) ⊗[k] Base (N.shift b) ≃ₗ[k] Base M ⊗[k] Base N :=
  TensorProduct.congr (Base.shiftEquiv M a) (Base.shiftEquiv N b)

/-- The outer tensor product turns shifts into shifts: `M{a} ⊠ N{b}` is `(M ⊠ N){a + b}`, by
the map `m ⊗ n ↦ m ⊗ n`. -/
noncomputable def outerShiftIso (M : GradedModuleCatB 𝒜) (N : GradedModuleCatB ℬ) (a b : ℤ) :
    outer (M.shift a) (N.shift b) ≅ (outer M N).shift (a + b) where
  hom := ⟨{ toFun := Base.outerShiftEquiv M N a b
            map_add' := map_add _
            map_smul' := TensorProduct.map_outerAction (Base.shiftEquiv M a).toLinearMap
              (Base.shiftEquiv N b).toLinearMap (Base.shiftEquiv_smul M a)
              (Base.shiftEquiv_smul N b) },
    fun d x hx => by
      have h := Submodule.map_mem_tensorGrading_add (P := Base.deg (M.shift a))
        (Q := Base.deg (N.shift b)) (P' := Base.deg M) (Q' := Base.deg N)
        (f := (Base.shiftEquiv M a).toLinearMap) (g := (Base.shiftEquiv N b).toLinearMap)
        (a := -a) (b := -b) (fun i v hv => by rwa [← sub_eq_add_neg])
        (fun j w hw => by rwa [← sub_eq_add_neg]) hx
      rwa [← neg_add, ← sub_eq_add_neg] at h⟩
  inv := ⟨{ toFun := (Base.outerShiftEquiv M N a b).symm
            map_add' := map_add _
            map_smul' := TensorProduct.map_outerAction (Base.shiftEquiv M a).symm.toLinearMap
              (Base.shiftEquiv N b).symm.toLinearMap (Base.shiftEquiv_symm_smul M a)
              (Base.shiftEquiv_symm_smul N b) },
    fun d x hx => by
      have h := Submodule.map_mem_tensorGrading_add (P := Base.deg M) (Q := Base.deg N)
        (P' := Base.deg (M.shift a)) (Q' := Base.deg (N.shift b))
        (f := (Base.shiftEquiv M a).symm.toLinearMap)
        (g := (Base.shiftEquiv N b).symm.toLinearMap) (a := a) (b := b)
        (fun i v hv => (mem_shift_deg a (i + a) M v).2 (by rwa [add_sub_cancel_right]))
        (fun j w hw => (mem_shift_deg b (j + b) N w).2 (by rwa [add_sub_cancel_right])) hx
      rwa [sub_add_cancel] at h⟩
  hom_inv_id := hom_ext_apply fun x => (Base.outerShiftEquiv M N a b).symm_apply_apply x
  inv_hom_id := hom_ext_apply fun x => (Base.outerShiftEquiv M N a b).apply_symm_apply x

/-- The outer tensor product turns shifts into shifts. -/
theorem nonempty_outer_shift_iso (M : GradedModuleCatB 𝒜) (N : GradedModuleCatB ℬ) (a b : ℤ) :
    Nonempty (outer (M.shift a) (N.shift b) ≅ (outer M N).shift (a + b)) :=
  ⟨outerShiftIso M N a b⟩

end Shift

section Regular

/-- The regular module of a graded `k`-algebra, as a module over `k`, is the algebra. -/
def Base.regularEquiv (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] : Base (regular 𝒜) ≃ₗ[k] A where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' r x := (Algebra.smul_def r (show A from x)).symm
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identification of the regular module with the algebra commutes with the action of
the algebra. -/
theorem Base.regularEquiv_smul (a : A) (x : Base (regular 𝒜)) :
    Base.regularEquiv 𝒜 (a • x) = a • Base.regularEquiv 𝒜 x :=
  rfl

/-- The identification of the algebra with its regular module commutes with the action of the
algebra. -/
theorem Base.regularEquiv_symm_smul (a x : A) :
    (Base.regularEquiv 𝒜).symm (a • x) = a • (Base.regularEquiv 𝒜).symm x :=
  rfl

/-- The `k`-linear identification of the tensor product of the regular modules of `A` and `B`
with `A ⊗ B`. -/
noncomputable def Base.outerRegularEquiv (𝒜 : ℤ → Submodule k A) (ℬ : ℤ → Submodule k B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] :
    Base (regular 𝒜) ⊗[k] Base (regular ℬ) ≃ₗ[k] A ⊗[k] B :=
  TensorProduct.congr (Base.regularEquiv 𝒜) (Base.regularEquiv ℬ)

/-- The identification of the tensor product of the regular modules with `A ⊗ B` turns the
action of `A ⊗ B` into multiplication on the left. -/
theorem Base.outerRegularEquiv_smul (t : A ⊗[k] B) (y : outer (regular 𝒜) (regular ℬ)) :
    Base.outerRegularEquiv 𝒜 ℬ (t • y) = t * Base.outerRegularEquiv 𝒜 ℬ y := by
  have h := TensorProduct.map_outerAction (Base.regularEquiv 𝒜).toLinearMap
    (Base.regularEquiv ℬ).toLinearMap Base.regularEquiv_smul Base.regularEquiv_smul t y
  rw [TensorProduct.outerAction_self] at h
  exact h

/-- The inverse of the identification of the tensor product of the regular modules with
`A ⊗ B` turns multiplication on the left into the action of `A ⊗ B`. -/
theorem Base.outerRegularEquiv_symm_mul (t y : A ⊗[k] B) :
    (show outer (regular 𝒜) (regular ℬ) from (Base.outerRegularEquiv 𝒜 ℬ).symm (t * y)) =
      t • (show outer (regular 𝒜) (regular ℬ) from (Base.outerRegularEquiv 𝒜 ℬ).symm y) := by
  have h := TensorProduct.map_outerAction (Base.regularEquiv 𝒜).symm.toLinearMap
    (Base.regularEquiv ℬ).symm.toLinearMap Base.regularEquiv_symm_smul
    Base.regularEquiv_symm_smul t y
  rw [TensorProduct.outerAction_self] at h
  exact h

/-- The outer tensor product of the regular modules of `A` and `B` is the regular module of
`A ⊗ B`. -/
noncomputable def outerRegularIso :
    outer (regular 𝒜) (regular ℬ) ≅ regular (Submodule.tensorGrading 𝒜 ℬ) where
  hom := ⟨{ toFun := Base.outerRegularEquiv 𝒜 ℬ
            map_add' := map_add _
            map_smul' := Base.outerRegularEquiv_smul },
    fun _ _ hx => Submodule.map_mem_tensorGrading (P := Base.deg (regular 𝒜))
      (Q := Base.deg (regular ℬ)) (P' := 𝒜) (Q' := ℬ)
      (f := (Base.regularEquiv 𝒜).toLinearMap) (g := (Base.regularEquiv ℬ).toLinearMap)
      (fun _ _ hv => hv) (fun _ _ hw => hw) hx⟩
  inv := ⟨{ toFun := (Base.outerRegularEquiv 𝒜 ℬ).symm
            map_add' := map_add _
            map_smul' := Base.outerRegularEquiv_symm_mul },
    fun _ _ hx => Submodule.map_mem_tensorGrading (P := 𝒜) (Q := ℬ)
      (P' := Base.deg (regular 𝒜)) (Q' := Base.deg (regular ℬ))
      (f := (Base.regularEquiv 𝒜).symm.toLinearMap)
      (g := (Base.regularEquiv ℬ).symm.toLinearMap) (fun _ _ hv => hv) (fun _ _ hw => hw) hx⟩
  hom_inv_id := hom_ext_apply fun x => (Base.outerRegularEquiv 𝒜 ℬ).symm_apply_apply x
  inv_hom_id := hom_ext_apply fun x => (Base.outerRegularEquiv 𝒜 ℬ).apply_symm_apply x

/-- The outer tensor product of the regular modules is the regular module. -/
theorem nonempty_outer_regular_iso :
    Nonempty (outer (regular 𝒜) (regular ℬ) ≅ regular (Submodule.tensorGrading 𝒜 ℬ)) :=
  ⟨outerRegularIso⟩

end Regular

end GradedModuleCatB
