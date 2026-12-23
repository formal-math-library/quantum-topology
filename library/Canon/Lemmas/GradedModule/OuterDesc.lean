import Canon.Lemmas.GradedModule.OuterProduct

/-!
# The universal property of the outer tensor product

Let `A` and `B` be graded algebras over `k`, `M` a graded `A`-module, `N` a graded `B`-module
and `Y` a graded module over `A ⊗ B`. A bilinear map `φ : M × N → Y` that satisfies
`φ (a m, b n) = (a ⊗ b) φ (m, n)` and adds the degrees factors through a morphism
`M ⊠ N ⟶ Y` of graded modules, which sends `m ⊗ n` to `φ (m, n)`.

* `GradedModuleCatB.outerLift`: the morphism of a `k`-bilinear map.
* `GradedModuleCatB.outerDesc`: the morphism of a biadditive map; bilinearity over `k` follows
  from the compatibility with the actions.
-/

universe u v

open CategoryTheory

open scoped TensorProduct

namespace GradedModuleCatB

variable {k : Type v} {A B : Type u} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ}
  {Y : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)}

section Lift

variable (φ : Base M →ₗ[k] Base N →ₗ[k] Base Y)

/-- The linear map induced by a bilinear map with `φ (a m, b n) = (a ⊗ b) φ (m, n)` commutes
with the actions of `A ⊗ B`. -/
theorem lift_outerAction
    (hsmul : ∀ (a : A) (b : B) (m : Base M) (n : Base N),
      φ (a • m) (b • n) = (a ⊗ₜ[k] b) • φ m n)
    (t : A ⊗[k] B) (y : Base M ⊗[k] Base N) :
    TensorProduct.lift φ (TensorProduct.outerAction k A B (Base M) (Base N) t y) =
      t • TensorProduct.lift φ y := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, LinearMap.zero_apply, map_zero, zero_smul]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, smul_zero]
    | tmul m n => exact hsmul a b m n
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, smul_add]
  | add t t' ht ht' => rw [map_add, LinearMap.add_apply, map_add, ht, ht', add_smul]

/-- The linear map induced by a bilinear map that adds the degrees preserves the degrees. -/
theorem lift_mem_deg
    (hdeg : ∀ (i j : ℤ) (m : Base M) (n : Base N), m ∈ Base.deg M i → n ∈ Base.deg N j →
      φ m n ∈ Base.deg Y (i + j)) {d : ℤ} {y : Base M ⊗[k] Base N}
    (hy : y ∈ Submodule.tensorGrading (Base.deg M) (Base.deg N) d) :
    TensorProduct.lift φ y ∈ Base.deg Y d := by
  refine Submodule.tensorGrading_induction_add
    (p := fun y => TensorProduct.lift φ y ∈ Base.deg Y d) ?_ ?_ ?_ hy
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro i j hij m hm n hn
    subst hij
    exact hdeg i j m n hm hn
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz

/-- The morphism out of `M ⊠ N` given by a bilinear map `φ` that is compatible with the
actions, `φ (a m, b n) = (a ⊗ b) φ (m, n)`, and adds the degrees. -/
noncomputable def outerLift
    (hsmul : ∀ (a : A) (b : B) (m : Base M) (n : Base N),
      φ (a • m) (b • n) = (a ⊗ₜ[k] b) • φ m n)
    (hdeg : ∀ (i j : ℤ) (m : Base M) (n : Base N), m ∈ Base.deg M i → n ∈ Base.deg N j →
      φ m n ∈ Base.deg Y (i + j)) : outer M N ⟶ Y :=
  ⟨{ toFun := TensorProduct.lift φ
     map_add' := map_add _
     map_smul' := lift_outerAction φ hsmul },
    fun _ _ hy => lift_mem_deg φ hdeg hy⟩

end Lift

section Desc

variable (φ : M →+ N →+ Y)
  (hsmul : ∀ (a : A) (b : B) (m : M) (n : N), φ (a • m) (b • n) = (a ⊗ₜ[k] b) • φ m n)

/-- A biadditive map `φ` with `φ (a m, b n) = (a ⊗ b) φ (m, n)` is bilinear over the ground
ring: take `a` or `b` in the image of the ground ring and the other one equal to `1`. -/
noncomputable def bilinearOfSMul : Base M →ₗ[k] Base N →ₗ[k] Base Y :=
  LinearMap.mk₂ k (fun m n => (φ m n : Y))
    (fun (m m' : M) (n : N) => congrArg (fun f : N →+ Y => f n) (map_add φ m m'))
    (fun (c : k) (m : M) (n : N) => by
      have h := hsmul (algebraMap k A c) 1 m n
      rw [one_smul] at h
      exact h)
    (fun (m : M) (n n' : N) => map_add (φ m) n n')
    (fun (c : k) (m : M) (n : N) => by
      have h := hsmul 1 (algebraMap k B c) m n
      rw [one_smul] at h
      refine h.trans ?_
      change _ = algebraMap k (A ⊗[k] B) c • φ m n
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul])

/-- The morphism out of `M ⊠ N` given by a biadditive map that is compatible with the actions
and adds the degrees. -/
noncomputable def outerDesc
    (hdeg : ∀ (i j : ℤ) (m : M) (n : N), m ∈ M.deg i → n ∈ N.deg j →
      φ m n ∈ Y.deg (i + j)) : outer M N ⟶ Y :=
  outerLift (bilinearOfSMul φ hsmul) hsmul hdeg

/-- The morphism `outerDesc φ` sends `m ⊗ n` to `φ (m, n)`. -/
theorem outerDesc_outerMk
    (hdeg : ∀ (i j : ℤ) (m : M) (n : N), m ∈ M.deg i → n ∈ N.deg j →
      φ m n ∈ Y.deg (i + j)) (m : M) (n : N) :
    (outerDesc φ hsmul hdeg).1 (outerMk M N m n) = φ m n :=
  rfl

end Desc

end GradedModuleCatB
