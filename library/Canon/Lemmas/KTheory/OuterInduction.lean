import Canon.Lemmas.GradedModule.OuterDesc
import Canon.Lemmas.GradedModule.OuterProjective
import Canon.Lemmas.KTheory.Induction

/-!
# The class of an induced outer tensor product

Let `A` and `B` be graded algebras over a commutative ring `k`, with gradings `𝒜` and `ℬ`, and
let `A ⊗ B` be graded by the total degree. For homogeneous idempotent matrices `p` over `A` and
`p'` over `B`, the outer tensor product of the modules cut out by `p` and `p'` is the module
over `A ⊗ B` cut out by the matrix with entries `p i k ⊗ p' j l`. Hence, for a degree-preserving
homomorphism `φ : A ⊗ B → C` of graded rings that need not preserve `1`, the product
`KTheory.GradedK0.extProd` of the classes of two finitely generated graded projective modules
`M` and `N` is the class of the module induced from the outer tensor product `M ⊠ N` along `φ`.

* `IdemModule.Datum.tensor`: the homogeneous idempotent matrix with entries `p i k ⊗ p' j l`.
* `GradedModuleCatB.nonempty_outer_module_iso`: the outer tensor product of the modules cut out
  by `p` and `p'` is the module cut out by `IdemModule.Datum.tensor`.
* `KTheory.GradedK0.extProd_of_of`: `extProd` sends `([M], [N])` to the class of the module
  induced from `M ⊠ N`.
-/

universe u v

open CategoryTheory IdemModule

open scoped TensorProduct

namespace IdemModule.Datum

variable {k : Type v} {A B : Type u} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} {ι ι' : Type} [Fintype ι] [Fintype ι']

variable (k A B) in
/-- The map `(a, b) ↦ a ⊗ b` from `A × B` to `A ⊗ B`, as a biadditive map. -/
noncomputable def tmulHom : A →+ B →+ A ⊗[k] B :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => a ⊗ₜ[k] b)
      fun b b' => TensorProduct.tmul_add a b b')
    fun a a' => AddMonoidHom.ext fun b => TensorProduct.add_tmul a a' b

/-- The homogeneous idempotent matrix over `A ⊗ B`, graded by the total degree, with the
entries `p i k ⊗ p' j l` and the shifts `d i + d' j`, for homogeneous idempotent matrices `p`
over `A` with shifts `d` and `p'` over `B` with shifts `d'`. -/
noncomputable def tensor (P : Datum 𝒜 ι) (P' : Datum ℬ ι') :
    Datum (Submodule.tensorGrading 𝒜 ℬ) (ι × ι') :=
  P.kron (tmulHom k A B) (fun _ _ _ _ => (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm)
    (fun _ _ _ _ ha hb => Submodule.tmul_mem_tensorGrading ha hb) P'

/-- The entries of `P.tensor P'`. -/
theorem tensor_matrix_apply (P : Datum 𝒜 ι) (P' : Datum ℬ ι') (x y : ι × ι') :
    (P.tensor P').matrix x y = P.matrix x.1 y.1 ⊗ₜ[k] P'.matrix x.2 y.2 :=
  rfl

/-- The shifts of `P.tensor P'`. -/
theorem tensor_shift_apply (P : Datum 𝒜 ι) (P' : Datum ℬ ι') (x : ι × ι') :
    (P.tensor P').shift x = P.shift x.1 + P'.shift x.2 :=
  rfl

end IdemModule.Datum

namespace GradedModuleCatB

variable {k : Type v} {A B : Type u} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {ι ι' : Type} [Fintype ι] [Fintype ι'] (P : Datum 𝒜 ι) (P' : Datum ℬ ι')

/-- The row vector with entries `v i ⊗ w j`, for row vectors `v` with `v p = v` and `w` with
`w p' = w`: an element of the module cut out by the matrix with entries `p i k ⊗ p' j l`. -/
noncomputable def tensorVec : P.module →+ P'.module →+ (P.tensor P').module :=
  AddMonoidHom.mk' (fun v => AddMonoidHom.mk'
      (fun w => (⟨fun x => vec P v x.1 ⊗ₜ[k] vec P' w x.2, by
        rw [IdemModule.mem_carrier]
        funext y
        have hv := congrFun (IdemModule.mem_carrier.1 v.2) y.1
        have hw := congrFun (IdemModule.mem_carrier.1 w.2) y.2
        simp only [Matrix.vecMul, dotProduct] at hv hw ⊢
        rw [Fintype.sum_prod_type]
        simp only [Datum.tensor_matrix_apply, Algebra.TensorProduct.tmul_mul_tmul]
        simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul]
        exact congrArg₂ (· ⊗ₜ[k] ·) hv hw⟩ : IdemModule.carrier (P.tensor P').matrix))
      fun w w' => Subtype.ext (funext fun x => TensorProduct.tmul_add _ _ _))
    fun v v' => AddMonoidHom.ext fun w => Subtype.ext (funext fun x => TensorProduct.add_tmul _ _ _)

/-- The entries of `tensorVec P P' v w`. -/
theorem vec_tensorVec (v : P.module) (w : P'.module) (x : ι × ι') :
    vec (P.tensor P') (tensorVec P P' v w) x = vec P v x.1 ⊗ₜ[k] vec P' w x.2 :=
  rfl

/-- The element `a ⊗ b` of `A ⊗ B` acts on the row vectors `v ⊗ w` through `a` on `v` and `b`
on `w`. -/
theorem tensorVec_smul (a : A) (b : B) (v : P.module) (w : P'.module) :
    tensorVec P P' (a • v) (b • w) = (a ⊗ₜ[k] b) • tensorVec P P' v w :=
  Subtype.ext (funext fun _ => (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm)

/-- The row vector `v ⊗ w` has degree `i + j` when `v` has degree `i` and `w` has degree
`j`. -/
theorem tensorVec_mem_deg {i j : ℤ} {v : P.module} {w : P'.module} (hv : v ∈ P.module.deg i)
    (hw : w ∈ P'.module.deg j) : tensorVec P P' v w ∈ (P.tensor P').module.deg (i + j) := by
  intro x
  have h := Submodule.tmul_mem_tensorGrading (k := k) (P := 𝒜) (Q := ℬ) (hv x.1) (hw x.2)
  rwa [show i - P.shift x.1 + (j - P'.shift x.2) = i + j - (P.tensor P').shift x by
    rw [Datum.tensor_shift_apply]; ring] at h

/-- The morphism from the outer tensor product of the modules cut out by `p` and `p'` to the
module cut out by the matrix with entries `p i k ⊗ p' j l`: it sends `v ⊗ w` to the row vector
with entries `v i ⊗ w j`. -/
noncomputable def outerToModule : outer P.module P'.module ⟶ (P.tensor P').module :=
  outerDesc (tensorVec P P') (tensorVec_smul P P') fun _ _ _ _ hv hw => tensorVec_mem_deg P P' hv hw

/-- The morphism `outerToModule` sends `v ⊗ w` to the row vector with entries `v i ⊗ w j`. -/
theorem outerToModule_outerMk (v : P.module) (w : P'.module) :
    (outerToModule P P').1 (outerMk P.module P'.module v w) = tensorVec P P' v w :=
  rfl

variable [DecidableEq ι] [DecidableEq ι']

/-- The row vector made from the rows `i` of `p` and `j` of `p'` is the row `(i, j)` of the
matrix with entries `p i k ⊗ p' j l`. -/
theorem tensorVec_moduleRow (x : ι × ι') :
    tensorVec P P' (moduleRow P x.1) (moduleRow P' x.2) = moduleRow (P.tensor P') x :=
  Subtype.ext (funext fun y => by
    have h1 := vec_moduleRow P x.1 y.1
    have h2 := vec_moduleRow P' x.2 y.2
    have h3 := vec_moduleRow (P.tensor P') x y
    rw [Datum.tensor_matrix_apply] at h3
    exact ((vec_tensorVec P P' _ _ y).trans (by rw [h1, h2])).trans h3.symm)

/-- The linear map from the module cut out by the matrix with entries `p i k ⊗ p' j l` to the
outer tensor product of the modules cut out by `p` and `p'`: a row vector `u` goes to the sum
of the elements `u (i, j) • (row i of p ⊗ row j of p')`. -/
noncomputable def moduleToOuter :
    (P.tensor P').module →ₗ[A ⊗[k] B] outer P.module P'.module where
  toFun u := ∑ x : ι × ι', vec (P.tensor P') u x •
    outerMk P.module P'.module (moduleRow P x.1) (moduleRow P' x.2)
  map_add' u u' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => add_smul _ _ _
  map_smul' t u := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_smul _ _ _

/-- The value of `moduleToOuter` on a row vector. -/
theorem moduleToOuter_apply (u : (P.tensor P').module) :
    moduleToOuter P P' u = ∑ x : ι × ι', vec (P.tensor P') u x •
      outerMk P.module P'.module (moduleRow P x.1) (moduleRow P' x.2) :=
  rfl

/-- The composite of `moduleToOuter` and `outerToModule` is the identity. -/
theorem outerToModule_moduleToOuter (u : (P.tensor P').module) :
    (outerToModule P P').1 (moduleToOuter P P' u) = u := by
  rw [moduleToOuter_apply, map_sum]
  simp only [map_smul, outerToModule_outerMk, tensorVec_moduleRow]
  exact sum_vec_smul_moduleRow (P.tensor P') u

/-- The composite of `outerToModule` and `moduleToOuter` is the identity. -/
theorem moduleToOuter_outerToModule (y : outer P.module P'.module) :
    moduleToOuter P P' ((outerToModule P P').1 y) = y := by
  induction y using outer_induction_mk with
  | zero => rw [map_zero, map_zero]
  | add y z hy hz => rw [map_add, map_add, hy, hz]
  | mk v w =>
    rw [outerToModule_outerMk, moduleToOuter_apply, Fintype.sum_prod_type]
    simp only [vec_tensorVec, outerMk_smul]
    simp only [← map_sum, ← AddMonoidHom.finsetSum_apply]
    rw [sum_vec_smul_moduleRow P v, sum_vec_smul_moduleRow P' w]

/-- The map `moduleToOuter` preserves degrees. -/
theorem moduleToOuter_mem_deg {n : ℤ} {u : (P.tensor P').module}
    (hu : u ∈ (P.tensor P').module.deg n) :
    moduleToOuter P P' u ∈ (outer P.module P'.module).deg n := by
  rw [moduleToOuter_apply]
  refine sum_mem fun x _ => ?_
  have h1 : vec (P.tensor P') u x ∈ Submodule.tensorGrading 𝒜 ℬ (n - (P.tensor P').shift x) :=
    hu x
  have h2 := (outer P.module P'.module).smul_mem h1
    (outerMk_mem_deg (moduleRow_mem_deg P x.1) (moduleRow_mem_deg P' x.2))
  rwa [Datum.tensor_shift_apply, sub_add_cancel] at h2

omit [DecidableEq ι] [DecidableEq ι'] in
/-- The outer tensor product of the modules cut out by homogeneous idempotent matrices `p`
over `A` and `p'` over `B` is the module over `A ⊗ B` cut out by the matrix with entries
`p i k ⊗ p' j l`, with the shifts `d i + d' j`. -/
theorem nonempty_outer_module_iso :
    Nonempty (outer P.module P'.module ≅ (P.tensor P').module) := by
  classical
  exact ⟨{ hom := outerToModule P P'
           inv := ⟨moduleToOuter P P', fun _ _ hu => moduleToOuter_mem_deg P P' hu⟩
           hom_inv_id := hom_ext_apply fun y => moduleToOuter_outerToModule P P' y
           inv_hom_id := hom_ext_apply fun u => outerToModule_moduleToOuter P P' u }⟩

end GradedModuleCatB

namespace KTheory.GradedK0

open GradedModuleCatB

variable {k : Type v} {A B C : Type u} [CommRing k] [Ring A] [Ring B] [Ring C] [Algebra k A]
  [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜]
  [GradedAlgebra ℬ] {τ : Type*} [SetLike τ C] [AddSubgroupClass τ C] {𝒞 : ℤ → τ} [GradedRing 𝒞]

/-- The module induced from an outer tensor product `M ⊠ N` of finitely generated graded
projective modules is finitely generated projective. -/
theorem isFGProjective_induce_outer (φ : A ⊗[k] B →ₙ+* C)
    (hφ : ∀ n, ∀ t ∈ Submodule.tensorGrading 𝒜 ℬ n, φ t ∈ 𝒞 n) {M : GradedModuleCatB 𝒜}
    {N : GradedModuleCatB ℬ} (hM : isFGProjective 𝒜 M) (hN : isFGProjective ℬ N) :
    isFGProjective 𝒞 ((induce φ hφ).obj (outer M N)) :=
  isFGProjective_induce φ hφ (isFGProjective_outer hM hN)

/-- **The product of two classes is the class of the induced outer tensor product.** Let
`φ : A ⊗ B → C` be a degree-preserving homomorphism of graded rings, which need not preserve
`1`, and `j` the biadditive map `(a, b) ↦ φ (a ⊗ b)`. The product `extProd j` of Grothendieck
groups, defined on homogeneous idempotent matrices by the Kronecker product along `j`, sends
the classes of finitely generated graded projective modules `M` over `A` and `N` over `B` to
the class of the module `C φ(1) ⊗_{A ⊗ B} (M ⊠ N)` induced from their outer tensor product. -/
theorem extProd_of_of (φ : A ⊗[k] B →ₙ+* C)
    (hφ : ∀ n, ∀ t ∈ Submodule.tensorGrading 𝒜 ℬ n, φ t ∈ 𝒞 n) (j : A →+ B →+ C)
    (hj : ∀ a a' b b', j (a * a') (b * b') = j a b * j a' b')
    (hdeg : ∀ (m n : ℤ) (a : A) (b : B), a ∈ 𝒜 m → b ∈ ℬ n → j a b ∈ 𝒞 (m + n))
    (hjφ : ∀ a b, j a b = φ (a ⊗ₜ[k] b)) (M : GradedModuleCatB 𝒜) (hM : isFGProjective 𝒜 M)
    (N : GradedModuleCatB ℬ) (hN : isFGProjective ℬ N) :
    extProd j hj hdeg (GradedK0.of M hM) (GradedK0.of N hN) =
      GradedK0.of ((induce φ hφ).obj (outer M N)) (isFGProjective_induce_outer φ hφ hM hN) := by
  obtain ⟨n, P, ⟨e⟩⟩ := Datum.exists_iso_module ⟨M, hM⟩
  obtain ⟨n', P', ⟨e'⟩⟩ := Datum.exists_iso_module ⟨N, hN⟩
  obtain ⟨e₁⟩ := nonempty_outer_module_iso P P'
  obtain ⟨e₂⟩ := nonempty_induce_module_iso φ hφ (P.tensor P')
  have h1 : (GradedK0.of M hM : GradedK0 𝒜) = ofIdem P := of_iso (P := ⟨M, hM⟩) (Q := P.obj) e
  have h2 : (GradedK0.of N hN : GradedK0 ℬ) = ofIdem P' :=
    of_iso (P := ⟨N, hN⟩) (Q := P'.obj) e'
  have h3 : (P.tensor P').map φ.toAddMonoidHom (map_mul φ) hφ = P.kron j hj hdeg P' :=
    Datum.ext' rfl (Matrix.ext fun x y => (hjφ _ _).symm)
  rw [h1, h2, extProd_ofIdem, ← h3]
  exact (of_iso (P := ⟨(induce φ hφ).obj (outer M N), isFGProjective_induce_outer φ hφ hM hN⟩)
    (Q := ((P.tensor P').map φ.toAddMonoidHom (map_mul φ) hφ).obj)
    ((induce φ hφ).mapIso (outerIso e e' ≪≫ e₁) ≪≫ e₂)).symm

end KTheory.GradedK0
