import Canon.GradedModule.Restriction
import Canon.KTheory.Functoriality
import Canon.Lemmas.GradedModule.Basic
import Canon.Lemmas.KTheory.IdemOperations
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Induction of graded modules and Grothendieck groups

Let `φ : A → B` be a homomorphism of graded rings that preserves degrees and need not preserve
`1`, and `M` a graded `A`-module. The induced module `B e ⊗_A M`, `e = φ 1`, is the quotient
of `B ⊗ M` by the relations `b φ(a) ⊗ m = b ⊗ a m`.

* `GradedModuleCatB.induceMk_mul_map`, `GradedModuleCatB.smul_induceMk`,
  `GradedModuleCatB.induce_induction`: the classes `b ⊗ m` satisfy the relations, `B` acts on
  the left factor, and they generate.
* `GradedModuleCatB.induceLift`: the `B`-linear map `b ⊗ m ↦ b • g m` out of the induced
  module, for an additive map `g : M → X` to a `B`-module with `g (a • m) = φ a • g m`.
* `GradedModuleCatB.restrict_additive`, `GradedModuleCatB.induce_additive`: restriction and
  induction are additive functors.
* `GradedModuleCatB.isFGProjective_induce`: induction sends finitely generated projective
  modules to finitely generated projective modules.
* `GradedModuleCatB.induceFGProjective`: induction, between the categories of finitely
  generated graded projective modules.
* `GradedModuleCatB.nonempty_induce_module_iso`: the module induced from the module cut out by a
  homogeneous idempotent matrix `p` is the module cut out by the entrywise image `φ(p)`.
* `KTheory.GradedK0.map_induceFGProjective`: the homomorphism of Grothendieck groups induced
  by the induction functor is `KTheory.GradedK0.mapHom`, the one given on idempotent matrices
  by `p ↦ φ(p)`.
-/

universe u w w'

open CategoryTheory TensorProduct IdemModule

namespace GradedModuleCatB

variable {A B : Type u} [Ring A] [Ring B] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {τ : Type w'} [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℤ → σ} [GradedRing 𝒜]
  {ℬ : ℤ → τ} [GradedRing ℬ] (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)

section Mk

variable (M : GradedModuleCatB 𝒜)

/-- In the induced module, `b φ(a) ⊗ m = b ⊗ a m`. -/
theorem induceMk_mul_map (b : B) (a : A) (m : M) :
    induceMk φ M (b * φ a) m = induceMk φ M b (a • m) := by
  have h : (b * φ a) ⊗ₜ[ℤ] m - b ⊗ₜ[ℤ] (a • m) ∈ induceRel φ M :=
    Submodule.subset_span ⟨b, a, m, rfl⟩
  have h' := (Submodule.Quotient.mk_eq_zero (induceRel φ M)).2 h
  rw [Submodule.Quotient.mk_sub, sub_eq_zero] at h'
  exact h'

/-- The ring `B` acts on the left factor of the classes `b ⊗ m`. -/
theorem smul_induceMk (b' b : B) (m : M) :
    b' • induceMk φ M b m = induceMk φ M (b' * b) m :=
  rfl

/-- The class of `b ⊗ m` is `b` times the class of `1 ⊗ m`. -/
theorem induceMk_eq_smul (b : B) (m : M) : induceMk φ M b m = b • induceMk φ M 1 m := by
  rw [smul_induceMk, mul_one]

/-- The class of `b ⊗ m` is additive in `b`. -/
theorem induceMk_add_left (b b' : B) (m : M) :
    induceMk φ M (b + b') m = induceMk φ M b m + induceMk φ M b' m := by
  show (Submodule.Quotient.mk ((b + b') ⊗ₜ[ℤ] m) : (B ⊗[ℤ] M) ⧸ induceRel φ M) = _
  rw [add_tmul]
  rfl

/-- The class of `b ⊗ m` is additive in `m`. -/
theorem induceMk_add_right (b : B) (m m' : M) :
    induceMk φ M b (m + m') = induceMk φ M b m + induceMk φ M b m' := by
  show (Submodule.Quotient.mk (b ⊗ₜ[ℤ] (m + m')) : (B ⊗[ℤ] M) ⧸ induceRel φ M) = _
  rw [tmul_add]
  rfl

/-- The class of `b ⊗ 0` is zero. -/
theorem induceMk_zero_right (b : B) : induceMk φ M b 0 = 0 := by
  have h := induceMk_add_right φ M b 0 0
  rwa [add_zero, left_eq_add] at h

/-- The class of `b ⊗ m`, as an additive map in `m`. -/
def induceMkHom (b : B) : M →+ (B ⊗[ℤ] M) ⧸ induceRel φ M where
  toFun := induceMk φ M b
  map_zero' := induceMk_zero_right φ M b
  map_add' := induceMk_add_right φ M b

/-- The class of `1 ⊗ a m` is `φ a` times the class of `1 ⊗ m`. -/
theorem induceMk_one_smul (a : A) (m : M) :
    induceMk φ M 1 (a • m) = φ a • induceMk φ M 1 m := by
  rw [smul_induceMk, mul_one, ← induceMk_mul_map, one_mul]

/-- A property of the elements of the induced module that holds for `0`, for sums and for the
classes `b ⊗ m` holds everywhere. -/
theorem induce_induction {motive : (B ⊗[ℤ] M) ⧸ induceRel φ M → Prop} (zero : motive 0)
    (add : ∀ y z, motive y → motive z → motive (y + z))
    (mk : ∀ (b : B) (m : M), motive (induceMk φ M b m))
    (y : (B ⊗[ℤ] M) ⧸ induceRel φ M) : motive y := by
  induction y using Submodule.Quotient.induction_on with
  | H t =>
    induction t using TensorProduct.induction_on with
    | zero => exact zero
    | add t t' ht ht' => exact add _ _ ht ht'
    | tmul b m => exact mk b m

end Mk

section Lift

variable {M : GradedModuleCatB 𝒜} {X : Type*} [AddCommGroup X] [Module B X]

/-- The `B`-linear map `b ⊗ m ↦ b • g m` out of the induced module `B e ⊗_A M`, for an
additive map `g` from `M` to a `B`-module with `g (a • m) = φ a • g m`. -/
noncomputable def induceLift (g : M →+ X) (hg : ∀ (a : A) (m : M), g (a • m) = φ a • g m) :
    (B ⊗[ℤ] M) ⧸ induceRel φ M →ₗ[B] X :=
  Submodule.liftQ (induceRel φ M)
    (TensorProduct.AlgebraTensorModule.lift
      (LinearMap.toSpanSingleton B (M →ₗ[ℤ] X) g.toIntLinearMap))
    (Submodule.span_le.2 (by
      rintro _ ⟨b, a, m, rfl⟩
      show TensorProduct.AlgebraTensorModule.lift
        (LinearMap.toSpanSingleton B (M →ₗ[ℤ] X) g.toIntLinearMap)
          ((b * φ a) ⊗ₜ[ℤ] m - b ⊗ₜ[ℤ] (a • m)) = 0
      simp [hg, mul_smul]))

/-- The map `induceLift φ g hg` sends the class of `b ⊗ m` to `b • g m`. -/
theorem induceLift_mk (g : M →+ X) (hg : ∀ (a : A) (m : M), g (a • m) = φ a • g m) (b : B)
    (m : M) : induceLift φ g hg (induceMk φ M b m) = b • g m :=
  rfl

end Lift

section Additive

/-- Restriction along `φ` is an additive functor. -/
instance restrict_additive : (restrict φ hφ).Additive where
  map_add := hom_ext_apply fun _ => rfl

/-- Induction along `φ` is an additive functor. -/
instance induce_additive : (induce φ hφ).Additive where
  map_add {M _ f g} := hom_ext (GradedModule.quotient_tensor_hom_ext (induceRel φ M)
    fun b m => induceMk_add_right φ _ b (f.1 m) (g.1 m))

end Additive

section Projective

variable (M : GradedModuleCatB 𝒜)

/-- The module induced from a finitely generated module is finitely generated: the classes
`1 ⊗ m` of the generators `m` generate it. -/
theorem finite_induce [Module.Finite A M] : Module.Finite B ((B ⊗[ℤ] M) ⧸ induceRel φ M) := by
  classical
  obtain ⟨S, hS⟩ := (Module.finite_def.1 ‹Module.Finite A M› : (⊤ : Submodule A M).FG)
  refine Module.finite_def.2 ⟨S.image (induceMk φ M 1), eq_top_iff.2 fun y hy => ?_⟩
  clear hy
  have key : ∀ m : M,
      induceMk φ M 1 m ∈ Submodule.span B (↑(S.image (induceMk φ M 1)) : Set _) := by
    intro m
    have hm : m ∈ Submodule.span A (S : Set M) := hS ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hm))
    | zero => rw [induceMk_zero_right]; exact zero_mem _
    | add m m' _ _ hm hm' => rw [induceMk_add_right]; exact add_mem hm hm'
    | smul a m _ hm => rw [induceMk_one_smul]; exact Submodule.smul_mem _ _ hm
  induction y using induce_induction φ M with
  | zero => exact zero_mem _
  | add y z hy hz => exact add_mem hy hz
  | mk b m => rw [induceMk_eq_smul]; exact Submodule.smul_mem _ _ (key m)

/-- The module induced from a projective module is projective: a splitting
`m ↦ ∑ x, s m x • x` of the free cover of `M` gives the splitting
`b ⊗ m ↦ ∑ x, b φ(s m x) • x` of the free cover of the induced module. -/
theorem projective_induce [Module.Projective A M] :
    Module.Projective B ((B ⊗[ℤ] M) ⧸ induceRel φ M) := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def.1 ‹Module.Projective A M›
  let g : M →+ (M →₀ B) :=
    (Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom).comp s.toAddMonoidHom
  have hg : ∀ (a : A) (m : M), g (a • m) = φ a • g m := by
    intro a m
    show Finsupp.mapRange φ (map_zero φ) (s (a • m)) =
      φ a • Finsupp.mapRange φ (map_zero φ) (s m)
    rw [map_smul]
    ext x
    simp
  have key : ∀ m : M, Finsupp.linearCombination B (induceMk φ M 1) (g m) = induceMk φ M 1 m := by
    intro m
    show Finsupp.linearCombination B (induceMk φ M 1) (Finsupp.mapRange φ (map_zero φ) (s m)) =
      induceMk φ M 1 m
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (fun x => by rw [zero_smul])]
    have h : ∀ (x : M) (a : A), φ a • induceMk φ M 1 x = induceMkHom φ M 1 (a • x) :=
      fun x a => (induceMk_one_smul φ M a x).symm
    simp only [h]
    rw [← map_finsuppSum]
    have h' := hs m
    rw [Finsupp.linearCombination_apply] at h'
    simp only [id] at h'
    rw [h']
    rfl
  refine Module.Projective.of_split (induceLift φ g hg)
    (Finsupp.linearCombination B (induceMk φ M 1))
    (GradedModule.quotient_tensor_hom_ext (induceRel φ M) fun b m => ?_)
  show Finsupp.linearCombination B (induceMk φ M 1) (induceLift φ g hg (induceMk φ M b m)) =
    induceMk φ M b m
  rw [induceLift_mk, map_smul, key, ← induceMk_eq_smul]

/-- Induction sends finitely generated projective graded modules to finitely generated
projective graded modules. -/
theorem isFGProjective_induce {M : GradedModuleCatB 𝒜} (hM : isFGProjective 𝒜 M) :
    isFGProjective ℬ ((induce φ hφ).obj M) := by
  have h1 : Module.Finite A M := hM.1
  have h2 : Module.Projective A M := hM.2
  exact ⟨finite_induce φ M, projective_induce φ M⟩

end Projective

/-- Induction along `φ`, as a functor between the categories of finitely generated graded
projective modules. -/
noncomputable def induceFGProjective :
    (isFGProjective 𝒜).FullSubcategory ⥤ (isFGProjective ℬ).FullSubcategory :=
  ObjectProperty.lift (isFGProjective ℬ) ((isFGProjective 𝒜).ι ⋙ induce φ hφ)
    fun M => isFGProjective_induce φ hφ M.property

/-- Induction between the categories of finitely generated graded projective modules is an
additive functor. -/
instance induceFGProjective_additive : (induceFGProjective φ hφ).Additive where
  map_add {M N f g} := by
    apply (isFGProjective ℬ).ι.map_injective
    exact (induce φ hφ).map_add (f := f.hom) (g := g.hom)

section Idem

variable {ι : Type} [Fintype ι] (P : Datum 𝒜 ι)

/-- The row vector underlying an element of the module cut out by a homogeneous idempotent
matrix. -/
def vec (v : P.module) : ι → A :=
  Subtype.val (p := fun x => x ∈ IdemModule.carrier P.matrix) v

/-- The entrywise image under `φ` of a row vector `v` with `v p = v`: a row vector fixed by
the entrywise image of `p`. -/
def mapVec : P.module →+ (P.map φ.toAddMonoidHom (map_mul φ) hφ).module where
  toFun := fun v : IdemModule.carrier P.matrix => (⟨fun i => φ ((v : ι → A) i), by
    rw [IdemModule.mem_carrier]
    funext j
    have h := congrArg φ (congrFun (IdemModule.mem_carrier.1 v.2) j)
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul] at h
    exact h⟩ : IdemModule.carrier (P.matrix.map φ.toAddMonoidHom))
  map_zero' := Subtype.ext (funext fun _ => map_zero φ)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add φ _ _)

/-- The entries of the image of a row vector are the images of its entries. -/
theorem vec_mapVec (v : P.module) (i : ι) :
    vec (P.map φ.toAddMonoidHom (map_mul φ) hφ) (mapVec φ hφ P v) i = φ (vec P v i) :=
  rfl

/-- The `B`-linear map from the module induced from the module cut out by `p` to the module
cut out by `φ(p)`: the class of `b ⊗ v` goes to `b φ(v)`. -/
noncomputable def induceToModule :
    (B ⊗[ℤ] P.module) ⧸ induceRel φ P.module →ₗ[B]
      (P.map φ.toAddMonoidHom (map_mul φ) hφ).module :=
  induceLift φ (mapVec φ hφ P) fun a _ => Subtype.ext (funext fun _ => map_mul φ a _)

/-- The map `induceToModule` sends the class of `b ⊗ v` to `b φ(v)`. -/
theorem induceToModule_mk (b : B) (v : P.module) :
    induceToModule φ hφ P (induceMk φ P.module b v) = b • mapVec φ hφ P v :=
  rfl

/-- The map `induceToModule` preserves degrees. -/
theorem induceToModule_mem_deg {n : ℤ} {y : (B ⊗[ℤ] P.module) ⧸ induceRel φ P.module}
    (hy : y ∈ GradedModule.quotientTensorDeg ℬ (induceRel φ P.module) P.module.deg n) :
    induceToModule φ hφ P y ∈ (P.map φ.toAddMonoidHom (map_mul φ) hφ).module.deg n := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i, j, b, v, hb, hv, h, rfl⟩ := hy
    intro l
    show b * φ (vec P v l) ∈ ℬ (n - P.shift l)
    have h1 : vec P v l ∈ 𝒜 (j - P.shift l) := hv l
    have h2 := SetLike.GradedMul.mul_mem hb (hφ _ _ h1)
    rwa [show i + (j - P.shift l) = n - P.shift l by omega] at h2
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | neg y _ hy => rw [map_neg]; exact neg_mem hy

variable [DecidableEq ι]

/-- The `i`-th row of a homogeneous idempotent matrix, as an element of the module that the
matrix cuts out. -/
def moduleRow (i : ι) : P.module :=
  row P.idem i

/-- The entries of the `i`-th row. -/
theorem vec_moduleRow (i j : ι) : vec P (moduleRow P i) j = P.matrix i j :=
  coe_row P.idem i j

/-- Every element of the module cut out by `p` is the combination of the rows of `p` with its
own entries as coefficients. -/
theorem sum_vec_smul_moduleRow (v : P.module) : ∑ i, vec P v i • moduleRow P i = v :=
  sum_smul_row P.idem v

/-- The `i`-th row of `p` has degree `shift i`. -/
theorem moduleRow_mem_deg (i : ι) : moduleRow P i ∈ P.module.deg (P.shift i) :=
  row_mem_piece 𝒜 P.idem P.homog i

/-- The `B`-linear map from the module cut out by `φ(p)` to the module induced from the module
cut out by `p`: a row vector `w` goes to the sum of the classes of `w i ⊗ (row i of p)`. -/
noncomputable def moduleToInduce :
    (P.map φ.toAddMonoidHom (map_mul φ) hφ).module →ₗ[B]
      (B ⊗[ℤ] P.module) ⧸ induceRel φ P.module where
  toFun w := ∑ i, induceMk φ P.module (vec (P.map φ.toAddMonoidHom (map_mul φ) hφ) w i)
    (moduleRow P i)
  map_add' w w' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => induceMk_add_left φ P.module _ _ _
  map_smul' b w := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (smul_induceMk φ P.module b _ _).symm

/-- The value of `moduleToInduce` on a row vector. -/
theorem moduleToInduce_apply (w : (P.map φ.toAddMonoidHom (map_mul φ) hφ).module) :
    moduleToInduce φ hφ P w =
      ∑ i, induceMk φ P.module (vec (P.map φ.toAddMonoidHom (map_mul φ) hφ) w i)
        (moduleRow P i) :=
  rfl

/-- The image of the `i`-th row of `p` is the `i`-th row of `φ(p)`. -/
theorem mapVec_moduleRow (i : ι) :
    mapVec φ hφ P (moduleRow P i) = moduleRow (P.map φ.toAddMonoidHom (map_mul φ) hφ) i :=
  Subtype.ext (funext fun j =>
    (congrArg φ (vec_moduleRow P i j)).trans
      (vec_moduleRow (P.map φ.toAddMonoidHom (map_mul φ) hφ) i j).symm)

/-- The composite of `moduleToInduce` and `induceToModule` is the identity. -/
theorem induceToModule_moduleToInduce (w : (P.map φ.toAddMonoidHom (map_mul φ) hφ).module) :
    induceToModule φ hφ P (moduleToInduce φ hφ P w) = w := by
  rw [moduleToInduce_apply, map_sum]
  simp only [induceToModule_mk, mapVec_moduleRow]
  exact sum_vec_smul_moduleRow (P.map φ.toAddMonoidHom (map_mul φ) hφ) w

/-- The composite of `induceToModule` and `moduleToInduce` is the identity. -/
theorem moduleToInduce_induceToModule (y : (B ⊗[ℤ] P.module) ⧸ induceRel φ P.module) :
    moduleToInduce φ hφ P (induceToModule φ hφ P y) = y := by
  induction y using induce_induction φ P.module with
  | zero => rw [map_zero, map_zero]
  | add y z hy hz => rw [map_add, map_add, hy, hz]
  | mk b v =>
    rw [induceToModule_mk, map_smul, moduleToInduce_apply]
    have h : ∀ i, induceMk φ P.module
        (vec (P.map φ.toAddMonoidHom (map_mul φ) hφ) (mapVec φ hφ P v) i) (moduleRow P i) =
          induceMkHom φ P.module 1 (vec P v i • moduleRow P i) := fun i => by
      rw [vec_mapVec, ← one_mul (φ _), induceMk_mul_map]
      rfl
    simp only [h]
    rw [← map_sum, sum_vec_smul_moduleRow P v]
    exact (induceMk_eq_smul φ P.module b v).symm

/-- The map `moduleToInduce` preserves degrees. -/
theorem moduleToInduce_mem_deg {n : ℤ} {w : (P.map φ.toAddMonoidHom (map_mul φ) hφ).module}
    (hw : w ∈ (P.map φ.toAddMonoidHom (map_mul φ) hφ).module.deg n) :
    moduleToInduce φ hφ P w ∈
      GradedModule.quotientTensorDeg ℬ (induceRel φ P.module) P.module.deg n := by
  rw [moduleToInduce_apply]
  refine sum_mem fun i _ => ?_
  have h1 : vec (P.map φ.toAddMonoidHom (map_mul φ) hφ) w i ∈ ℬ (n - P.shift i) := hw i
  have h2 := GradedModule.mk_tmul_mem_quotientTensorDeg ℬ (induceRel φ P.module) h1
    (moduleRow_mem_deg P i)
  rwa [sub_add_cancel] at h2

omit [DecidableEq ι] in
/-- The module induced from the module cut out by a homogeneous idempotent matrix `p` is the
module cut out by the entrywise image `φ(p)`, with the same shifts. -/
theorem nonempty_induce_module_iso :
    Nonempty ((induce φ hφ).obj P.module ≅ (P.map φ.toAddMonoidHom (map_mul φ) hφ).module) := by
  classical
  exact ⟨{ hom := ⟨induceToModule φ hφ P, fun _ _ hy => induceToModule_mem_deg φ hφ P hy⟩
           inv := ⟨moduleToInduce φ hφ P, fun _ _ hw => moduleToInduce_mem_deg φ hφ P hw⟩
           hom_inv_id := hom_ext_apply fun y => moduleToInduce_induceToModule φ hφ P y
           inv_hom_id := hom_ext_apply fun w => induceToModule_moduleToInduce φ hφ P w }⟩

end Idem

end GradedModuleCatB

namespace KTheory.GradedK0

variable {A B : Type u} [Ring A] [Ring B] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {τ : Type w'} [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℤ → σ} [GradedRing 𝒜]
  {ℬ : ℤ → τ} [GradedRing ℬ] (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)

open GradedModuleCatB

/-- The class of the module induced from the module cut out by a homogeneous idempotent
matrix `p` is the class of the module cut out by `φ(p)`. -/
theorem of_induceFGProjective_obj {ι : Type} [Fintype ι] (P : Datum 𝒜 ι) :
    (SplitK0.of ((induceFGProjective φ hφ).obj P.obj) : GradedK0 ℬ) =
      ofIdem (P.map φ.toAddMonoidHom (map_mul φ) hφ) := by
  obtain ⟨e⟩ := nonempty_induce_module_iso φ hφ P
  exact of_iso (P := (induceFGProjective φ hφ).obj P.obj)
    (Q := (P.map φ.toAddMonoidHom (map_mul φ) hφ).obj) e

/-- The homomorphism of Grothendieck groups induced by the induction functor along `φ` is
`mapHom`: on the class of a homogeneous idempotent matrix `p` it is the class of `φ(p)`. -/
theorem map_induceFGProjective :
    SplitK0.map (induceFGProjective φ hφ) = mapHom φ.toAddMonoidHom (map_mul φ) hφ :=
  hom_ext_ofIdem fun _ P => by
    rw [mapHom_ofIdem]
    exact (SplitK0.map_of _ _).trans (of_induceFGProjective_obj φ hφ P)

end KTheory.GradedK0
