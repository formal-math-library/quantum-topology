/-
The outer tensor product of graded modules over two graded algebras.
-/
import Canon.GradedModule.Basic
import Canon.Lemmas.GradedModule.Basic
import Canon.Lemmas.GradedModule.Internal
import Canon.Lemmas.GradedModule.TensorGrading
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The outer tensor product of graded modules

Let `A` and `B` be graded algebras over a commutative ring `k`, with gradings `𝒜` and `ℬ`, and
let `A ⊗ B` be graded by the total degree (`Submodule.tensorGrading 𝒜 ℬ`). For a graded
`A`-module `M` and a graded `B`-module `N`, the outer tensor product `M ⊠ N` is the graded
`A ⊗ B`-module `M ⊗ N`, the tensor product over `k`, on which `a ⊗ b` sends `m ⊗ n` to
`a m ⊗ b n` and whose part of degree `x` is spanned by the tensors of homogeneous elements
whose degrees add up to `x`.

## Main definitions

* `TensorProduct.outerAction`: the action of `A ⊗ B` on `M ⊗ N`, as a homomorphism of
  algebras to the endomorphisms of `M ⊗ N`.
* `GradedModuleCatB.Base M`: a graded module over a graded `k`-algebra, as a module over `k`.
* `GradedModuleCatB.Base.deg M`: its homogeneous components, as `k`-submodules.
* `GradedModuleCatB.outer M N`: the graded `A ⊗ B`-module `M ⊠ N`.
* `GradedModuleCatB.outerMk M N m n`: the element `m ⊗ n` of `M ⊠ N`.
* `GradedModuleCatB.outerMap f g`: the morphism `f ⊠ g`.
-/

universe u v

open CategoryTheory

open scoped TensorProduct

namespace TensorProduct

variable {k A B : Type*} {M : Type u} {N : Type v} [CommRing k] [Ring A] [Ring B]
  [Algebra k A] [Algebra k B] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module B N] [IsScalarTower k B N]

variable (k A B M N) in
/-- The action of `A ⊗ B` on `M ⊗ N`, for an `A`-module `M` and a `B`-module `N`: the
homomorphism of algebras from `A ⊗ B` to the endomorphisms of `M ⊗ N` that sends `a ⊗ b` to
the map `m ⊗ n ↦ a m ⊗ b n`. -/
noncomputable def outerAction : A ⊗[k] B →ₐ[k] Module.End k (M ⊗[k] N) :=
  Algebra.TensorProduct.lift
    ((Module.End.rTensorAlgHom k M N).comp (Algebra.lsmul k k M))
    ((Module.End.lTensorAlgHom k N M).comp (Algebra.lsmul k k N))
    fun a b => LinearMap.ext fun t => by
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | tmul m n => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The element `a ⊗ b` sends `m ⊗ n` to `a m ⊗ b n`. -/
theorem outerAction_tmul_tmul (a : A) (b : B) (m : M) (n : N) :
    outerAction k A B M N (a ⊗ₜ[k] b) (m ⊗ₜ[k] n) = (a • m) ⊗ₜ[k] (b • n) :=
  rfl

/-- The tensor product of two linear maps that commute with the actions of `A` and of `B`
commutes with the action of `A ⊗ B`. -/
theorem map_outerAction {M' : Type u} {N' : Type v} [AddCommGroup M'] [Module k M']
    [Module A M'] [IsScalarTower k A M'] [AddCommGroup N'] [Module k N'] [Module B N']
    [IsScalarTower k B N']
    (f : M →ₗ[k] M') (g : N →ₗ[k] N') (hf : ∀ (a : A) (m : M), f (a • m) = a • f m)
    (hg : ∀ (b : B) (n : N), g (b • n) = b • g n) (t : A ⊗[k] B) (y : M ⊗[k] N) :
    TensorProduct.map f g (outerAction k A B M N t y) =
      outerAction k A B M' N' t (TensorProduct.map f g y) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, LinearMap.zero_apply, map_zero, map_zero, LinearMap.zero_apply]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul m n =>
      rw [outerAction_tmul_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        outerAction_tmul_tmul, hf, hg]
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]
  | add t t' ht ht' =>
    rw [map_add, LinearMap.add_apply, map_add, ht, ht', map_add, LinearMap.add_apply]

end TensorProduct

namespace Submodule

variable {k : Type*} [CommRing k] {Λ : Type*} [AddCommGroup Λ] {M N : Type*} [AddCommGroup M]
  [Module k M] [AddCommGroup N] [Module k N]

/-- A property of the elements of degree `x` of a tensor product holds as soon as it holds for
the pure tensors of degree `x` and is stable under sums: the multiples of such a tensor by
scalars are again such tensors. -/
theorem tensorGrading_induction_add {P : Λ → Submodule k M} {Q : Λ → Submodule k N} {x : Λ}
    {p : M ⊗[k] N → Prop} (h0 : p 0)
    (htmul : ∀ a b, a + b = x → ∀ v ∈ P a, ∀ w ∈ Q b, p (v ⊗ₜ[k] w))
    (hadd : ∀ s t, p s → p t → p (s + t)) {t : M ⊗[k] N} (ht : t ∈ tensorGrading P Q x) :
    p t := by
  have h : ∀ c : k, p (c • t) := by
    refine tensorGrading_induction (p := fun t => ∀ c : k, p (c • t)) ?_ ?_ ?_ ?_ ht
    · intro c
      rw [smul_zero]
      exact h0
    · intro a b hab v hv w hw c
      rw [TensorProduct.smul_tmul']
      exact htmul a b hab _ (Submodule.smul_mem (P a) c hv) w hw
    · intro s t hs ht c
      rw [smul_add]
      exact hadd _ _ (hs c) (ht c)
    · intro c' t ht c
      rw [smul_smul]
      exact ht (c * c')
  have h1 := h 1
  rwa [one_smul] at h1

end Submodule

namespace GradedModuleCatB

variable {k : Type v} {A B : Type u} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- A graded module `M` over a graded `k`-algebra, as a module over the ground ring `k`: a
scalar acts through its image in the algebra. -/
def Base (M : GradedModuleCatB 𝒜) : Type u := M

namespace Base

variable (M : GradedModuleCatB 𝒜)

/-- The additive group of `Base M` is that of the graded module `M`. -/
instance instAddCommGroup : AddCommGroup (Base M) :=
  inferInstanceAs (AddCommGroup M)

/-- The module structure of `Base M` over the algebra `A` is that of the graded module `M`. -/
instance instModuleAlgebra : Module A (Base M) :=
  inferInstanceAs (Module A M)

/-- The module structure of `Base M` over the ground ring `k`: a scalar acts through its image in
the algebra `A`. -/
instance instModule : Module k (Base M) :=
  Module.compHom M (algebraMap k A)

/-- The actions of `k` and of `A` on `Base M` are compatible: `(r • a) • m = r • a • m`. -/
instance instIsScalarTower : IsScalarTower k A (Base M) :=
  ⟨fun r a m => by
    change (r • a) • (show M from m) = algebraMap k A r • a • (show M from m)
    rw [Algebra.smul_def, mul_smul]⟩

end Base

/-- The homogeneous component of degree `n` of a graded module over a graded `k`-algebra, as a
`k`-submodule: a scalar acts through its image in the algebra, which has degree `0`. -/
def Base.deg (M : GradedModuleCatB 𝒜) (n : ℤ) : Submodule k (Base M) where
  carrier := {x | (show M from x) ∈ M.deg n}
  add_mem' hx hy := (M.deg n).add_mem hx hy
  zero_mem' := (M.deg n).zero_mem
  smul_mem' r x hx := by
    have h := M.smul_mem (SetLike.algebraMap_mem_graded 𝒜 r) hx
    rwa [zero_add] at h

/-- A graded module is the internal direct sum of its homogeneous components, as
`k`-submodules. -/
theorem Base.isInternal_deg (M : GradedModuleCatB 𝒜) : DirectSum.IsInternal (Base.deg M) :=
  GradedModule.isInternal_of_coe_eq (fun _ => rfl) M.isInternal

/-- A morphism of graded modules over a graded `k`-algebra, as a `k`-linear map. -/
def Base.map {M M' : GradedModuleCatB 𝒜} (f : M ⟶ M') : Base M →ₗ[k] Base M' where
  toFun := f.1
  map_add' := map_add f.1
  map_smul' r x := map_smul f.1 (algebraMap k A r) x

/-- The outer tensor product `M ⊠ N` of a graded `A`-module `M` and a graded `B`-module `N`:
the graded module `M ⊗ N` over `A ⊗ B`, graded by the total degree, on which `a ⊗ b` sends
`m ⊗ n` to `a m ⊗ b n` and whose part of degree `x` is spanned by the tensors of homogeneous
elements whose degrees add up to `x`. -/
noncomputable def outer (M : GradedModuleCatB 𝒜) (N : GradedModuleCatB ℬ) :
    GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ) where
  carrier := Base M ⊗[k] Base N
  isModule := Module.compHom _
    (TensorProduct.outerAction k A B (Base M) (Base N) :
      A ⊗[k] B →+* Module.End k (Base M ⊗[k] Base N))
  deg x := (Submodule.tensorGrading (Base.deg M) (Base.deg N) x).toAddSubgroup
  isInternal := GradedModule.isInternal_of_coe_eq (fun _ => rfl)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (Submodule.iSupIndep_tensorGrading (Base.isInternal_deg M) (Base.isInternal_deg N))
      (Submodule.iSup_tensorGrading (Base.isInternal_deg M).submodule_iSup_eq_top
        (Base.isInternal_deg N).submodule_iSup_eq_top))
  smul_mem {i j t y} ht hy := by
    change TensorProduct.outerAction k A B (Base M) (Base N) t y ∈
      Submodule.tensorGrading (Base.deg M) (Base.deg N) (i + j)
    induction ht using Submodule.span_induction with
    | mem t h =>
      obtain ⟨p, q, rfl, a, ha, b, hb, rfl⟩ := h
      induction hy using Submodule.span_induction with
      | mem y h' =>
        obtain ⟨r, s, rfl, m, hm, n, hn, rfl⟩ := h'
        have h1 := Submodule.tmul_mem_tensorGrading (k := k) (P := Base.deg M)
          (Q := Base.deg N) (v := a • m) (w := b • n) (M.smul_mem ha hm) (N.smul_mem hb hn)
        have h2 : p + r + (q + s) = p + q + (r + s) := by abel
        rw [h2] at h1
        exact h1
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
      | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
    | zero => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    | add t t' _ _ ht ht' =>
      rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ht ht'
    | smul c t _ ht => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c ht

section Elements

variable (M : GradedModuleCatB 𝒜) (N : GradedModuleCatB ℬ)

/-- The element `m ⊗ n` of the outer tensor product `M ⊠ N`, additive in `m` and in `n`. -/
noncomputable def outerMk : M →+ N →+ outer M N :=
  AddMonoidHom.mk' (fun m => AddMonoidHom.mk'
      (fun n => ((show Base M from m) ⊗ₜ[k] (show Base N from n) : Base M ⊗[k] Base N))
      fun n n' => TensorProduct.tmul_add (show Base M from m) (show Base N from n)
        (show Base N from n'))
    fun m m' => AddMonoidHom.ext fun n =>
      TensorProduct.add_tmul (show Base M from m) (show Base M from m') (show Base N from n)

variable {M N}

/-- The element `a ⊗ b` of `A ⊗ B` sends `m ⊗ n` to `a m ⊗ b n`. -/
theorem outerMk_smul (a : A) (b : B) (m : M) (n : N) :
    (a ⊗ₜ[k] b) • outerMk M N m n = outerMk M N (a • m) (b • n) :=
  rfl

/-- The tensor product is taken over the ground ring: a scalar moves from one factor to the
other. -/
theorem outerMk_algebraMap_smul (r : k) (m : M) (n : N) :
    outerMk M N (algebraMap k A r • m) n = outerMk M N m (algebraMap k B r • n) :=
  TensorProduct.smul_tmul r (show Base M from m) (show Base N from n)

/-- The element `m ⊗ n` has degree `i + j` when `m` has degree `i` and `n` has degree `j`. -/
theorem outerMk_mem_deg {i j : ℤ} {m : M} {n : N} (hm : m ∈ M.deg i) (hn : n ∈ N.deg j) :
    outerMk M N m n ∈ (outer M N).deg (i + j) :=
  Submodule.tmul_mem_tensorGrading (k := k) (P := Base.deg M) (Q := Base.deg N) hm hn

/-- A property of the elements of `M ⊠ N` that holds for `0`, for the elements `m ⊗ n` and
for sums holds everywhere. -/
theorem outer_induction_mk {motive : outer M N → Prop} (zero : motive 0)
    (mk : ∀ (m : M) (n : N), motive (outerMk M N m n))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (x : outer M N) : motive x :=
  TensorProduct.induction_on (motive := motive) x zero mk add

/-- The pure tensors of homogeneous elements generate the outer product as a group: a
property of the elements of `M ⊠ N` that holds for `0`, for the elements `m ⊗ n` with `m` and
`n` homogeneous and for sums holds everywhere. -/
theorem outer_induction {motive : outer M N → Prop} (zero : motive 0)
    (mk : ∀ (i j : ℤ) (m : M) (n : N), m ∈ M.deg i → n ∈ N.deg j → motive (outerMk M N m n))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (x : outer M N) : motive x := by
  classical
  let _ : DirectSum.Decomposition M.deg := M.isInternal.chooseDecomposition
  let _ : DirectSum.Decomposition N.deg := N.isInternal.chooseDecomposition
  refine outer_induction_mk zero (fun m n => ?_) add x
  induction m using DirectSum.Decomposition.inductionOn M.deg with
  | zero => rw [map_zero, AddMonoidHom.zero_apply]; exact zero
  | @homogeneous i m =>
    induction n using DirectSum.Decomposition.inductionOn N.deg with
    | zero => rw [map_zero]; exact zero
    | @homogeneous j n => exact mk i j m n m.2 n.2
    | add n n' hn hn' => rw [map_add]; exact add _ _ hn hn'
  | add m m' hm hm' => rw [map_add, AddMonoidHom.add_apply]; exact add _ _ hm hm'

/-- A property of the elements of degree `d` of `M ⊠ N` that holds for `0`, for the elements
`m ⊗ n` with `m` of degree `i`, `n` of degree `j` and `i + j = d`, and for sums holds for all
of them. -/
theorem outer_deg_induction {d : ℤ} {motive : outer M N → Prop} (zero : motive 0)
    (mk : ∀ (i j : ℤ) (m : M) (n : N), i + j = d → m ∈ M.deg i → n ∈ N.deg j →
      motive (outerMk M N m n))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    {x : outer M N} (hx : x ∈ (outer M N).deg d) : motive x :=
  Submodule.tensorGrading_induction_add (P := Base.deg M) (Q := Base.deg N)
    (p := motive) zero (fun i j hij m hm n hn => mk i j m n hij hm hn) add hx

end Elements

section Morphisms

variable {M M' M'' : GradedModuleCatB 𝒜} {N N' N'' : GradedModuleCatB ℬ}

/-- The morphism `f ⊠ g : M ⊠ N ⟶ M' ⊠ N'` of outer tensor products, for morphisms
`f : M ⟶ M'` and `g : N ⟶ N'`: it sends `m ⊗ n` to `f m ⊗ g n`. -/
noncomputable def outerMap (f : M ⟶ M') (g : N ⟶ N') : outer M N ⟶ outer M' N' :=
  ⟨{ toFun := TensorProduct.map (Base.map f) (Base.map g)
     map_add' := map_add _
     map_smul' := fun t y => TensorProduct.map_outerAction (Base.map f) (Base.map g)
       (map_smul f.1) (map_smul g.1) t y },
    fun _ _ hy => Submodule.map_mem_tensorGrading (P := Base.deg M) (Q := Base.deg N)
      (P' := Base.deg M') (Q' := Base.deg N') (f := Base.map f) (g := Base.map g)
      (fun a v hv => f.2 a v hv) (fun b w hw => g.2 b w hw) hy⟩

/-- The morphism `f ⊠ g` sends `m ⊗ n` to `f m ⊗ g n`. -/
theorem outerMap_outerMk (f : M ⟶ M') (g : N ⟶ N') (m : M) (n : N) :
    (outerMap f g).1 (outerMk M N m n) = outerMk M' N' (f.1 m) (g.1 n) :=
  rfl

/-- Two morphisms out of `M ⊠ N` that agree on the elements `m ⊗ n` are equal. -/
theorem outer_hom_ext {X : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)}
    {F G : outer M N ⟶ X}
    (h : ∀ (m : M) (n : N), F.1 (outerMk M N m n) = G.1 (outerMk M N m n)) : F = G :=
  hom_ext_apply fun x => outer_induction_mk (motive := fun x => F.1 x = G.1 x)
    (by rw [map_zero, map_zero]) h (fun x y hx hy => by rw [map_add, map_add, hx, hy]) x

/-- The outer tensor product of identity morphisms is the identity. -/
theorem outerMap_id (M : GradedModuleCatB 𝒜) (N : GradedModuleCatB ℬ) :
    outerMap (𝟙 M) (𝟙 N) = 𝟙 (outer M N) :=
  outer_hom_ext fun _ _ => rfl

/-- The outer tensor product of morphisms is compatible with composition. -/
theorem outerMap_comp (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') :
    outerMap (f ≫ f') (g ≫ g') = outerMap f g ≫ outerMap f' g' :=
  outer_hom_ext fun _ _ => rfl

/-- The outer tensor product of morphisms is additive in the first morphism. -/
theorem outerMap_add_left (f f' : M ⟶ M') (g : N ⟶ N') :
    outerMap (f + f') g = outerMap f g + outerMap f' g :=
  outer_hom_ext fun m n => by
    change outerMk M' N' (f.1 m + f'.1 m) (g.1 n) = _
    rw [map_add, AddMonoidHom.add_apply]
    rfl

/-- The outer tensor product of morphisms is additive in the second morphism. -/
theorem outerMap_add_right (f : M ⟶ M') (g g' : N ⟶ N') :
    outerMap f (g + g') = outerMap f g + outerMap f g' :=
  outer_hom_ext fun m n => by
    change outerMk M' N' (f.1 m) (g.1 n + g'.1 n) = _
    rw [map_add]
    rfl

/-- Isomorphic graded modules have isomorphic outer tensor products. -/
noncomputable def outerIso (e : M ≅ M') (e' : N ≅ N') : outer M N ≅ outer M' N' where
  hom := outerMap e.hom e'.hom
  inv := outerMap e.inv e'.inv
  hom_inv_id := by rw [← outerMap_comp, e.hom_inv_id, e'.hom_inv_id, outerMap_id]
  inv_hom_id := by rw [← outerMap_comp, e.inv_hom_id, e'.inv_hom_id, outerMap_id]

/-- Isomorphic graded modules have isomorphic outer tensor products. -/
theorem nonempty_outer_iso (e : M ≅ M') (e' : N ≅ N') : Nonempty (outer M N ≅ outer M' N') :=
  ⟨outerIso e e'⟩

end Morphisms

end GradedModuleCatB
