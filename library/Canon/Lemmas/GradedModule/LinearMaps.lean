import Canon.GradedModule.Restriction
import Canon.Lemmas.GradedModule.Restriction
import Canon.Lemmas.GradedModule.Linear
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# The graded module of linear maps out of a finite-dimensional graded module

Let `A` and `A'` be graded algebras over a field `k`, let `φ : A → Aᵒᵖ` preserve degrees, let
`L` be a finite-dimensional graded `A`-module and `M` a finite-dimensional graded `A'`-module.
The `k`-linear maps `f : L → M` form a graded `A`-module: `f` has degree `t` when it raises
degrees by `t`, and `a` acts by `(a • f) x = f (φ a • x)`.

## Main definitions

* `GradedModuleCatB.linearMaps`: the `k`-linear maps `L → M`.
* `GradedModuleCatB.linearMapsObj`: the graded module that they form.
* `GradedModuleCatB.finiteShift`: the shift on finite-dimensional graded modules.
* `GradedModuleCatB.linearMapsModuleFunctor`: the same maps without the gradings.
-/

universe u v

open CategoryTheory MulOpposite

namespace GradedModuleCatB

variable {k : Type v} [Field k] {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {𝒜' : ℤ → Submodule k A'} [GradedAlgebra 𝒜']

/-- In a finite-dimensional graded module finitely many degrees carry every element. -/
theorem exists_degree_bound (M : GradedModuleCatB 𝒜) [Module.Finite k (RestrictScalars k A M)] :
    ∃ S : Finset ℤ, ∀ x : M, ∑ n ∈ S, GradedModule.component M.isInternal n x = x := by
  classical
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := k) (M := RestrictScalars k A M)
  choose s hs using GradedModule.exists_sum_component M.isInternal
  refine ⟨(G.image (RestrictScalars.addEquiv k A M)).biUnion s, fun x => ?_⟩
  set S := (G.image (RestrictScalars.addEquiv k A M)).biUnion s
  have hcomp : ∀ (r : k) (n : ℤ) (y : M), GradedModule.component M.isInternal n
      (algebraMap k A r • y) = algebraMap k A r • GradedModule.component M.isInternal n y :=
    fun r n y => (GradedModule.component_apply_comm M.isInternal
      (DistribSMul.toAddMonoidHom M (algebraMap k A r)) (fun j z hz => by
        have h := M.smul_mem (SetLike.algebraMap_mem_graded 𝒜 r) hz
        rwa [zero_add] at h) n y)
  have hx : (RestrictScalars.addEquiv k A M).symm x ∈
      Submodule.span k (G : Set (RestrictScalars k A M)) := hG ▸ Submodule.mem_top
  suffices h : ∀ y ∈ Submodule.span k (G : Set (RestrictScalars k A M)),
      ∑ n ∈ S, GradedModule.component M.isInternal n (RestrictScalars.addEquiv k A M y) =
        RestrictScalars.addEquiv k A M y by
    simpa using h _ hx
  intro y hy
  induction hy using Submodule.span_induction with
  | mem g hg =>
    set z := RestrictScalars.addEquiv k A M g
    have hsub : s z ⊆ S := fun n hn => Finset.mem_biUnion.2 ⟨z, Finset.mem_image_of_mem _ hg, hn⟩
    refine Eq.trans (Finset.sum_subset hsub fun n _ hn => ?_).symm (hs z)
    rw [← hs z, map_sum]
    exact Finset.sum_eq_zero fun j hj => GradedModule.component_of_mem_ne M.isInternal
      (GradedModule.component_mem M.isInternal j z) fun e : j = n => hn (e ▸ hj)
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, Finset.sum_add_distrib, ha, hb]
  | smul r a _ ha =>
    rw [RestrictScalars.addEquiv_map_smul]
    simp only [hcomp, ← Finset.smul_sum, ha]

/-- A homogeneous component commutes with the scalars. -/
theorem component_algebraMap_smul (M : GradedModuleCatB 𝒜) (r : k) (n : ℤ) (x : M) :
    GradedModule.component M.isInternal n (algebraMap k A r • x) =
      algebraMap k A r • GradedModule.component M.isInternal n x :=
  GradedModule.component_apply_comm M.isInternal
    (DistribSMul.toAddMonoidHom M (algebraMap k A r)) (fun j z hz => by
      have h := M.smul_mem (SetLike.algebraMap_mem_graded 𝒜 r) hz
      rwa [zero_add] at h) n x

/-- The `k`-linear maps from `L` to `M`, where `k` acts on both modules through the algebras. -/
def linearMaps (k : Type v) [Field k] (A A' : Type u) [Ring A] [Algebra k A] [Ring A']
    [Algebra k A'] (L M : Type u) [AddCommGroup L] [Module A L] [AddCommGroup M] [Module A' M] :
    AddSubgroup (L →+ M) where
  carrier := {f | ∀ (r : k) (x : L), f (algebraMap k A r • x) = algebraMap k A' r • f x}
  add_mem' hf hg r x := by
    rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, hf r x, hg r x, smul_add]
  zero_mem' _ _ := by simp
  neg_mem' hf r x := by rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hf r x, smul_neg]

variable (φ : A →ₐ[k] Aᵐᵒᵖ)

/-- The action of `A` on linear maps out of a module: `(a • f) x = f (φ a • x)`. -/
@[reducible]
def linearMapsModule (L M : Type u) [AddCommGroup L] [Module A L] [AddCommGroup M] [Module A' M] :
    Module A (linearMaps k A A' L M) where
  smul a f := ⟨f.1.comp (DistribSMul.toAddMonoidHom L (unop (φ a))), fun r x => by
    change f.1 (unop (φ a) • algebraMap k A r • x) = algebraMap k A' r • f.1 (unop (φ a) • x)
    rw [← f.2, ← mul_smul, ← Algebra.commutes, mul_smul]⟩
  one_smul f := Subtype.ext (AddMonoidHom.ext fun x => by
    change f.1 (unop (φ 1) • x) = f.1 x
    rw [map_one, unop_one, one_smul])
  mul_smul a b f := Subtype.ext (AddMonoidHom.ext fun x => by
    change f.1 (unop (φ (a * b)) • x) = f.1 (unop (φ b) • unop (φ a) • x)
    rw [map_mul, unop_mul, mul_smul])
  smul_zero _ := Subtype.ext (AddMonoidHom.ext fun _ => rfl)
  smul_add _ _ _ := Subtype.ext (AddMonoidHom.ext fun _ => rfl)
  add_smul a b f := Subtype.ext (AddMonoidHom.ext fun x => by
    change f.1 (unop (φ (a + b)) • x) = f.1 (unop (φ a) • x) + f.1 (unop (φ b) • x)
    rw [map_add, show unop (φ a + φ b) = unop (φ a) + unop (φ b) from rfl, add_smul, map_add])
  zero_smul f := Subtype.ext (AddMonoidHom.ext fun x => by
    change f.1 (unop (φ 0) • x) = 0
    rw [map_zero, unop_zero, zero_smul, map_zero])

/-- The linear maps that raise degrees by `t`. -/
def linearMapsDeg (L : GradedModuleCatB 𝒜) (M : GradedModuleCatB 𝒜') (t : ℤ) :
    AddSubgroup (linearMaps k A A' L M) where
  carrier := {f | ∀ j, ∀ x ∈ L.deg j, f.1 x ∈ M.deg (j + t)}
  add_mem' hf hg j x hx := add_mem (hf j x hx) (hg j x hx)
  zero_mem' _ _ _ := zero_mem _
  neg_mem' hf j x hx := neg_mem (hf j x hx)

section Finite

variable (L : GradedModuleCatB 𝒜) (M : GradedModuleCatB 𝒜')
  [Module.Finite k (RestrictScalars k A L)] [Module.Finite k (RestrictScalars k A' M)]

/-- The linear maps between finite-dimensional graded modules are the internal direct sum of
the maps that raise degrees by `t`. -/
theorem isInternal_linearMapsDeg : DirectSum.IsInternal (linearMapsDeg L M) := by
  classical
  obtain ⟨S, hS⟩ := exists_degree_bound L
  obtain ⟨S', hS'⟩ := exists_degree_bound M
  let π : ℤ → linearMaps k A A' L M →+ linearMaps k A A' L M := fun t =>
    { toFun := fun f => ⟨∑ j ∈ S, (GradedModule.component M.isInternal (j + t)).comp
          (f.1.comp (GradedModule.component L.isInternal j)), fun r x => by
        simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply,
          component_algebraMap_smul, f.2 r, Finset.smul_sum]⟩
      map_zero' := Subtype.ext (AddMonoidHom.ext fun x => by simp)
      map_add' := fun f g => Subtype.ext (AddMonoidHom.ext fun x => by
        simp [Finset.sum_add_distrib]) }
  have hπ : ∀ t f x, (π t f).1 x = ∑ j ∈ S, GradedModule.component M.isInternal (j + t)
      (f.1 (GradedModule.component L.isInternal j x)) := fun t f x => by
    simp [π, AddMonoidHom.finsetSum_apply]
  have hout : ∀ i, i ∉ S → ∀ x ∈ L.deg i, x = 0 := fun i hi x hx => by
    rw [← hS x]
    exact Finset.sum_eq_zero fun j hj =>
      GradedModule.component_of_mem_ne L.isInternal hx fun e : i = j => hi (e ▸ hj)
  have hval : ∀ t f i, ∀ x ∈ L.deg i, (π t f).1 x =
      GradedModule.component M.isInternal (i + t) (f.1 x) := fun t f i x hx => by
    by_cases hi : i ∈ S
    · rw [hπ, Finset.sum_eq_single_of_mem i hi fun j _ hj => ?_]
      · rw [GradedModule.component_of_mem L.isInternal hx]
      · rw [GradedModule.component_of_mem_ne L.isInternal hx (Ne.symm hj), map_zero, map_zero]
    · rw [hout i hi x hx, map_zero, map_zero, map_zero]
  have hext : ∀ f g : linearMaps k A A' L M, (∀ i, ∀ x ∈ L.deg i, f.1 x = g.1 x) → f = g :=
    fun f g h => Subtype.ext (AddMonoidHom.ext fun x => by
      induction x using GradedModule.induction_of_isInternal L.isInternal with
      | zero => simp
      | homogeneous i x hx => exact h i x hx
      | add x y hx hy => rw [map_add, map_add, hx, hy])
  refine IdemModule.isInternal_of_proj _ π (fun t f i x hx => ?_) (fun t f hf => ?_)
    (fun t t' htt f hf => ?_) fun f => ?_
  · rw [hval t f i x hx]
    exact GradedModule.component_mem M.isInternal _ _
  · refine hext _ _ fun i x hx => ?_
    rw [hval t f i x hx, GradedModule.component_of_mem M.isInternal (hf i x hx)]
  · refine hext _ _ fun i x hx => ?_
    rw [hval t' f i x hx, GradedModule.component_of_mem_ne M.isInternal (hf i x hx) (by omega)]
    rfl
  · refine ⟨(S' ×ˢ S).image fun p => p.1 - p.2, hext _ _ fun i x hx => ?_⟩
    rw [AddSubmonoidClass.coe_finsetSum, AddMonoidHom.finsetSum_apply,
      Finset.sum_congr rfl fun t _ => hval t f i x hx]
    by_cases hi : i ∈ S
    · refine Eq.trans ?_ (hS' (f.1 x))
      rw [← Finset.sum_image (f := fun n => GradedModule.component M.isInternal n (f.1 x))
        (g := fun t => i + t) fun a _ b _ h => add_left_cancel h]
      refine (Finset.sum_subset (fun n hn => ?_) fun n _ hn => ?_).symm
      · exact Finset.mem_image.2 ⟨n - i, Finset.mem_image.2 ⟨(n, i),
          Finset.mem_product.2 ⟨hn, hi⟩, rfl⟩, by omega⟩
      · rw [← hS' (f.1 x), map_sum]
        exact Finset.sum_eq_zero fun j hj => GradedModule.component_of_mem_ne M.isInternal
          (GradedModule.component_mem M.isInternal j _) fun e : j = n => hn (e ▸ hj)
    · simp [hout i hi x hx]

/-- The graded `A`-module of the `k`-linear maps `L → M` between finite-dimensional graded
modules: a map has degree `t` when it raises degrees by `t`, and `a` sends `f` to
`x ↦ f (φ a • x)`. -/
noncomputable def linearMapsObj (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n) :
    GradedModuleCatB 𝒜 where
  carrier := linearMaps k A A' L M
  isModule := linearMapsModule φ L M
  deg := linearMapsDeg L M
  isInternal := isInternal_linearMapsDeg L M
  smul_mem {i t a f} ha hf j x hx := by
    change f.1 (unop (φ a) • x) ∈ M.deg (j + (i + t))
    have h := hf (i + j) _ (L.smul_mem (hφ i a ha) hx)
    rwa [show j + (i + t) = i + j + t by ring]

/-- The linear maps between finite-dimensional modules form a finite-dimensional module. -/
theorem isFiniteDimensional_linearMapsObj (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n) :
    isFiniteDimensional k 𝒜 (linearMapsObj φ L M hφ) := by
  let _ : Module k L := Module.compHom L (algebraMap k A)
  let _ : Module k M := Module.compHom M (algebraMap k A')
  let _ : Module k (linearMapsObj φ L M hφ) :=
    Module.compHom (linearMapsObj φ L M hφ) (algebraMap k A)
  have : Module.Finite k L := (Module.Finite.equiv_iff
    ({ RestrictScalars.addEquiv k A L with map_smul' := fun _ _ => rfl } :
      RestrictScalars k A L ≃ₗ[k] L)).1 inferInstance
  have : Module.Finite k M := (Module.Finite.equiv_iff
    ({ RestrictScalars.addEquiv k A' M with map_smul' := fun _ _ => rfl } :
      RestrictScalars k A' M ≃ₗ[k] M)).1 inferInstance
  let F : linearMapsObj φ L M hφ →ₗ[k] (L →ₗ[k] M) :=
    { toFun := fun f : linearMaps k A A' L M =>
        ({ toFun := f.1, map_add' := map_add f.1, map_smul' := f.2 } : L →ₗ[k] M)
      map_add' := fun _ _ => rfl
      map_smul' := fun r f => LinearMap.ext fun x => by
        change (f : linearMaps k A A' L M).1 (unop (φ (algebraMap k A r)) • x) =
          algebraMap k A' r • (f : linearMaps k A A' L M).1 x
        rw [AlgHom.commutes]
        exact (f : linearMaps k A A' L M).2 r x }
  have : Module.Finite k (linearMapsObj φ L M hφ) := Module.Finite.of_injective F fun f g h =>
    Subtype.ext (AddMonoidHom.ext fun x => LinearMap.congr_fun h x)
  exact (Module.Finite.equiv_iff
    ({ RestrictScalars.addEquiv k A (linearMapsObj φ L M hφ) with map_smul' := fun _ _ => rfl } :
      RestrictScalars k A (linearMapsObj φ L M hφ) ≃ₗ[k] linearMapsObj φ L M hφ)).2 this

end Finite

/-- The shift `M{a}` on finite-dimensional graded modules, as a functor. -/
def finiteShift (a : ℤ) : (isFiniteDimensional k 𝒜).FullSubcategory ⥤
    (isFiniteDimensional k 𝒜).FullSubcategory where
  obj M := ⟨M.obj.shift a, M.property⟩
  map f := ObjectProperty.homMk ((GradedModuleCatB.shiftFunctor 𝒜 a).map f.hom)

section Forgetful

variable {A'' : Type u} [Ring A''] [Algebra k A''] (L : ModuleCat.{u} A)

/-- The functor that sends a module `M` to the module of the `k`-linear maps `L → M`. -/
noncomputable def linearMapsModuleFunctor : ModuleCat.{u} A'' ⥤ ModuleCat.{u} A where
  obj M := letI := linearMapsModule φ (A' := A'') L M
    ModuleCat.of A (linearMaps k A A'' L M)
  map {M N} g := letI := linearMapsModule φ (A' := A'') L M
    letI := linearMapsModule φ (A' := A'') L N
    ModuleCat.ofHom
      { toFun := fun f => (⟨g.hom.toAddMonoidHom.comp f.1, fun r x => by
          change g.hom (f.1 (algebraMap k A r • x)) = algebraMap k A'' r • g.hom (f.1 x)
          rw [f.2, map_smul]⟩ : linearMaps k A A'' L N)
        map_add' := fun _ _ => Subtype.ext (AddMonoidHom.ext fun _ => map_add g.hom _ _)
        map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

instance linearMapsModuleFunctor.additive :
    (linearMapsModuleFunctor (A'' := A'') φ L).Additive where
  map_add := rfl

/-- Over a field every module is projective, so taking linear maps out of a module preserves
homology. -/
instance linearMapsModuleFunctor.preservesHomology :
    (linearMapsModuleFunctor (A'' := A'') φ L).PreservesHomology := by
  refine Functor.preservesHomology_of_map_exact _ fun S hS => ?_
  rw [ShortComplex.moduleCat_exact_iff] at hS ⊢
  intro (h : linearMaps k A A'' L S.X₂) hh
  let _ : Module k L := Module.compHom L (algebraMap k A)
  let _ : Module k S.X₁ := Module.compHom S.X₁ (algebraMap k A'')
  let _ : Module k S.X₂ := Module.compHom S.X₂ (algebraMap k A'')
  let F : S.X₁ →ₗ[k] S.X₂ :=
    { toFun := S.f.hom, map_add' := map_add S.f.hom, map_smul' := fun r x => map_smul S.f.hom _ x }
  let H : L →ₗ[k] S.X₂ := { toFun := h.1, map_add' := map_add h.1, map_smul' := h.2 }
  have hH : ∀ x, H x ∈ LinearMap.range F := fun x => by
    obtain ⟨y, hy⟩ := hS (h.1 x) (congrArg (fun e : linearMaps k A A'' L S.X₃ => e.1 x) hh)
    exact ⟨y, hy⟩
  obtain ⟨G, hG⟩ := Module.projective_lifting_property F.rangeRestrict (H.codRestrict _ hH)
    F.surjective_rangeRestrict
  refine ⟨(⟨G.toAddMonoidHom, fun r x => G.map_smul r x⟩ : linearMaps k A A'' L S.X₁), ?_⟩
  exact Subtype.ext (AddMonoidHom.ext fun x => congrArg Subtype.val (LinearMap.congr_fun hG x))

end Forgetful

end GradedModuleCatB
