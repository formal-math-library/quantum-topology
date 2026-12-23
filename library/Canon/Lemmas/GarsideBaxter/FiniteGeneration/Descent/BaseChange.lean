/-
Extending the scalars of modules of an algebra along a field extension.
-/
import Canon.Lemmas.Algebra.Homology.ExtAlgebraFunctorial
import Canon.Lemmas.RingTheory.CentralQuotientExt.Reduce
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Extension of the field of scalars

For an algebra `H` over `k` and a field extension `L` the functor `M ↦ L ⊗ M` to modules of
`L ⊗ H` is exact and left adjoint to restriction.

* `GarsideBaxter.FiniteGeneration.BaseChange.functor`: the functor.
* `GarsideBaxter.FiniteGeneration.BaseChange.eq_zero_of_map_eq_zero`: it is injective on `Ext`.
* `GarsideBaxter.FiniteGeneration.BaseChange.exists_eq_sum_smul_map`: every class between the
  images is a combination of images when the extension is finite.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits
open scoped TensorProduct ModuleCat

namespace GarsideBaxter.FiniteGeneration.BaseChange

variable {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L] {H : Type u} [Ring H]
  [Algebra k H]

/-- The carrier `L ⊗ M`. -/
def Carrier (M : ModuleCat.{u} H) : Type u :=
  L ⊗[k] M

instance (M : ModuleCat.{u} H) : AddCommGroup (Carrier (k := k) L M) :=
  inferInstanceAs (AddCommGroup (L ⊗[k] M))

/-- Linear maps out of `L ⊗ M` are equal if they agree on pure tensors. -/
theorem carrier_hom_ext {A N : Type*} [Semiring A] {M : ModuleCat.{u} H} [AddCommMonoid N]
    [Module A N] {_ : Module A (Carrier (k := k) L M)} {f g : Carrier (k := k) L M →ₗ[A] N}
    (h : ∀ (l : L) (m : M), f (l ⊗ₜ[k] m) = g (l ⊗ₜ[k] m)) : f = g :=
  LinearMap.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero f).trans (map_zero g).symm
    | add x y hx hy =>
      exact (map_add f x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add g x y).symm)
    | tmul l m => exact h l m

/-- `L ⊗ H` acts factor by factor. -/
def rep (M : ModuleCat.{u} H) : L ⊗[k] H →ₐ[k] Module.End k (L ⊗[k] M) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := L) (N := M)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul k k L) (Algebra.lsmul k k M))

/-- The action on a pure tensor. -/
theorem rep_tmul (M : ModuleCat.{u} H) (l l' : L) (h : H) (m : M) :
    rep L M (l ⊗ₜ[k] h) (l' ⊗ₜ[k] m) = (l * l') ⊗ₜ[k] (h • m) := by
  simp [rep, Module.endTensorEndAlgHom_apply]

instance (M : ModuleCat.{u} H) : Module (L ⊗[k] H) (Carrier (k := k) L M) :=
  Module.compHom (L ⊗[k] M) (rep L M).toRingHom

/-- The action commutes with a map of modules. -/
theorem lTensor_rep {M N : ModuleCat.{u} H} (f : M ⟶ N) (a : L ⊗[k] H) (x : L ⊗[k] M) :
    (f.hom.restrictScalars k).lTensor L (rep L M a x) =
      rep L N a ((f.hom.restrictScalars k).lTensor L x) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul l h =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul l' m =>
      rw [rep_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, rep_tmul]
      exact congrArg _ (f.hom.map_smul h m)

variable (k H) in
/-- The functor `M ↦ L ⊗ M`. -/
def functor : ModuleCat.{u} H ⥤ ModuleCat.{u} (L ⊗[k] H) where
  obj M := ModuleCat.of _ (Carrier (k := k) L M)
  map {M N} f := ModuleCat.ofHom (X := Carrier (k := k) L M) (Y := Carrier (k := k) L N)
    { toFun := (f.hom.restrictScalars k).lTensor L
      map_add' := map_add ((f.hom.restrictScalars k).lTensor L)
      map_smul' := lTensor_rep L f }
  map_id M := ModuleCat.hom_ext (LinearMap.ext fun x =>
    LinearMap.congr_fun (LinearMap.lTensor_id (R := k) L M) x)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x =>
    LinearMap.congr_fun (LinearMap.lTensor_comp L (g.hom.restrictScalars k)
      (f.hom.restrictScalars k)) x)

instance : (functor k L H).Additive where
  map_add {_ _} f g := ModuleCat.hom_ext (LinearMap.ext fun x =>
    LinearMap.congr_fun (LinearMap.lTensor_add L (f.hom.restrictScalars k)
      (g.hom.restrictScalars k)) x)

/-- The functor sends short exact sequences to short exact sequences. -/
theorem shortExact_map {S : ShortComplex (ModuleCat.{u} H)} (hS : S.ShortExact) :
    (S.map (functor k L H)).ShortExact := by
  have hex : Function.Exact (S.f.hom.restrictScalars k) (S.g.hom.restrictScalars k) := fun y =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact y
  have hsurj : Function.Surjective (S.g.hom.restrictScalars k) :=
    (ModuleCat.epi_iff_surjective S.g).1 hS.epi_g
  have hinj : Function.Injective (S.f.hom.restrictScalars k) :=
    (ModuleCat.mono_iff_injective S.f).1 hS.mono_f
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun y =>
      lTensor_exact L hex hsurj y
  · exact (ModuleCat.mono_iff_injective _).2
      (Module.Flat.lTensor_preserves_injective_linearMap (M := L) _ hinj)
  · exact (ModuleCat.epi_iff_surjective _).2 (LinearMap.lTensor_surjective L hsurj)

/-- The functor is exact. -/
theorem preserves_functor :
    PreservesFiniteLimits (functor k L H) ∧ PreservesFiniteColimits (functor k L H) :=
  ((functor k L H).exact_tfae.out 0 3).1 fun _ hS => shortExact_map L hS

instance : PreservesFiniteLimits (functor k L H) := (preserves_functor L).1

instance : PreservesFiniteColimits (functor k L H) := (preserves_functor L).2

variable (k H) in
/-- Restriction to `H`. -/
abbrev restrict : ModuleCat.{u} (L ⊗[k] H) ⥤ ModuleCat.{u} H :=
  ModuleCat.restrictScalars
    (Algebra.TensorProduct.includeRight : H →ₐ[k] L ⊗[k] H).toRingHom

/-- An element of `H` acts on the right factor. -/
theorem includeRight_rep (M : ModuleCat.{u} H) (h : H) (l : L) (m : M) :
    rep L M ((Algebra.TensorProduct.includeRight : H →ₐ[k] L ⊗[k] H) h) (l ⊗ₜ[k] m) =
      l ⊗ₜ[k] (h • m) := by
  rw [Algebra.TensorProduct.includeRight_apply, rep_tmul, one_mul]

variable (k H) in
/-- The unit `m ↦ 1 ⊗ m`. -/
def unit : 𝟭 (ModuleCat.{u} H) ⟶ functor k L H ⋙ restrict k L H where
  app M := ModuleCat.ofHom (Y := (restrict k L H).obj ((functor k L H).obj M))
    { toFun := fun m => (1 : L) ⊗ₜ[k] (m : M)
      map_add' := TensorProduct.tmul_add (1 : L)
      map_smul' := fun h m => (includeRight_rep L M h 1 m).symm }
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

variable (k H) in
/-- The counit `l ⊗ n ↦ (l ⊗ 1) • n`. -/
def counit : restrict k L H ⋙ functor k L H ⟶ 𝟭 (ModuleCat.{u} (L ⊗[k] H)) where
  app N :=
    let μ : L →ₗ[k] N →ₗ[k] N :=
      ((Algebra.lsmul k k N).comp
        (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] H)).toLinearMap
    let e : ((restrict k L H).obj N) →ₗ[k] N :=
      { toFun := fun n => n
        map_add' := fun _ _ => rfl
        map_smul' := fun r n => by
          show ((Algebra.TensorProduct.includeRight : H →ₐ[k] L ⊗[k] H) (algebraMap k H r)) •
            (show N from n) = r • (show N from n)
          rw [AlgHom.commutes, algebraMap_smul] }
    ModuleCat.ofHom (X := Carrier (k := k) L ((restrict k L H).obj N)) (Y := N)
      { toFun := TensorProduct.lift (μ.compl₂ e)
        map_add' := map_add _
        map_smul' := fun a x => by
          change L ⊗[k] ((restrict k L H).obj N) at x
          show TensorProduct.lift (μ.compl₂ e) (rep L _ a x) =
            a • TensorProduct.lift (μ.compl₂ e) x
          induction a using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_smul]
          | tmul l h =>
            induction x using TensorProduct.induction_on with
            | zero => simp
            | add x y hx hy => simp only [map_add, hx, hy, smul_add]
            | tmul l' n =>
              rw [rep_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
              show ((l * l') ⊗ₜ[k] (1 : H)) • ((1 : L) ⊗ₜ[k] h) • (show N from n) =
                (l ⊗ₜ[k] h) • (l' ⊗ₜ[k] (1 : H)) • (show N from n)
              rw [← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
                Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one] }
  naturality N N' g := ModuleCat.hom_ext (carrier_hom_ext L fun l n =>
    (g.hom.map_smul (l ⊗ₜ[k] (1 : H)) (show N from n)).symm)

/-- The triangle identity. -/
theorem map_unit_counit (M : ModuleCat.{u} H) :
    (functor k L H).map ((unit k L H).app M) ≫ (counit k L H).app ((functor k L H).obj M) =
      𝟙 ((functor k L H).obj M) :=
  ModuleCat.hom_ext (carrier_hom_ext L fun l m => by
    show rep L M (l ⊗ₜ[k] (1 : H)) ((1 : L) ⊗ₜ[k] m) = l ⊗ₜ[k] m
    rw [rep_tmul, mul_one, one_smul])

variable (H) in
/-- A functional on `L` gives a natural map back to `M`. -/
def part (φ : L →ₗ[k] k) : functor k L H ⋙ restrict k L H ⟶ 𝟭 (ModuleCat.{u} H) where
  app M := ModuleCat.ofHom (X := (restrict k L H).obj ((functor k L H).obj M))
    { toFun := TensorProduct.lift ((LinearMap.lsmul k M).comp φ)
      map_add' := map_add (TensorProduct.lift ((LinearMap.lsmul k M).comp φ))
      map_smul' := fun h x => by
        show TensorProduct.lift ((LinearMap.lsmul k M).comp φ)
            (rep L M ((Algebra.TensorProduct.includeRight : H →ₐ[k] L ⊗[k] H) h) x) =
          h • TensorProduct.lift ((LinearMap.lsmul k M).comp φ) x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy, smul_add]
        | tmul l m =>
          rw [includeRight_rep, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
          exact smul_comm (φ l) h m }
  naturality M N f := ModuleCat.hom_ext (carrier_hom_ext L fun l m =>
    ((f.hom.restrictScalars k).map_smul (φ l) m).symm)

/-- Unit followed by a part is the value of the functional at one. -/
theorem unit_part {φ : L →ₗ[k] k} (hφ : φ 1 = 1) (M : ModuleCat.{u} H) :
    (unit k L H).app M ≫ (part L H φ).app M = 𝟙 M :=
  ModuleCat.hom_ext (LinearMap.ext fun m => by
    show φ 1 • (show M from m) = m
    rw [hφ, one_smul])

instance : PreservesFiniteLimits (functor k L H ⋙ restrict k L H) :=
  comp_preservesFiniteLimits _ _

instance : PreservesFiniteColimits (functor k L H ⋙ restrict k L H) :=
  comp_preservesFiniteColimits _ _

instance : PreservesFiniteLimits (restrict k L H ⋙ functor k L H) :=
  comp_preservesFiniteLimits _ _

instance : PreservesFiniteColimits (restrict k L H ⋙ functor k L H) :=
  comp_preservesFiniteColimits _ _

variable {X Y : ModuleCat.{u} H} {n : ℕ}

/-- A class followed by the unit is the unit followed by its image. -/
theorem comp_unit (x : Ext.{u} X Y n) :
    x.comp (Ext.mk₀ ((unit k L H).app Y)) (add_zero n) =
      (Ext.mk₀ ((unit k L H).app X)).comp
        ((x.mapExactFunctor (functor k L H)).mapExactFunctor (restrict k L H)) (zero_add n) := by
  have h := Ext.mapExactFunctor_natTrans (unit k L H) x
  rwa [Ext.mapExactFunctor_id, Ext.mapExactFunctor_comp_functor] at h

/-- The functor is injective on `Ext`. -/
theorem eq_zero_of_map_eq_zero (x : Ext.{u} X Y n) (hx : x.mapExactFunctor (functor k L H) = 0) :
    x = 0 := by
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k L)
    (LinearMap.ker_eq_bot.2 (algebraMap k L).injective)
  have h1 : φ 1 = 1 := by
    have := LinearMap.congr_fun hφ 1
    simpa using this
  have h := congrArg (fun y : Ext.{u} X ((restrict k L H).obj ((functor k L H).obj Y)) n =>
    y.comp (Ext.mk₀ ((part L H φ).app Y)) (add_zero n)) (comp_unit L x)
  simp only [hx, Ext.mapExactFunctor_zero, Ext.comp_zero, Ext.zero_comp] at h
  rwa [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, unit_part L h1,
    Ext.comp_mk₀_id] at h

/-- A class out of `L ⊗ X` is recovered from the class out of `X` that it gives. -/
theorem map_unit_comp {W : ModuleCat.{u} (L ⊗[k] H)} (z : Ext.{u} ((functor k L H).obj X) W n) :
    (((Ext.mk₀ ((unit k L H).app X)).comp (z.mapExactFunctor (restrict k L H))
        (zero_add n)).mapExactFunctor (functor k L H)).comp
      (Ext.mk₀ ((counit k L H).app W)) (add_zero n) = z := by
  have h := Ext.mapExactFunctor_natTrans (counit k L H) z
  rw [Ext.mapExactFunctor_id, Ext.mapExactFunctor_comp_functor] at h
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, h,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, map_unit_counit]
  exact Ext.mk₀_id_comp z

/-- Two classes out of `L ⊗ X` which give one class out of `X` are equal. -/
theorem ext_unit_comp {W : ModuleCat.{u} (L ⊗[k] H)}
    {z z' : Ext.{u} ((functor k L H).obj X) W n}
    (h : (Ext.mk₀ ((unit k L H).app X)).comp (z.mapExactFunctor (restrict k L H)) (zero_add n) =
      (Ext.mk₀ ((unit k L H).app X)).comp (z'.mapExactFunctor (restrict k L H)) (zero_add n)) :
    z = z' := by
  rw [← map_unit_comp L z, h, map_unit_comp]

/-- Every class between the images is a combination of images. -/
theorem exists_eq_sum_smul_map [FiniteDimensional k L]
    (z : Ext.{u} ((functor k L H).obj X) ((functor k L H).obj Y) n) :
    ∃ (m : ℕ) (l : Fin m → L) (a : Fin m → Ext.{u} X Y n),
      z = ∑ i, l i • (a i).mapExactFunctor (functor k L H) := by
  let b := Module.finBasis k L
  let F := functor k L H
  let R := restrict k L H
  let y : Ext.{u} X (R.obj (F.obj Y)) n :=
    (Ext.mk₀ ((unit k L H).app X)).comp (z.mapExactFunctor R) (zero_add n)
  let π : ∀ _ : Fin (Module.finrank k L), R.obj (F.obj Y) ⟶ Y := fun i =>
    (part L H (b.coord i)).app Y
  let a : Fin (Module.finrank k L) → Ext.{u} X Y n := fun i =>
    y.comp (Ext.mk₀ (π i)) (add_zero n)
  refine ⟨_, b, a, ext_unit_comp L ?_⟩
  have hid : ∑ i, π i ≫ (unit k L H).app Y ≫ R.map (b i • 𝟙 (F.obj Y)) = 𝟙 (R.obj (F.obj Y)) := by
    refine ModuleCat.hom_ext ?_
    rw [ModuleCat.hom_sum]
    refine carrier_hom_ext L fun l m => ?_
    refine (LinearMap.sum_apply Finset.univ (fun i => ModuleCat.Hom.hom
      (π i ≫ (unit k L H).app Y ≫ R.map (b i • 𝟙 (F.obj Y)))) _).trans ?_
    show ∑ i, rep L Y (algebraMap L (L ⊗[k] H) (b i))
      ((1 : L) ⊗ₜ[k] (b.coord i l • (show Y from m))) = l ⊗ₜ[k] m
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      ((TensorProduct.sum_tmul Finset.univ (fun i => b.repr l i • b i) m).symm.trans
        (congrArg (fun t => t ⊗ₜ[k] m) (b.sum_repr l)))
    rw [Algebra.TensorProduct.algebraMap_apply, rep_tmul, Algebra.algebraMap_self,
      RingHom.id_apply, mul_one, one_smul, Module.Basis.coord_apply,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  have hterm : ∀ i, (Ext.mk₀ ((unit k L H).app X)).comp
      ((b i • (a i).mapExactFunctor F).mapExactFunctor R) (zero_add n) =
      y.comp (Ext.mk₀ (π i ≫ (unit k L H).app Y ≫ R.map (b i • 𝟙 (F.obj Y)))) (add_zero n) := by
    intro i
    rw [Ext.smul_eq_comp_mk₀, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      ← Ext.comp_assoc_of_third_deg_zero, ← comp_unit L (a i),
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀]
  have hsum : (∑ i, b i • (a i).mapExactFunctor F).mapExactFunctor R =
      ∑ i, (b i • (a i).mapExactFunctor F).mapExactFunctor R :=
    map_sum (R.mapExtAddHom (F.obj X) (F.obj Y) n) _ _
  have hcomp : ∀ s : Fin (Module.finrank k L) →
      Ext.{u} (R.obj (F.obj X)) (R.obj (F.obj Y)) n,
      (Ext.mk₀ ((unit k L H).app X)).comp (∑ i, s i) (zero_add n) =
        ∑ i, (Ext.mk₀ ((unit k L H).app X)).comp (s i) (zero_add n) := fun s =>
    map_sum (Ext.bilinearComp X (R.obj (F.obj X)) (R.obj (F.obj Y)) 0 n n (zero_add n)
      (Ext.mk₀ ((unit k L H).app X))) s Finset.univ
  rw [hsum, hcomp, Finset.sum_congr rfl fun i _ => hterm i]
  calc y = y.comp (Ext.mk₀ (𝟙 _)) (add_zero n) := (Ext.comp_mk₀_id y).symm
    _ = _ := by
      rw [← hid, Ext.mk₀_sum]
      exact map_sum (Ext.bilinearComp X (R.obj (F.obj Y)) (R.obj (F.obj Y)) n 0 n (add_zero n) y)
        _ Finset.univ

end GarsideBaxter.FiniteGeneration.BaseChange

end
