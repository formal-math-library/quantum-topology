import Canon.Lemmas.DerivedGeometry.AnimatedDG.KanAddCommGrp
import Canon.Lemmas.DerivedGeometry.DGModule.GroupFibration
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.LinearSectionsSeries
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Series diagrams and crystals of coefficients

The series in a simplicial crystal form a diagram on the points with sheets.  Constants and
derivative are natural; the derivative is a Kan fibration whose fibre over zero is the crystal.
The tensor product of a crystal of modules over `C` with a simplicial `C`-module is a simplicial
crystal; in particular so are the coefficients `z ↦ z.alg ⊗ P` of a simplicial `k`-module `P`.

## Main definitions

* `LanglandsStatement.FormalLine.seriesGroup`, `LanglandsStatement.FormalLine.constantSeries`
* `LanglandsStatement.FormalLine.derivativeSeries`
* `LanglandsStatement.FormalLine.tensorGroup`, `LanglandsStatement.FormalLine.coefficientGroup`

## Main results

* `LanglandsStatement.FormalLine.fibration_derivativeSeries`
* `LanglandsStatement.FormalLine.fibration_thickPointMap`
* `LanglandsStatement.FormalLine.IsModuleCrystal.isThickeningCrystal_tensorGroup`
* `LanglandsStatement.FormalLine.isModuleCrystal_algebraModules`
-/

noncomputable section

open CategoryTheory Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open scoped TensorProduct

namespace LanglandsStatement.FormalLine

open DerivedGeometry.DeRhamLine

universe u

variable {k : Type u} [CommRing k]

/-- The underlying simplicial sets of simplicial abelian groups. -/
abbrev underlyingSSet : SimplicialObject AddCommGrpCat.{u + 1} ⥤ SSet.{u + 1} :=
  (SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{u + 1})

section Series

variable {Q : ObjectProperty (LinePoint k)} {J : Q.FullSubcategory ⥤ Type u}
  {hQ : ∀ z, Q z → ∀ m, Q (z.thickening m)}
  {V : SheetsOf J ⥤ SimplicialObject AddCommGrpCat.{u + 1}}
  [∀ (z : SheetsOf J) (n : SimplexCategoryᵒᵖ), Module (sheetAlg z) ((V.obj z).obj n)]

/-- The projections of thickenings are Kan fibrations on a crystal. -/
theorem fibration_thickPointMap (hV : IsThickeningCrystal hQ V) (z : SheetsOf J) {m l : ℕ}
    (h : l ≤ m) : Fibration (underlyingSSet.map (V.map (thickPointMap hQ z h))) := by
  refine DerivedGeometry.fibration_addCommGrp _ fun i v b hb => ?_
  obtain ⟨s, hs, hs0⟩ := hV.exists_truncate_eq (z := z) (m := l) (n := op ⦋i + 1⦌) b
  refine ⟨truncate hQ V z m _ s, fun j hj => ?_, (hV.transfer_truncate z h s).trans hs⟩
  let θ := (SimplexCategory.δ (n := i) j).op
  have hd : ∀ r, ((V.obj z).map θ).hom (s r) = 0 := fun r => by
    by_cases hr : r < l
    · refine hV.eq_of_truncate_eq (s' := fun _ => 0)
        (s := fun r => ((V.obj z).map θ).hom (s r)) ?_ hr
      refine (hV.map_truncate θ z l s).symm.trans ?_
      refine ((congrArg _ hs).trans (hb j hj)).trans ?_
      simp [truncate]
    · rw [hs0 r (not_lt.1 hr), map_zero]
  refine (hV.map_truncate θ z m s).trans ?_
  simp [truncate, hd]

variable [Algebra ℚ k]

/-- The series in a crystal. -/
def seriesGroup (hV : IsThickeningCrystal hQ V) :
    SheetsOf J ⥤ SimplicialObject AddCommGrpCat.{u + 1} where
  obj z :=
    { obj := fun n => AddCommGrpCat.of (ℕ → (V.obj z).obj n)
      map := fun θ => AddCommGrpCat.ofHom (((V.obj z).map θ).hom.compLeft ℕ)
      map_id := fun n => by
        ext s i
        change ((V.obj z).map (𝟙 n)).hom (s i) = s i
        rw [CategoryTheory.Functor.map_id]
        rfl
      map_comp := fun θ θ' => by
        ext s i
        change ((V.obj z).map (θ ≫ θ')).hom (s i) = _
        rw [CategoryTheory.Functor.map_comp]
        rfl }
  map f :=
    { app := fun n => AddCommGrpCat.ofHom (seriesTransfer V f n)
      naturality := fun _ _ θ => by
        ext s i
        exact (hV.map_seriesTransfer θ f s i).symm }
  map_id z := by
    ext n s i
    exact congrFun (DFunLike.congr_fun (seriesTransfer_id z n) s) i
  map_comp f g := by
    ext n s i
    exact congrFun (DFunLike.congr_fun (hV.seriesTransfer_comp f g n) s) i

variable (hV : IsThickeningCrystal hQ V)

/-- Constant series, naturally. -/
def constantSeries : V ⟶ seriesGroup hV where
  app z :=
    { app := fun n =>
        AddCommGrpCat.ofHom (const (sheetAlg z) ((V.obj z).obj n)).toAddMonoidHom
      naturality := fun n n' θ => by
        ext x
        refine funext fun i => ?_
        change (if i = 0 then ((V.obj z).map θ).hom x else 0) =
          ((V.obj z).map θ).hom (if i = 0 then x else 0)
        split_ifs
        · rfl
        · exact (map_zero _).symm }
  naturality _ _ f := by
    ext n x
    exact (IsThickeningCrystal.seriesTransfer_const f x).symm

/-- The derivative, naturally. -/
def derivativeSeries : seriesGroup hV ⟶ seriesGroup hV where
  app z :=
    { app := fun n =>
        AddCommGrpCat.ofHom (deriv (sheetAlg z) ((V.obj z).obj n)).toAddMonoidHom
      naturality := fun n n' θ => by
        ext s
        refine funext fun i => ?_
        change (i + 1) • ((V.obj z).map θ).hom (s (i + 1)) =
          ((V.obj z).map θ).hom ((i + 1) • s (i + 1))
        exact (map_nsmul _ _ _).symm }
  naturality _ _ f := by
    ext n s
    exact IsThickeningCrystal.deriv_seriesTransfer f s

attribute [local instance] ratModule

/-- The derivative is a Kan fibration on the underlying simplicial sets. -/
theorem fibration_derivativeSeries (z : SheetsOf J) :
    Fibration (underlyingSSet.map ((derivativeSeries hV).app z)) := by
  refine DerivedGeometry.fibration_addCommGrp ((derivativeSeries hV).app z) fun i v b hb => ?_
  let B := sheetAlg z
  let M := (V.obj z).obj (op ⦋i + 1⦌)
  obtain ⟨a, ha⟩ := surjective_deriv (B := B) (M := M) b
  let a' : ℕ → M := a - const B M (a 0)
  have ha' : deriv B M a' = b := by rw [map_sub, deriv_const, sub_zero, ha]
  have h0 : a' 0 = 0 := by
    change a 0 - (if 0 = 0 then a 0 else 0) = 0
    rw [if_pos rfl, sub_self]
  refine ⟨a', fun j hj => ?_, ha'⟩
  let θ := (SimplexCategory.δ (n := i) j).op
  have hd : deriv B ((V.obj z).obj (op ⦋i⦌)) (fun r => ((V.obj z).map θ).hom (a' r)) = 0 := by
    refine Eq.trans ?_ (hb j hj)
    rw [← ha']
    exact funext fun r => (map_nsmul ((V.obj z).map θ).hom _ _).symm
  refine (eq_const_of_deriv_eq_zero _ hd).trans ?_
  rw [h0, map_zero, map_zero]
  rfl

end Series

section Tensor

variable {C : Type u} [CommRing C] {I : Type*} [Category I]

/-- Maps of the two factors of a tensor product commute. -/
theorem rTensor_lTensor {A B M N : Type*} [AddCommGroup A] [Module C A] [AddCommGroup B]
    [Module C B] [AddCommGroup M] [Module C M] [AddCommGroup N] [Module C N] (f : A →ₗ[C] B)
    (g : M →ₗ[C] N) (x : A ⊗[C] M) :
    LinearMap.rTensor N f (LinearMap.lTensor A g x) =
      LinearMap.lTensor B g (LinearMap.rTensor M f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul e p => rfl

/-- A map of the second factor is linear over the scalars of the first. -/
theorem lTensor_smul {R A M N : Type*} [CommRing R] [AddCommGroup A] [Module C A] [Module R A]
    [SMulCommClass C R A] [AddCommGroup M] [Module C M] [AddCommGroup N] [Module C N]
    (g : M →ₗ[C] N) (a : R) (x : A ⊗[C] M) :
    LinearMap.lTensor A g (a • x) = a • LinearMap.lTensor A g x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul e p => rfl

/-- A semilinear map of the first factor is semilinear on the tensor product. -/
theorem rTensor_smul {R R' A B M : Type*} [CommRing R] [CommRing R'] [AddCommGroup A] [Module C A]
    [Module R A] [SMulCommClass C R A] [AddCommGroup B] [Module C B] [Module R' B]
    [SMulCommClass C R' B] [AddCommGroup M] [Module C M] (f : A →ₗ[C] B) {φ : R → R'}
    (hf : ∀ (a : R) (e : A), f (a • e) = φ a • f e) (a : R) (x : A ⊗[C] M) :
    LinearMap.rTensor M f (a • x) = φ a • LinearMap.rTensor M f x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul e p => exact congrArg (· ⊗ₜ p) (hf a e)

/-- A map of the first factor followed by a scalar, on the tensor product. -/
theorem rTensor_smul_comp {R A B M : Type*} [CommRing R] [AddCommGroup A] [Module C A]
    [AddCommGroup B] [Module C B] [Module R B] [SMulCommClass C R B] [SMulCommClass R C B]
    [AddCommGroup M] [Module C M] (a : R) (f : A →ₗ[C] B) (x : A ⊗[C] M) :
    LinearMap.rTensor M (DistribSMul.toLinearMap C B a ∘ₗ f) x = a • LinearMap.rTensor M f x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add, smul_add]
  | tmul e p => rfl

/-- If combinations of maps of the first factor are bijective, so are they on tensor products. -/
theorem bijective_sum_rTensor {ι A B M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A]
    [Module C A] [AddCommGroup B] [Module C B] [AddCommGroup M] [Module C M]
    (T : ι → A →ₗ[C] B) (h : Function.Bijective fun s : ι → A => ∑ j, T j (s j)) :
    Function.Bijective fun s : ι → A ⊗[C] M => ∑ j, LinearMap.rTensor M (T j) (s j) := by
  let φ : (ι → A) →ₗ[C] B := LinearMap.lsum C _ C T
  have hφ : Function.Bijective φ := by
    convert h using 1
    funext s
    simp [φ]
  let G : (ι → A ⊗[C] M) → (ι → A) ⊗[C] M := fun s =>
    ∑ j, LinearMap.rTensor M (LinearMap.single C (fun _ => A) j) (s j)
  have hG : Function.Bijective G := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun x j => LinearMap.rTensor M (LinearMap.proj j) x, fun s => funext fun i => ?_,
        fun x => ?_⟩
    · simp only [G, map_sum, ← LinearMap.rTensor_comp_apply, LinearMap.proj_comp_single]
      refine (Finset.sum_eq_single i (fun j _ hj => ?_) fun hi => absurd (Finset.mem_univ i) hi).trans
        ?_
      · simp [LinearMap.diag, Function.update_of_ne hj.symm]
      · simp [LinearMap.diag]
    · simp only [G, ← LinearMap.rTensor_comp_apply]
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [map_add, Finset.sum_add_distrib, hx, hy]
      | tmul e p =>
        simp only [LinearMap.rTensor_tmul, ← TensorProduct.sum_tmul]
        exact congrArg (· ⊗ₜ p) (Finset.univ_sum_single e)
  convert (LinearEquiv.rTensor M (LinearEquiv.ofBijective φ hφ)).bijective.comp hG using 1
  funext s
  refine Eq.symm ((map_sum (LinearEquiv.rTensor M (LinearEquiv.ofBijective φ hφ)) _ _).trans
    (Finset.sum_congr rfl fun j _ => ?_))
  change LinearMap.rTensor M φ (LinearMap.rTensor M (LinearMap.single C (fun _ => A) j) (s j)) = _
  rw [← LinearMap.rTensor_comp_apply]
  exact congrArg (fun g => LinearMap.rTensor M g (s j)) (LinearMap.ext fun e => by
    simp [φ, Pi.single_apply, apply_ite])

/-- The tensor product of a diagram of `C`-modules with a simplicial `C`-module. -/
def tensorGroup (E : I ⥤ ModuleCat.{u} C) (P : SimplicialObject (ModuleCat.{u + 1} C)) :
    I ⥤ SimplicialObject AddCommGrpCat.{u + 1} where
  obj z :=
    { obj := fun n => AddCommGrpCat.of (E.obj z ⊗[C] P.obj n)
      map := fun θ => AddCommGrpCat.ofHom (LinearMap.lTensor (E.obj z) (P.map θ).hom).toAddMonoidHom
      map_id := fun n => by
        ext x
        change LinearMap.lTensor (E.obj z) (P.map (𝟙 n)).hom x = x
        rw [P.map_id, ModuleCat.hom_id, LinearMap.lTensor_id]
        rfl
      map_comp := fun θ θ' => by
        ext x
        change LinearMap.lTensor (E.obj z) (P.map (θ ≫ θ')).hom x = _
        rw [P.map_comp, ModuleCat.hom_comp, LinearMap.lTensor_comp]
        rfl }
  map f :=
    { app := fun n =>
        AddCommGrpCat.ofHom (LinearMap.rTensor (P.obj n) (E.map f).hom).toAddMonoidHom
      naturality := fun _ _ θ => by
        ext x
        exact rTensor_lTensor (E.map f).hom (P.map θ).hom x }
  map_id z := by
    ext n x
    exact LinearMap.congr_fun
      ((congrArg (fun g => LinearMap.rTensor (P.obj n) g)
        (congrArg ModuleCat.Hom.hom (E.map_id z))).trans (LinearMap.rTensor_id _ _)) x
  map_comp f g := by
    ext n x
    exact LinearMap.congr_fun
      ((congrArg (fun h => LinearMap.rTensor (P.obj n) h)
        (congrArg ModuleCat.Hom.hom (E.map_comp f g))).trans
          (LinearMap.rTensor_comp (P.obj n) (E.map g).hom (E.map f).hom)) x

variable {Q : ObjectProperty (LinePoint k)} {J : Q.FullSubcategory ⥤ Type u}
  {hQ : ∀ z, Q z → ∀ m, Q (z.thickening m)} {E : SheetsOf J ⥤ ModuleCat.{u} C}
  [∀ z, Module (sheetAlg z) (E.obj z)] [∀ z, SMulCommClass C (sheetAlg z) (E.obj z)]
  (P : SimplicialObject (ModuleCat.{u + 1} C))

/-- The values of a tensor product are modules over the algebras of the points. -/
instance tensorModule (z : SheetsOf J) (n : SimplexCategoryᵒᵖ) :
    Module (sheetAlg z) (((tensorGroup E P).obj z).obj n) :=
  inferInstanceAs (Module (sheetAlg z) (E.obj z ⊗[C] P.obj n))

/-- **The tensor product of a crystal of modules with a simplicial module is a crystal.** -/
theorem IsModuleCrystal.isThickeningCrystal_tensorGroup
    (hE : IsModuleCrystal hQ (fun z => E.obj z) fun _ _ f => (E.map f).hom.toAddMonoidHom) :
    IsThickeningCrystal hQ (tensorGroup E P) where
  smul_map z n n' θ a x := lTensor_smul (A := E.obj z) (P.map θ).hom a x
  level n := by
    refine ⟨fun {z w} f a x => ?_, fun z m => ?_⟩
    · exact rTensor_smul (A := E.obj z) (B := E.obj w) (M := P.obj n) (E.map f).hom
        (hE.map_smul f) a x
    let W := thickPoint hQ z m
    have : SMulCommClass (sheetAlg W) C (E.obj W) := SMulCommClass.symm _ _ _
    let T (j : Fin m) : E.obj z →ₗ[C] E.obj W :=
      DistribSMul.toLinearMap C (E.obj W) (thickGen hQ z m ^ (j : ℕ)) ∘ₗ
        (E.map (toThickPoint hQ z m)).hom
    refine Eq.mp (congrArg Function.Bijective (funext fun s => Finset.sum_congr rfl fun j _ => ?_))
      (bijective_sum_rTensor (M := P.obj n) T (hE.bijective z m))
    exact rTensor_smul_comp (thickGen hQ z m ^ (j : ℕ)) (E.map (toThickPoint hQ z m)).hom (s j)

end Tensor

section Coefficients

variable {z w : LinePoint k} (N : Type*) [AddCommGroup N] [Module k N]

/-- Coefficients moved along a map of points. -/
def transfer (f : z ⟶ w) : z.alg ⊗[k] N →ₗ[k] w.alg ⊗[k] N :=
  LinearMap.rTensor N f.toAlgHom.toLinearMap

/-- Coefficients on a pure tensor. -/
@[simp]
theorem transfer_tmul (f : z ⟶ w) (a : z.alg) (n : N) :
    transfer N f (a ⊗ₜ n) = f.toAlgHom a ⊗ₜ n := rfl

variable (k) in
/-- The algebras of the points, as modules. -/
def algebraModules : LinePoint k ⥤ ModuleCat.{u} k where
  obj z := ModuleCat.of k z.alg
  map f := ModuleCat.ofHom f.toAlgHom.toLinearMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The coefficients `z.alg ⊗ P`. -/
abbrev coefficientGroup (P : SimplicialObject (ModuleCat.{u + 1} k)) :
    LinePoint k ⥤ SimplicialObject AddCommGrpCat.{u + 1} :=
  tensorGroup (algebraModules k) P

variable {Q : ObjectProperty (LinePoint k)} {J : Q.FullSubcategory ⥤ Type u}

/-- The algebra of a point is a module over itself. -/
instance algebraModule (z : SheetsOf J) :
    Module (sheetAlg z) ((sheetsIncl J ⋙ algebraModules k).obj z) :=
  inferInstanceAs (Module (sheetAlg z) (sheetAlg z))

/-- The scalars act compatibly. -/
instance algebraModule_smulCommClass (z : SheetsOf J) :
    SMulCommClass k (sheetAlg z) ((sheetsIncl J ⋙ algebraModules k).obj z) :=
  inferInstanceAs (SMulCommClass k (sheetAlg z) (sheetAlg z))

/-- **The algebras of the points form a crystal of modules.** -/
theorem isModuleCrystal_algebraModules {hQ : ∀ z, Q z → ∀ m, Q (z.thickening m)} :
    IsModuleCrystal hQ (fun z : SheetsOf J => (sheetsIncl J ⋙ algebraModules k).obj z)
      fun _ _ f => ((sheetsIncl J ⋙ algebraModules k).map f).hom.toAddMonoidHom := by
  refine ⟨fun f a x => map_mul (sheetAlgHom f) a x, fun z m => ?_⟩
  let y := (sheetsIncl J).obj z
  let c : Thickening k y.alg m → Fin m → y.alg := fun x j => Thickening.coeff k y.alg m j x
  refine Function.bijective_iff_has_inverse.2 ⟨c, fun s => funext fun i => ?_, fun x => ?_⟩
  · let s : Fin m → y.alg := s
    change Thickening.coeff k y.alg m i (∑ j : Fin m, Thickening.eps k y.alg m ^ (j : ℕ) *
      algebraMap y.alg (Thickening k y.alg m) (s j) : Thickening k y.alg m) = s i
    refine (map_sum (Thickening.coeff k y.alg m i) _ _).trans ?_
    refine (Finset.sum_congr rfl fun j _ => ?_).trans
      ((Finset.sum_ite_eq' Finset.univ i s).trans (if_pos (Finset.mem_univ i)))
    rw [mul_comm, ← Algebra.smul_def, LinearMap.map_smul, Thickening.coeff_eps_pow i.isLt,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [Fin.val_inj]
    by_cases h : i = j
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg fun h' => h h'.symm]
  · change (∑ j : Fin m, Thickening.eps k y.alg m ^ (j : ℕ) *
      algebraMap y.alg (Thickening k y.alg m) (Thickening.coeff k y.alg m j x) :
        Thickening k y.alg m) = x
    refine ((Finset.sum_congr rfl fun j _ => mul_comm _ _).trans
      (Fin.sum_univ_eq_sum_range (fun j => algebraMap y.alg (Thickening k y.alg m)
        (Thickening.coeff k y.alg m j x) * Thickening.eps k y.alg m ^ j) m)).trans ?_
    exact Thickening.sum_coeff x

/-- The coefficients on the points with sheets form a crystal. -/
theorem isThickeningCrystal_coefficientGroup {hQ : ∀ z, Q z → ∀ m, Q (z.thickening m)}
    (P : SimplicialObject (ModuleCat.{u + 1} k)) :
    IsThickeningCrystal hQ (tensorGroup (sheetsIncl J ⋙ algebraModules k) P) :=
  isModuleCrystal_algebraModules.isThickeningCrystal_tensorGroup P

end Coefficients

end LanglandsStatement.FormalLine

end
