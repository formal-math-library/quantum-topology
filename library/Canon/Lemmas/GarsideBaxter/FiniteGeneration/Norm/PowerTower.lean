/-
From tensor powers over `Fin M` to towers.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.Tower

/-!
# Tensor powers and towers

For an augmented module `P` of a cocommutative bialgebra, the diagonal action makes `P^(⊗ M)` a
module; splitting off the last factor is equivariant, so the first `j` factors, with the
augmentation on the others, give a map of modules to the tower `P ⊗ (P ⊗ ⋯)` of height `j`.  On
tensors with the first `j` factors in `Ω` it lands in the tower of `Ω`.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Augmented.powerObj`: the tensor power as a module.
* `GarsideBaxter.FiniteGeneration.Augmented.powerToTower`: the map to the towers.
* `GarsideBaxter.FiniteGeneration.Augmented.towerRetract`: a linear retraction to the tower of `Ω`.
-/

noncomputable section

universe u

open CategoryTheory Abelian
open Coalgebra (counit)
open Bialgebra (trivialModule trivialModuleEquiv moduleRep tensorObj tensorLeftMap tensorMap)
open scoped TensorProduct ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]

/-- The functional of an augmented module as a coordinate of the augmentation. -/
theorem Augmented.functional_apply (P : Augmented k H) (v : P.obj) :
    P.functional v = trivialModuleEquiv k H (P.aug v) :=
  rfl

variable [Coalgebra.IsCocomm k H]

/-- An element of the base of the tensor power. -/
def basePoint (M : ModuleCat.{u} H) : (⨂[k] _ : Fin 0, M) →ₗ[k] trivialModule k H :=
  (trivialModuleEquiv k H).symm.toLinearMap ∘ₗ
    (PiTensorProduct.isEmptyEquiv (R := k) (Fin 0)).toLinearMap

namespace Augmented

variable (P : Augmented k H)

/-- The carrier of the tensor power. -/
def PowerCarrier (P : Augmented k H) (J : Type) : Type u :=
  ⨂[k] _ : J, P.obj

instance (J : Type) : AddCommGroup (P.PowerCarrier J) :=
  inferInstanceAs (AddCommGroup (⨂[k] _ : J, P.obj))

instance (J : Type) [Fintype J] [DecidableEq J] : Module H (P.PowerCarrier J) :=
  Module.compHom (⨂[k] _ : J, P.obj) (diagonalRep J (moduleRep (k := k) P.obj)).toRingHom

/-- The tensor power with the diagonal action. -/
def powerObj (J : Type) [Fintype J] [DecidableEq J] : ModuleCat.{u} H :=
  ModuleCat.of H (P.PowerCarrier J)

/-- The identification of the tensor power with its carrier. -/
def powerVal (J : Type) [Fintype J] [DecidableEq J] : (⨂[k] _ : J, P.obj) →ₗ[k] P.powerObj J where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' r x := by
    show r • x = diagonalRep J (moduleRep (k := k) P.obj) (algebraMap k H r) x
    rw [AlgHom.commutes]
    rfl

/-- The diagonal action on the tensor power. -/
theorem powerVal_smul (J : Type) [Fintype J] [DecidableEq J] (h : H) (x : ⨂[k] _ : J, P.obj) :
    h • P.powerVal J x = P.powerVal J (diagonalRep J (moduleRep (k := k) P.obj) h x) :=
  rfl

variable (M : ℕ)

/-- Splitting off the last factor, linearly. -/
def splitLinear : (⨂[k] _ : Fin (M + 1), P.obj) →ₗ[k] P.obj ⊗[k] (⨂[k] _ : Fin M, P.obj) :=
  PiTensorProduct.lift
    { toFun := fun p => p (Fin.last M) ⊗ₜ[k] PiTensorProduct.tprod k (p ∘ Fin.castSucc)
      map_update_add' := fun {_} p i a b => by
        refine Fin.lastCases (fun a b => ?_) (fun i a b => ?_) i a b
        · simp [Function.comp_def, TensorProduct.add_tmul]
        · simp [Function.update_of_ne (Fin.castSucc_lt_last i).ne',
            Function.update_comp_eq_of_injective _ (Fin.castSucc_injective M),
            TensorProduct.tmul_add]
      map_update_smul' := fun {_} p i r a => by
        refine Fin.lastCases (fun a => ?_) (fun i a => ?_) i a
        · simp [Function.comp_def, TensorProduct.smul_tmul']
        · simp [Function.update_of_ne (Fin.castSucc_lt_last i).ne',
            Function.update_comp_eq_of_injective _ (Fin.castSucc_injective M),
            TensorProduct.tmul_smul] }

omit [Coalgebra.IsCocomm k H] in
/-- Splitting a pure tensor. -/
theorem splitLinear_tprod (p : Fin (M + 1) → P.obj) :
    P.splitLinear M (PiTensorProduct.tprod k p) =
      p (Fin.last M) ⊗ₜ[k] PiTensorProduct.tprod k (p ∘ Fin.castSucc) :=
  PiTensorProduct.lift.tprod _

/-- Splitting off the last factor intertwines the diagonal actions. -/
theorem splitLinear_diagonalRep (h : H) :
    P.splitLinear M ∘ₗ diagonalRep (Fin (M + 1)) (moduleRep (k := k) P.obj) h =
      Hopf.tensorRep (moduleRep P.obj) (diagonalRep (Fin M) (moduleRep (k := k) P.obj)) h ∘ₗ
        P.splitLinear M := by
  let W := P.obj ⊗[k] (⨂[k] _ : Fin M, P.obj)
  let lft : Module.End k P.obj →ₐ[k] Module.End k W :=
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
      Algebra.TensorProduct.includeLeft
  let rgt : Module.End k (⨂[k] _ : Fin M, P.obj) →ₐ[k] Module.End k W :=
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := P.obj)).comp
      Algebra.TensorProduct.includeRight
  let ρ := moduleRep (k := k) P.obj
  let χ : Fin (M + 1) → (H →ₐ[k] Module.End k W) :=
    Fin.lastCases (lft.comp ρ) fun i => rgt.comp ((factorHom k (Fin M) P.obj i).comp ρ)
  have hlr : ∀ f g, Commute (lft f) (rgt g) := fun f g =>
    Commute.map (show Commute (f ⊗ₜ[k] 1) (1 ⊗ₜ[k] g) by
      simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul])
      (Module.endTensorEndAlgHom (R := k) (S := k) (A := k))
  have hχ : CommutingFamily χ := fun i j => by
    refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
    · exact fun h => absurd rfl h
    · exact fun j _ a b => by simpa [χ] using hlr _ _
    · exact fun i _ a b => by simpa [χ] using (hlr _ _).symm
    · exact fun j i hij a b => by
        simpa [χ] using (commute_factorHom (fun h => hij (congrArg _ h)) (ρ a) (ρ b)).map rgt
  have hLprod := comp_convFamily (commutingFamily_factor (ι := Fin (M + 1)) ρ) hχ (P.splitLinear M)
    Finset.univ (fun i _ c => by
      refine PiTensorProduct.ext (MultilinearMap.ext fun p => ?_)
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, AlgHom.comp_apply,
        factorHom_tprod]
      erw [P.splitLinear_tprod M, P.splitLinear_tprod M]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [χ, lft, Function.comp_def, Module.endTensorEndAlgHom_apply]
        rfl
      · simp [χ, rgt, Function.update_of_ne (Fin.castSucc_lt_last i).ne',
          Function.update_comp_eq_of_injective _ (Fin.castSucc_injective M),
          Module.endTensorEndAlgHom_apply]
        exact (congrArg (p (Fin.last M) ⊗ₜ[k] ·)
          (factorHom_tprod i (ρ c) (p ∘ Fin.castSucc))).symm) h
  refine hLprod.trans (congrArg (· ∘ₗ P.splitLinear M) ?_)
  have hmap := map_convFamily (commutingFamily_factor (ι := Fin M) ρ) hχ Fin.castSuccEmb rgt
    (fun i => AlgHom.ext fun c => by simp [χ]) Finset.univ
  have hins : (Finset.univ : Finset (Fin (M + 1))) =
      insert (Fin.last M) (Finset.univ.map Fin.castSuccEmb) := by
    ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  rw [hins, convFamily_insert hχ (by simp)]
  simp only [convPair, AlgHom.comp_apply, ← hmap, Hopf.tensorRep]
  induction Bialgebra.comulAlgHom k H h using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    refine TensorProduct.ext' fun v x => ?_
    simp [χ, lft, rgt, Module.endTensorEndAlgHom_apply, diagonalRep, ρ]
    rfl
  | add x y hx hy => simp [hx, hy]

/-- Splitting off the last factor as a map of modules. -/
def splitLast : P.powerObj (Fin (M + 1)) ⟶ tensorObj k P.obj (P.powerObj (Fin M)) :=
  ModuleCat.ofHom (X := P.PowerCarrier (Fin (M + 1)))
    (Y := Bialgebra.TensorCarrier k P.obj (P.powerObj (Fin M)))
    { toFun := fun x => (P.powerVal (Fin M)).lTensor P.obj (P.splitLinear M x)
      map_add' := fun x y => (congrArg _ (map_add (P.splitLinear M) x y)).trans
        (map_add ((P.powerVal (Fin M)).lTensor P.obj) _ _)
      map_smul' := fun h x => by
        refine (congrArg _ (LinearMap.congr_fun (P.splitLinear_diagonalRep M h) x)).trans ?_
        show (P.powerVal (Fin M)).lTensor P.obj (Hopf.tensorRep (moduleRep P.obj)
            (diagonalRep (Fin M) (moduleRep (k := k) P.obj)) h (P.splitLinear M x)) =
          Hopf.tensorRep (moduleRep P.obj)
            (moduleRep (P.powerObj (Fin M))) h
            ((P.powerVal (Fin M)).lTensor P.obj (P.splitLinear M x))
        simp only [Hopf.tensorRep, AlgHom.comp_apply]
        generalize P.splitLinear M x = y
        induction Bialgebra.comulAlgHom k H h using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          induction y using TensorProduct.induction_on with
          | zero => simp
          | tmul v z =>
            simp [Module.endTensorEndAlgHom_apply, moduleRep, powerVal_smul]
          | add y z hy hz => simp only [map_add, hy, hz]
        | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb] }

/-- Splitting a pure tensor. -/
theorem splitLast_tprod (p : Fin (M + 1) → P.obj) :
    P.splitLast M (P.powerVal _ (PiTensorProduct.tprod k p)) =
      tensorTmul P.obj _ (p (Fin.last M))
        (P.powerVal _ (PiTensorProduct.tprod k (p ∘ Fin.castSucc))) :=
  (congrArg _ (P.splitLinear_tprod M p)).trans
    (LinearMap.lTensor_tmul (R := k) P.obj (P.powerVal (Fin M)) _ _)

/-- The empty power is the trivial module. -/
def powerZero : P.powerObj (Fin 0) ⟶ trivialModule k H :=
  ModuleCat.ofHom (X := P.powerObj (Fin 0)) (Y := trivialModule k H)
    { toFun := fun x => basePoint P.obj x
      map_add' := fun x y => map_add (basePoint P.obj) x y
      map_smul' := fun h x => by
        refine (trivialModuleEquiv k H).injective ?_
        rw [RingHom.id_apply]
        refine Eq.trans ?_ (Bialgebra.trivialModuleEquiv_smul (k := k) h _).symm
        show trivialModuleEquiv k H (basePoint P.obj
          (diagonalRep (Fin 0) (moduleRep (k := k) P.obj) h x)) = _
        rw [diagonalRep, Finset.univ_eq_empty, convFamily_empty, AlgHom.comp_apply,
          Algebra.ofId_apply]
        exact (congrArg _ ((basePoint P.obj).map_smul (counit (R := k) h) x)).trans
          ((trivialModuleEquiv k H).map_smul _ _) }

/-- The value of `powerZero`. -/
theorem powerZero_tprod (p : Fin 0 → P.obj) :
    trivialModuleEquiv k H (P.powerZero (P.powerVal _ (PiTensorProduct.tprod k p))) = 1 :=
  (LinearEquiv.apply_symm_apply _ _).trans (PiTensorProduct.isEmptyEquiv_apply_tprod _ _)

/-- The first `j` factors, with the augmentation on the others. -/
def powerToTower : ∀ M j, j ≤ M → (P.powerObj (Fin M) ⟶ tower k P.obj (trivialModule k H) j)
  | 0, 0, _ => P.powerZero
  | 0, _ + 1, h => absurd h (by omega)
  | M + 1, j, h =>
    if hj : j ≤ M then
      P.splitLast M ≫ tensorMap P.aug _ ≫ (trivialTensor _).hom ≫ powerToTower M j hj
    else
      P.splitLast M ≫ tensorLeftMap k P.obj (powerToTower M M le_rfl) ≫
        eqToHom (congrArg (tower k P.obj (trivialModule k H)) (by omega : M + 1 = j))

omit [Coalgebra.IsCocomm k H] in
/-- A map of modules commutes with a scalar of the field. -/
theorem hom_field_smul {M N : ModuleCat.{u} H} (f : M ⟶ N) (r : k) (x : M) :
    f (r • x) = r • f x :=
  (f.hom.restrictScalars k).map_smul r x

/-- `powerToTower` on pure tensors. -/
theorem powerToTower_tprod : ∀ (M j : ℕ) (h : j ≤ M) (p : Fin M → P.obj),
    P.powerToTower M j h (P.powerVal _ (PiTensorProduct.tprod k p)) =
      (∏ i ∈ Finset.univ.filter fun i : Fin M => j ≤ (i : ℕ), P.functional (p i)) •
        pureOver k P.obj (trivialModule k H) j (fun i => p (Fin.castLE h i))
          ((trivialModuleEquiv k H).symm 1)
  | 0, 0, _, p => (trivialModuleEquiv k H).injective
      ((P.powerZero_tprod p).trans
      (by simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.prod_empty, one_smul]
          exact (LinearEquiv.apply_symm_apply _ _).symm))
  | 0, _ + 1, h, _ => absurd h (by omega)
  | M + 1, j, h, p => by
    rw [powerToTower]
    split_ifs with hj
    · show P.powerToTower M j hj ((trivialTensor _).hom
        (tensorMap P.aug _ (P.splitLast M (P.powerVal _ _)))) = _
      rw [splitLast_tprod, tensorMap_tmul, trivialTensor_tmul, hom_field_smul,
        powerToTower_tprod M j hj, smul_smul, ← functional_apply]
      refine congrArg₂ (· • ·) ?_ rfl
      rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_castSucc, mul_comm]
      simp [hj]
    · obtain rfl : j = M + 1 := by omega
      show tensorLeftMap k P.obj (P.powerToTower M M le_rfl)
        (P.splitLast M (P.powerVal _ _)) = _
      rw [splitLast_tprod, tensorLeftMap_tmul, powerToTower_tprod M M le_rfl]
      have h₁ : ∀ N : ℕ, (Finset.univ.filter fun i : Fin N => N ≤ (i : ℕ)) = ∅ := fun N =>
        Finset.filter_false_of_mem fun i _ => by omega
      rw [h₁, h₁, Finset.prod_empty, one_smul]
      exact (one_smul k _).symm

omit [Coalgebra.IsCocomm k H] in
/-- The projection of `P` to `Ω` along `e`. -/
theorem sub_functional_smul_mem (v : P.obj) :
    v - P.functional v • P.gen ∈ LinearMap.ker P.aug.hom := by
  refine LinearMap.mem_ker.2 ((trivialModuleEquiv k H).injective ?_)
  show P.functional (v - P.functional v • P.gen) = trivialModuleEquiv k H 0
  rw [map_sub, map_smul, P.functional_gen, map_zero, smul_eq_mul, mul_one, sub_self]

/-- The linear projection of `P` to `Ω` along `e`. -/
def toOmega : P.obj →ₗ[k] P.omega where
  toFun v := (⟨v - P.functional v • P.gen, P.sub_functional_smul_mem v⟩ :
    LinearMap.ker P.aug.hom)
  map_add' v w := Subtype.ext (by
    show v + w - P.functional (v + w) • P.gen = (v - _) + (w - _)
    rw [map_add, add_smul]; abel)
  map_smul' r v := Subtype.ext (by
    show r • v - P.functional (r • v) • P.gen = algebraMap k H r • (v - P.functional v • P.gen)
    rw [map_smul, smul_eq_mul, mul_smul, ← smul_sub]
    rfl)

omit [Coalgebra.IsCocomm k H] in
/-- The projection, seen in `P`. -/
theorem omegaInclusion_toOmega (v : P.obj) :
    P.omegaInclusion (P.toOmega v) = v - P.functional v • P.gen :=
  rfl

/-- The inclusion of the towers. -/
def towerInclusion : ∀ j,
    tower k P.omega (trivialModule k H) j ⟶ tower k P.obj (trivialModule k H) j
  | 0 => 𝟙 _
  | j + 1 => tensorMap P.omegaInclusion _ ≫ tensorLeftMap k P.obj (towerInclusion j)

/-- A linear retraction to the tower of `Ω`. -/
def towerRetract : ∀ j,
    tower k P.obj (trivialModule k H) j →ₗ[k] tower k P.omega (trivialModule k H) j
  | 0 => LinearMap.id
  | j + 1 =>
    { toFun := fun x => TensorProduct.map P.toOmega (towerRetract j) x
      map_add' := fun x y => map_add (TensorProduct.map P.toOmega (towerRetract j)) x y
      map_smul' := fun r x => by
        show TensorProduct.map P.toOmega _
            (Hopf.tensorRep (moduleRep P.obj) (moduleRep _) (algebraMap k H r) x) =
          Hopf.tensorRep (moduleRep P.omega) (moduleRep _) (algebraMap k H r)
            (TensorProduct.map P.toOmega (towerRetract j) x)
        rw [Bialgebra.tensorRep_algebraMap, Bialgebra.tensorRep_algebraMap]
        exact (TensorProduct.map P.toOmega (towerRetract j)).map_smul r x }

omit [Coalgebra.IsCocomm k H] in
/-- The inclusion of the towers is injective. -/
theorem towerInclusion_injective : ∀ j, Function.Injective (P.towerInclusion j)
  | 0 => Function.injective_id
  | j + 1 => by
    show Function.Injective fun x => tensorLeftMap k P.obj _ (tensorMap P.omegaInclusion _ x)
    exact (Module.Flat.lTensor_preserves_injective_linearMap (M := P.obj)
        ((P.towerInclusion j).hom.restrictScalars k) (towerInclusion_injective j)).comp
      (Module.Flat.rTensor_preserves_injective_linearMap
        (M := tower k P.omega (trivialModule k H) j)
        (P.omegaInclusion.hom.restrictScalars k) Subtype.val_injective)

omit [Coalgebra.IsCocomm k H] in
/-- Retraction and inclusion on a pure tensor project every factor to `Ω`. -/
theorem towerInclusion_retract : ∀ (j : ℕ) (p : Fin j → P.obj),
    P.towerInclusion j (P.towerRetract j
        (pureOver k P.obj (trivialModule k H) j p ((trivialModuleEquiv k H).symm 1))) =
      pureOver k P.obj (trivialModule k H) j (fun i => p i - P.functional (p i) • P.gen)
        ((trivialModuleEquiv k H).symm 1)
  | 0, _ => rfl
  | j + 1, p => by
    show tensorLeftMap k P.obj (P.towerInclusion j) (tensorMap P.omegaInclusion _
      (tensorTmul P.omega _ (P.toOmega (p (Fin.last j)))
        (P.towerRetract j (pureOver k P.obj _ j _ _)))) = _
    rw [tensorMap_tmul, tensorLeftMap_tmul, towerInclusion_retract j]
    rfl

omit [Coalgebra.IsCocomm k H] in
/-- The retraction on a pure tensor. -/
theorem towerRetract_pureOver : ∀ (j : ℕ) (p : Fin j → P.obj),
    P.towerRetract j (pureOver k P.obj (trivialModule k H) j p ((trivialModuleEquiv k H).symm 1)) =
      pureOver k P.omega (trivialModule k H) j (fun i => P.toOmega (p i))
        ((trivialModuleEquiv k H).symm 1)
  | 0, _ => rfl
  | j + 1, p => by
    show tensorTmul P.omega _ (P.toOmega (p (Fin.last j))) (P.towerRetract j _) = _
    rw [towerRetract_pureOver j]
    rfl

end Augmented

end GarsideBaxter.FiniteGeneration
