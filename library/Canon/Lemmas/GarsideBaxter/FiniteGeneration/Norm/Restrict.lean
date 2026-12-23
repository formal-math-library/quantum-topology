/-
Reading the cube complex in an order, over a subalgebra on which the permutations are trivial.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.PowerTower
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.Comap

/-!
# The restricted cube complex and the tower

Along a map `ι : K → H` with `π ∘ ι = ε` and a numbering `o : I ≃ Fin M`, the value of a cochain of
degree `j` at the unit vectors `j-1, …, 0`, read in the tower with the augmentation on the other
factors, is a map of `K`-modules; on cycles it lands in the tower of `Ω`.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Augmented.restrict`: an augmented module restricted along `ι`.
* `GarsideBaxter.FiniteGeneration.cycleToTower`: the map on cycles.
* `GarsideBaxter.FiniteGeneration.cubeToMiddle`: the map on cochains.
-/

noncomputable section

universe u

open CategoryTheory Abelian
open Coalgebra (counit)
open Bialgebra (trivialModule trivialModuleEquiv moduleRep tensorObj tensorLeftMap tensorMap)
open scoped TensorProduct ModuleCat

namespace GarsideBaxter.FiniteGeneration

/-- A product of a family composed with a map of bialgebras. -/
theorem convFamily_comp {k C D A ι : Type*} [CommRing k] [Ring C] [Bialgebra k C] [Ring D]
    [Bialgebra k D] [Ring A] [Algebra k A] [Coalgebra.IsCocomm k C] [Coalgebra.IsCocomm k D]
    [DecidableEq ι] {φ : ι → (C →ₐ[k] A)} (hφ : CommutingFamily φ) (f : D →ₐc[k] C)
    (hψ : CommutingFamily fun i => (φ i).comp (f : D →ₐ[k] C)) (s : Finset ι) :
    (convFamily hφ s).comp (f : D →ₐ[k] C) = convFamily hψ s := by
  induction s using Finset.induction with
  | empty =>
    rw [convFamily_empty, convFamily_empty]
    ext d
    exact congrArg (algebraMap k A) (CoalgHomClass.counit_comp_apply f d)
  | insert a s ha ih =>
    refine toConv_toLinearMap_injective ?_
    rw [convFamily_insert hψ ha, toConv_convPair, ← ih, convFamily_insert hφ ha]
    refine congrArg WithConv.toConv ((congrArg (·.comp (f : D →ₗc[k] C).toLinearMap)
      (congrArg WithConv.ofConv (toConv_convPair (φ a) (convFamily hφ s) _))).trans
        (LinearMap.convMul_comp_coalgHom_distrib _ _ (f : D →ₗc[k] C))) |>.trans ?_
    rfl

variable {k K H : Type u} [Field k] [Ring K] [HopfAlgebra k K] [Ring H] [HopfAlgebra k H]

/-- An augmented module restricted along a map of bialgebras. -/
def Augmented.restrict (P : Augmented k H) (ι : K →ₐc[k] H) : Augmented k K where
  obj := (ModuleCat.restrictScalars (ringHomOf ι)).obj P.obj
  aug := (ModuleCat.restrictScalars (ringHomOf ι)).map P.aug ≫ (comapTrivialIso ι).hom
  gen := P.gen
  aug_gen := P.aug_gen

variable [Coalgebra.IsCocomm k H] [Coalgebra.IsCocomm k K] {Γ : Type u} [Group Γ] {I : Type u}
  [Fintype I] [DecidableEq I] [MulAction Γ I] {π : H →ₐc[k] MonoidAlgebra k Γ}
  (P : Augmented k H) (ι : K →ₐc[k] H) {M : ℕ} (o : I ≃ Fin M)

/-- The identification of the factors. -/
def restrictVal : P.obj →ₗ[k] (P.restrict ι).obj where
  toFun v := v
  map_add' _ _ := rfl
  map_smul' r v := (congrArg (fun h : H => h • v) ((ι : K →ₐ[k] H).commutes r)).symm

/-- The unit vector at the position `j` of the numbering. -/
def positionVec (j : ℕ) : I → k := fun i => if (o i : ℕ) = j then 1 else 0

/-- The tuple of positions `j-1, …, 0`. -/
def positionTuple : ∀ j, Fin j → I → k
  | 0 => fun l => l.elim0
  | j + 1 => Matrix.vecCons (positionVec o j) (positionTuple j)

/-- The tensor power over `I` read over `Fin M` in the restricted module. -/
def orderPower : (⨂[k] _ : I, P.obj) →ₗ[k] (P.restrict ι).powerObj (Fin M) :=
  (P.restrict ι).powerVal (Fin M) ∘ₗ
    PiTensorProduct.map (fun _ => restrictVal P ι) ∘ₗ
      (PiTensorProduct.reindex k (fun _ : I => P.obj) o).toLinearMap

omit [Coalgebra.IsCocomm k H] [Fintype I] [DecidableEq I] in
/-- `orderPower` on a pure tensor. -/
theorem orderPower_tprod (p : I → P.obj) :
    orderPower P ι o (PiTensorProduct.tprod k p) = (P.restrict ι).powerVal (Fin M)
      (PiTensorProduct.tprod k fun m => restrictVal P ι (p (o.symm m))) := by
  rw [orderPower, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]

/-- The first `j` positions in the tower, the augmentation on the others. -/
def positionRead (j : ℕ) (h : j ≤ M) :
    (⨂[k] _ : I, P.obj) →ₗ[k] tower k (P.restrict ι).obj (trivialModule k K) j :=
  ((P.restrict ι).powerToTower M j h).hom.restrictScalars k ∘ₗ orderPower P ι o

omit [Coalgebra.IsCocomm k H] [Fintype I] [DecidableEq I] in
/-- `positionRead` on a pure tensor. -/
theorem positionRead_tprod (j : ℕ) (h : j ≤ M) (p : I → P.obj) :
    positionRead P ι o j h (PiTensorProduct.tprod k p) =
      (∏ m ∈ Finset.univ.filter fun m : Fin M => j ≤ (m : ℕ), P.functional (p (o.symm m))) •
        pureOver k (P.restrict ι).obj (trivialModule k K) j
          (fun m => restrictVal P ι (p (o.symm (Fin.castLE h m))))
          ((trivialModuleEquiv k K).symm 1) :=
  (congrArg ((P.restrict ι).powerToTower M j h) (orderPower_tprod P ι o p)).trans
    ((P.restrict ι).powerToTower_tprod M j h _)

omit [Coalgebra.IsCocomm k H] [Fintype I] in
/-- A position outside the tower carries the augmentation. -/
theorem positionRead_killFactor (j : ℕ) (h : j ≤ M) {g : I} (hg : j ≤ (o g : ℕ)) :
    positionRead P ι o j h ∘ₗ killFactor P.functional P.gen g = positionRead P ι o j h := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun p => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, killFactor_tprod,
    positionRead_tprod]
  refine congrArg₂ (· • ·) (Finset.prod_congr rfl fun m _ => ?_) ?_
  · rcases eq_or_ne (o.symm m) g with rfl | hne
    · simp [P.functional_gen]
    · simp [hne]
  · refine congrArg (fun q => pureOver k _ _ j q _) (funext fun m => ?_)
    rw [Function.update_of_ne]
    intro he
    rw [← he, Equiv.apply_symm_apply, Fin.val_castLE] at hg
    omega

/-- The projection of the positions below `m` to `Ω`. -/
def fixPrefix : ℕ → Module.End k (⨂[k] _ : I, P.obj)
  | 0 => 1
  | m + 1 => if h : m < M then
      (1 - killFactor P.functional P.gen (o.symm ⟨m, h⟩)) * fixPrefix m else fixPrefix m

omit [Coalgebra.IsCocomm k H] [Fintype I] in
/-- The projection of a prefix on a pure tensor. -/
theorem fixPrefix_tprod (m : ℕ) (p : I → P.obj) :
    fixPrefix P o m (PiTensorProduct.tprod k p) = PiTensorProduct.tprod k fun i =>
      if (o i : ℕ) < m then p i - P.functional (p i) • P.gen else p i := by
  induction m with
  | zero => simp [fixPrefix]
  | succ m ih =>
    rw [fixPrefix]
    split_ifs with h
    · rw [Module.End.mul_apply, ih, LinearMap.sub_apply, Module.End.one_apply, killFactor_tprod]
      set q := fun i => if (o i : ℕ) < m then p i - P.functional (p i) • P.gen else p i with hq
      set g := o.symm ⟨m, h⟩ with hg
      have hqg : q g = p g := if_neg (by rw [hg, Equiv.apply_symm_apply]; simp)
      have hsub := (PiTensorProduct.tprod k (s := fun _ : I => P.obj)).map_update_sub q g (q g)
        (P.functional (q g) • P.gen)
      rw [Function.update_eq_self] at hsub
      refine hsub.symm.trans (congrArg _ (funext fun i => ?_))
      rcases eq_or_ne i g with rfl | hi
      · rw [Function.update_self, hqg, if_pos (by rw [hg, Equiv.apply_symm_apply]; simp)]
      · have : (o i : ℕ) ≠ m := fun hh => hi (by rw [hg, Equiv.eq_symm_apply]; exact Fin.ext hh)
        rw [Function.update_of_ne hi, hq]
        exact if_congr (by omega) rfl rfl
    · rw [ih]
      refine congrArg _ (funext fun i => if_congr ?_ rfl rfl)
      have := (o i).isLt
      omega

omit [Coalgebra.IsCocomm k H] [Fintype I] in
/-- A tensor killed at the positions below `m` is fixed by the projection. -/
theorem fixPrefix_eq_self (m : ℕ) {z : ⨂[k] _ : I, P.obj}
    (hz : ∀ g, (o g : ℕ) < m → killFactor P.functional P.gen g z = 0) :
    fixPrefix P o m z = z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [fixPrefix]
    split_ifs with h
    · rw [Module.End.mul_apply, ih fun g hg => hz g (by omega), LinearMap.sub_apply,
        Module.End.one_apply, hz _ (by simp), sub_zero]
    · exact ih fun g hg => hz g (by omega)

omit [Coalgebra.IsCocomm k H] [Fintype I] in
/-- Tensors killed at all positions of the tower read into the tower of `Ω`. -/
theorem inclusion_retract_read (j : ℕ) (h : j ≤ M) {z : ⨂[k] _ : I, P.obj}
    (hz : ∀ g, (o g : ℕ) < j → killFactor P.functional P.gen g z = 0) :
    (P.restrict ι).towerInclusion j
        ((P.restrict ι).towerRetract j (positionRead P ι o j h z)) =
      positionRead P ι o j h z := by
  have key : ((P.restrict ι).towerInclusion j).hom.restrictScalars k ∘ₗ
        (P.restrict ι).towerRetract j ∘ₗ positionRead P ι o j h =
      positionRead P ι o j h ∘ₗ fixPrefix P o j := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun p => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, fixPrefix_tprod,
      positionRead_tprod, map_smul]
    refine congrArg₂ (· • ·) (Finset.prod_congr rfl fun m hm => ?_) ?_
    · have := (Finset.mem_filter.1 hm).2
      rw [Equiv.apply_symm_apply, if_neg (by omega)]
    · refine ((P.restrict ι).towerInclusion_retract j _).trans ?_
      refine congrArg (fun q => pureOver k _ _ j q _) (funext fun m => ?_)
      rw [Equiv.apply_symm_apply, Fin.val_castLE, if_pos m.isLt, map_sub, map_smul]
      rfl
  exact (LinearMap.congr_fun key z).trans
    (congrArg (positionRead P ι o j h) (fixPrefix_eq_self P o j hz))

/-- The retraction in the factors after the first. -/
def Augmented.middleRetract (R : Augmented k K) (j : ℕ) :
    tensorObj k R.obj (tower k R.obj (trivialModule k K) j) →ₗ[k]
      tensorObj k R.obj (tower k R.omega (trivialModule k K) j) where
  toFun x := (R.towerRetract j).lTensor R.obj x
  map_add' x y := map_add ((R.towerRetract j).lTensor R.obj) x y
  map_smul' r x := by
    show (R.towerRetract j).lTensor R.obj
        (Hopf.tensorRep (moduleRep R.obj) (moduleRep _) (algebraMap k K r) x) =
      Hopf.tensorRep (moduleRep R.obj) (moduleRep _) (algebraMap k K r)
        ((R.towerRetract j).lTensor R.obj x)
    rw [Bialgebra.tensorRep_algebraMap, Bialgebra.tensorRep_algebraMap]
    exact ((R.towerRetract j).lTensor R.obj).map_smul r x

omit [Coalgebra.IsCocomm k K] in
/-- The retraction in the factors after the first on a pure tensor. -/
theorem Augmented.middleRetract_tmul (R : Augmented k K) (j : ℕ) (v : R.obj)
    (w : tower k R.obj (trivialModule k K) j) :
    R.middleRetract j (tensorTmul R.obj _ v w) = tensorTmul R.obj _ v (R.towerRetract j w) :=
  LinearMap.lTensor_tmul _ _ _ _

omit [Coalgebra.IsCocomm k H] [Fintype I] in
/-- Tensors killed below the last position read into `P` times the tower of `Ω`. -/
theorem middle_retract_read (j : ℕ) (h : j + 1 ≤ M) {z : ⨂[k] _ : I, P.obj}
    (hz : ∀ g, (o g : ℕ) < j → killFactor P.functional P.gen g z = 0) :
    tensorLeftMap k (P.restrict ι).obj ((P.restrict ι).towerInclusion j)
        ((P.restrict ι).middleRetract j (positionRead P ι o (j + 1) h z)) =
      positionRead P ι o (j + 1) h z := by
  let X := (tensorLeftMap k (P.restrict ι).obj
      ((P.restrict ι).towerInclusion j)).hom.restrictScalars k ∘ₗ (P.restrict ι).middleRetract j
  have key : ∀ p : I → P.obj, X (positionRead P ι o (j + 1) h (PiTensorProduct.tprod k p)) =
      positionRead P ι o (j + 1) h (fixPrefix P o j (PiTensorProduct.tprod k p)) := fun p => by
    rw [fixPrefix_tprod, positionRead_tprod, positionRead_tprod]
    refine (X.map_smul _ _).trans (congrArg₂ (· • ·) (Finset.prod_congr rfl fun m hm => ?_) ?_)
    · have := (Finset.mem_filter.1 hm).2
      rw [Equiv.apply_symm_apply, if_neg (by omega)]
    · refine ((congrArg _ ((P.restrict ι).middleRetract_tmul j _ _)).trans
        (tensorLeftMap_tmul _ _ _ _)).trans (congrArg₂ (fun v w => tensorTmul _ _ v w) ?_ ?_)
      · simp
      · refine ((P.restrict ι).towerInclusion_retract j _).trans ?_
        refine congrArg (fun q => pureOver k _ _ j q _) (funext fun m => ?_)
        simp only [Function.comp_apply, Equiv.apply_symm_apply, Fin.val_castLE, Fin.val_castSucc,
          if_pos m.isLt, map_sub, map_smul]
        rfl
  have key' : X ∘ₗ positionRead P ι o (j + 1) h =
      positionRead P ι o (j + 1) h ∘ₗ fixPrefix P o j :=
    PiTensorProduct.ext (MultilinearMap.ext fun p => key p)
  exact (LinearMap.congr_fun key' z).trans
    (congrArg (positionRead P ι o (j + 1) h) (fixPrefix_eq_self P o j hz))

omit [Coalgebra.IsCocomm k H] [Fintype I] [DecidableEq I] in
/-- Dropping the last position of the tower. -/
theorem step_positionRead (j : ℕ) (h : j + 1 ≤ M) (z : ⨂[k] _ : I, P.obj) :
    (trivialTensor _).hom (tensorMap (P.restrict ι).aug _ (positionRead P ι o (j + 1) h z)) =
      positionRead P ι o j (Nat.le_of_succ_le h) z := by
  let T := tower k (P.restrict ι).obj (trivialModule k K) j
  have key : ((trivialTensor T).hom.hom.restrictScalars k ∘ₗ
      (tensorMap (P.restrict ι).aug T).hom.restrictScalars k) ∘ₗ positionRead P ι o (j + 1) h =
      positionRead P ι o j (Nat.le_of_succ_le h) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun p => ?_)
    refine (congrArg (fun q => (trivialTensor T).hom (tensorMap (P.restrict ι).aug T q))
      (positionRead_tprod P ι o (j + 1) h p)).trans ?_
    refine Eq.trans ?_ (positionRead_tprod P ι o j (Nat.le_of_succ_le h) p).symm
    refine (congrArg ((trivialTensor T).hom.hom.restrictScalars k)
      (((tensorMap (P.restrict ι).aug T).hom.restrictScalars k).map_smul _ _)).trans ?_
    refine (((trivialTensor T).hom.hom.restrictScalars k).map_smul _ _).trans ?_
    refine (congrArg (_ • ·) ((congrArg (trivialTensor T).hom
      (tensorMap_tmul (P.restrict ι).aug T _ _)).trans (trivialTensor_tmul T _ _))).trans ?_
    refine (smul_smul _ _ _).trans (congrArg₂ (· • ·) ?_ rfl)
    rw [Finset.prod_filter, Finset.prod_filter,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨j, h⟩ : Fin M)),
      ← Finset.prod_erase_mul (Finset.univ) (fun m : Fin M => if j ≤ (m : ℕ) then _ else (1 : k))
        (Finset.mem_univ (⟨j, h⟩ : Fin M)), if_neg (by simp), mul_one, if_pos le_rfl]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun m hm => if_congr ?_ rfl rfl) rfl
    have : (m : ℕ) ≠ j := fun hh => Finset.ne_of_mem_erase hm (Fin.ext hh)
    omega
  exact LinearMap.congr_fun key z

variable (hπ : ∀ a, π (ι a) = algebraMap k _ (counit (R := k) a))

include hπ in
/-- On `K` the twisted action is the diagonal one. -/
theorem cubeRep_incl (j : ℕ) (a : K) :
    cubeRep (moduleRep P.obj) I π j (ι a) =
      convFamily (φ := fun g => (factorAlt (moduleRep P.obj) (I := I) j g).comp (ι : K →ₐ[k] H))
        (fun g g' hg a b => commutingFamily_factorAlt (moduleRep P.obj) j g g' hg (ι a) (ι b))
        Finset.univ a := by
  refine Eq.trans ?_ (DFunLike.congr_fun
    (convFamily_comp (commutingFamily_factorAlt (moduleRep P.obj) j) ι _ Finset.univ) a)
  simp only [cubeRep, convPair, AlgHom.comp_apply]
  have hc : Bialgebra.comulAlgHom k H (ι a) =
      TensorProduct.map (ι : K →ₐ[k] H).toLinearMap (ι : K →ₐ[k] H).toLinearMap
        (Coalgebra.comul (R := k) a) := (CoalgHomClass.map_comp_comul_apply ι a).symm
  rw [hc]
  have hr : (ι : K →ₐ[k] H) a = (ι : K →ₐ[k] H)
      (TensorProduct.rid k K ((counit (R := k)).lTensor K (Coalgebra.comul (R := k) a))) := by
    rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
  rw [hr]
  induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    simp only [TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, map_smul, AlgHom.toLinearMap_apply, AlgHom.comp_apply]
    erw [hπ, AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Evaluation of a cochain, read over `Fin M`, as a map of `K`-modules. -/
def evalOrder (hπ : ∀ a, π (ι a) = algebraMap k _ (counit (R := k) a)) (j : ℕ)
    (v : Fin j → I → k) :
    (ModuleCat.restrictScalars (ringHomOf ι)).obj (cubeObj I π P j) ⟶
      (P.restrict ι).powerObj (Fin M) :=
  ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars (ringHomOf ι)).obj (cubeObj I π P j))
    (Y := (P.restrict ι).powerObj (Fin M))
    { toFun := fun x => orderPower P ι o (cubeVal I π P j x v)
      map_add' := fun x y => by
        exact (congrArg (fun q => orderPower P ι o (q v))
          (map_add (cubeVal I π P j) (show cubeObj I π P j from x) y)).trans
            (map_add (orderPower P ι o) _ _)
      map_smul' := fun a x => by
        show orderPower P ι o (cubeRep (moduleRep P.obj) I π j (ι a)
          (cubeVal I π P j x) v) = _
        let ρ := moduleRep (k := k) (P.restrict ι).obj
        let L : ((I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, P.obj) →ₗ[k]
            ⨂[k] _ : Fin M, (P.restrict ι).obj :=
          { toFun := fun y => PiTensorProduct.map (fun _ => restrictVal P ι)
              (PiTensorProduct.reindex k (fun _ : I => P.obj) o (y v))
            map_add' := fun y z => by simp
            map_smul' := fun r y => by simp }
        let χ : I → (K →ₐ[k] Module.End k (⨂[k] _ : Fin M, (P.restrict ι).obj)) := fun g =>
          (factorHom k (Fin M) _ (o g)).comp ρ
        have hχ : CommutingFamily χ := fun g g' hg a b =>
          commutingFamily_factor ρ (o g) (o g') (o.injective.ne hg) a b
        have hmap := map_convFamily hχ (commutingFamily_factor (ι := Fin M) ρ) o.toEmbedding
          (AlgHom.id k _) (fun g => rfl) Finset.univ
        rw [Finset.univ_map_equiv_to_embedding, AlgHom.id_comp] at hmap
        have hL := comp_convFamily
          (f := fun g => (factorAlt (moduleRep P.obj) (I := I) j g).comp (ι : K →ₐ[k] H))
          (fun g g' hg a b => commutingFamily_factorAlt (moduleRep P.obj) j g g' hg (ι a) (ι b))
          hχ L Finset.univ (fun g _ c => LinearMap.ext fun y => by
            show PiTensorProduct.map (fun _ => restrictVal P ι)
                (PiTensorProduct.reindex k (fun _ : I => P.obj) o
                  (factorHom k I P.obj g (moduleRep P.obj (ι c)) (y v))) =
              factorHom k (Fin M) _ (o g) (ρ c) (PiTensorProduct.map (fun _ => restrictVal P ι)
                (PiTensorProduct.reindex k (fun _ : I => P.obj) o (y v)))
            induction y v using PiTensorProduct.induction_on with
            | smul_tprod r p =>
              simp only [map_smul, factorHom_tprod, PiTensorProduct.reindex_tprod,
                PiTensorProduct.map_tprod]
              refine congrArg (fun q => r • PiTensorProduct.tprod k q) (funext fun m => ?_)
              rcases eq_or_ne m (o g) with rfl | hm
              · rw [Function.update_apply, if_pos (Equiv.symm_apply_apply o g),
                  Function.update_self, Equiv.symm_apply_apply]
                rfl
              · rw [Function.update_of_ne hm,
                  Function.update_of_ne fun hh => hm (by rw [← hh, Equiv.apply_symm_apply])]
            | add y z hy hz => simp only [map_add, hy, hz]) a
        rw [hmap] at hL
        rw [cubeRep_incl P ι hπ]
        exact congrArg ((P.restrict ι).powerVal (Fin M))
          (LinearMap.congr_fun hL (cubeVal I π P j x)) }

/-- A value of a cochain read in the tower, as a map of `K`-modules. -/
def cubeRead (hπ : ∀ a, π (ι a) = algebraMap k _ (counit (R := k) a)) (j i : ℕ) (h : i ≤ M) :
    (ModuleCat.restrictScalars (ringHomOf ι)).obj (cubeObj I π P j) ⟶
      tower k (P.restrict ι).obj (trivialModule k K) i :=
  evalOrder P ι o hπ j (positionTuple o j) ≫ (P.restrict ι).powerToTower M i h

/-- The value of `cubeRead`. -/
theorem cubeRead_apply (j i : ℕ) (h : i ≤ M) (x : cubeObj I π P j) :
    cubeRead P ι o hπ j i h x =
      positionRead P ι o i h (cubeVal I π P j x (positionTuple o j)) :=
  rfl

omit [Fintype I] in
/-- A position tuple consists of unit vectors. -/
theorem positionTuple_eq : ∀ (j : ℕ) (h : j ≤ M),
    positionTuple (k := k) o j = fun l : Fin j => unitVec k (o.symm ⟨j - 1 - l, by omega⟩)
  | 0, _ => funext fun l => l.elim0
  | j + 1, h => funext fun l => by
    refine Fin.cases ?_ (fun l => ?_) l
    · funext i
      simp [positionTuple, positionVec, Pi.single_apply, Equiv.eq_symm_apply, Fin.ext_iff]
    · show positionTuple o j l = _
      rw [positionTuple_eq j (by omega)]
      exact congrArg (fun g => unitVec k (o.symm g))
        (Fin.ext (by simp only [Fin.val_succ]; omega))

/-- The values of cochains at position tuples are killed at the positions below the degree. -/
theorem killFactor_cubeVal (j : ℕ) (h : j ≤ M) (x : cubeObj I π P j) (g : I)
    (hg : (o g : ℕ) < j) :
    killFactor P.functional P.gen g (cubeVal I π P j x (positionTuple o j)) = 0 := by
  rw [positionTuple_eq o j h]
  have := cubeVal_mem I π P j x (fun l => o.symm ⟨j - 1 - l, by omega⟩)
    ⟨j - 1 - (o g : ℕ), by omega⟩
  convert this using 3
  exact o.injective (Fin.ext (by simp; omega))

/-- **The key identity**: of a differential only the next position is seen. -/
theorem cubeRead_cubeMap (j : ℕ) (h : j + 1 ≤ M) (y : cubeObj I π P (j + 1)) :
    cubeRead P ι o hπ j (j + 1) h (cubeMap I π P j y) =
      cubeRead P ι o hπ (j + 1) (j + 1) h y := by
  rw [cubeRead_apply, cubeRead_apply, cubeVal_cubeMap, cubeD_apply, map_vecCons_one, map_sum,
    Finset.sum_eq_single (o.symm ⟨j, h⟩)]
  · refine congrArg _ (congrArg _ (congrArg (Matrix.vecCons · _) (funext fun i => ?_)))
    simp [positionVec, Pi.single_apply, Equiv.eq_symm_apply, Fin.ext_iff]
  · intro g _ hg
    have hgj : (o g : ℕ) ≠ j := fun hh => hg (by rw [Equiv.eq_symm_apply]; exact Fin.ext hh)
    have ht : Matrix.vecCons (unitVec k g) (positionTuple o j) =
        fun l => unitVec k ((Fin.cons g fun l : Fin j => o.symm ⟨j - 1 - l, by omega⟩ :
          Fin (j + 1) → I) l) := by
      rw [positionTuple_eq o j (by omega)]
      funext l
      refine Fin.cases ?_ (fun l => ?_) l <;> simp
    rcases lt_or_gt_of_ne hgj with hlt | hgt
    · rw [(cubeVal I π P (j + 1) y).map_eq_zero_of_eq _
        (i := 0) (j := (⟨j - 1 - (o g : ℕ), by omega⟩ : Fin j).succ) ?_ (Fin.succ_ne_zero _).symm,
        map_zero]
      rw [positionTuple_eq o j (by omega)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
      refine congrArg (unitVec k) (o.injective (Fin.ext ?_))
      simp
      omega
    · have hk : killFactor P.functional P.gen g
          (cubeVal I π P (j + 1) y (Matrix.vecCons (unitVec k g) (positionTuple o j))) = 0 := by
        rw [ht]
        have h0 := cubeVal_mem I π P (j + 1) y
          (Fin.cons g fun l : Fin j => o.symm ⟨j - 1 - l, by omega⟩) 0
        rwa [Fin.cons_zero] at h0
      exact (LinearMap.congr_fun (positionRead_killFactor P ι o (j + 1) h (g := g) (by omega))
        _).symm.trans ((congrArg (positionRead P ι o (j + 1) h) hk).trans (map_zero _))
  · exact fun hh => absurd (Finset.mem_univ _) hh

/-- The map of cochains to `P` times the tower of `Ω`. -/
def cubeToMiddle (hπ : ∀ a, π (ι a) = algebraMap k _ (counit (R := k) a)) (j : ℕ)
    (h : j + 1 ≤ M) :
    (ModuleCat.restrictScalars (ringHomOf ι)).obj (cubeObj I π P j) ⟶
      tensorObj k (P.restrict ι).obj
        (tower k (P.restrict ι).omega (trivialModule k K) j) :=
  ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars (ringHomOf ι)).obj (cubeObj I π P j))
    (Y := tensorObj k (P.restrict ι).obj (tower k (P.restrict ι).omega (trivialModule k K) j))
    { toFun := fun x => (P.restrict ι).middleRetract j (cubeRead P ι o hπ j (j + 1) h x)
      map_add' := fun x y => (congrArg _ (map_add (cubeRead P ι o hπ j (j + 1) h).hom x y)).trans
        (map_add ((P.restrict ι).middleRetract j) _ _)
      map_smul' := fun a x => by
        have hinc : ∀ y : cubeObj I π P j,
            tensorLeftMap k (P.restrict ι).obj ((P.restrict ι).towerInclusion j)
              ((P.restrict ι).middleRetract j (cubeRead P ι o hπ j (j + 1) h y)) =
            cubeRead P ι o hπ j (j + 1) h y := fun y =>
          middle_retract_read P ι o j h fun g hg =>
            killFactor_cubeVal P o j (by omega) y g hg
        refine Module.Flat.lTensor_preserves_injective_linearMap (M := (P.restrict ι).obj)
          (((P.restrict ι).towerInclusion j).hom.restrictScalars k)
          ((P.restrict ι).towerInclusion_injective j) ?_
        exact ((hinc (a • x)).trans (map_smul (cubeRead P ι o hπ j (j + 1) h).hom a x)).trans
          ((congrArg (a • ·) (hinc x).symm).trans
            ((tensorLeftMap k (P.restrict ι).obj
              ((P.restrict ι).towerInclusion j)).hom.map_smul a _).symm) }

/-- The middle map followed by the inclusion. -/
theorem tensorLeftMap_cubeToMiddle (j : ℕ) (h : j + 1 ≤ M) (x : cubeObj I π P j) :
    tensorLeftMap k (P.restrict ι).obj ((P.restrict ι).towerInclusion j)
        (cubeToMiddle P ι o hπ j h x) =
      cubeRead P ι o hπ j (j + 1) h x :=
  middle_retract_read P ι o j h fun g hg => killFactor_cubeVal P o j (by omega) x g hg

/-- Cycles read into the tower of `Ω`. -/
theorem inclusion_retract_cycle (j : ℕ) (h : j + 1 ≤ M) (z : cycles I π P j) :
    (P.restrict ι).towerInclusion (j + 1) ((P.restrict ι).towerRetract (j + 1)
        (cubeRead P ι o hπ j (j + 1) h (cyclesInclusion I π P j z))) =
      cubeRead P ι o hπ j (j + 1) h (cyclesInclusion I π P j z) := by
  obtain ⟨y, rfl⟩ := cyclesProjection_surjective I π P j z
  rw [cyclesInclusion_projection, cubeRead_cubeMap P ι o hπ j h y]
  exact inclusion_retract_read P ι o (j + 1) h fun g hg =>
    killFactor_cubeVal P o (j + 1) h y g hg

/-- The map of cycles to the tower of `Ω`. -/
def cycleToTower (hπ : ∀ a, π (ι a) = algebraMap k _ (counit (R := k) a)) (j : ℕ)
    (h : j + 1 ≤ M) :
    (ModuleCat.restrictScalars (ringHomOf ι)).obj (cycles I π P j) ⟶
      tower k (P.restrict ι).omega (trivialModule k K) (j + 1) :=
  let R := (ModuleCat.restrictScalars (ringHomOf ι)).map (cyclesInclusion I π P j) ≫
    cubeRead P ι o hπ j (j + 1) h
  ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars (ringHomOf ι)).obj (cycles I π P j))
    (Y := tower k (P.restrict ι).omega (trivialModule k K) (j + 1))
    { toFun := fun z => (P.restrict ι).towerRetract (j + 1) (R z)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun a z => (P.restrict ι).towerInclusion_injective (j + 1)
        ((inclusion_retract_cycle P ι o hπ j h _).trans ((map_smul R.hom a z).trans
          ((congrArg (a • ·) (inclusion_retract_cycle P ι o hπ j h z).symm).trans
            (map_smul ((P.restrict ι).towerInclusion (j + 1)).hom a _).symm))) }

/-- The map of cycles followed by the inclusion. -/
theorem towerInclusion_cycleToTower (j : ℕ) (h : j + 1 ≤ M) (z : cycles I π P j) :
    (P.restrict ι).towerInclusion (j + 1) (cycleToTower P ι o hπ j h z) =
      cubeRead P ι o hπ j (j + 1) h (cyclesInclusion I π P j z) :=
  inclusion_retract_cycle P ι o hπ j h z

end GarsideBaxter.FiniteGeneration
