/-
The cube complex of an augmented vector space over a finite index set.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.TensorPower
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.StdBasis

/-!
# The tensor power of a two-term resolution

Let `ε : V → k` be a functional with `ε e = 1` and `Ω` its kernel.  The `I`-th tensor power of
`Ω → V` is realised inside alternating maps `(k^I)^j → V^{⊗I}`: a cochain of degree `j` takes, on
unit vectors, values in the tensors with factor in `Ω` at each of their indices.  The differential
is contraction with the vector `(1, …, 1)`, so no ordering of `I` and no sign enters.  The complex,
augmented by the product of the `ε`, is exact.

## Main definitions

* `GarsideBaxter.FiniteGeneration.cubeSub`: the cochains of degree `j`.
* `GarsideBaxter.FiniteGeneration.cubeD`: the differential.

## Main results

* `GarsideBaxter.FiniteGeneration.exists_cubeD_eq`: exactness.
-/

noncomputable section

open scoped TensorProduct

namespace GarsideBaxter.FiniteGeneration

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {I : Type*} [Fintype I]
  [DecidableEq I] {ε : V →ₗ[k] k} {e : V}

variable (I) (ε) in
/-- The product of the augmentations on a tensor power. -/
def augPower : (⨂[k] _ : I, V) →ₗ[k] k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k I k).compLinearMap fun _ => ε)

omit [DecidableEq I] in
/-- The product of the augmentations on a pure tensor. -/
theorem augPower_tprod (p : I → V) : augPower I ε (PiTensorProduct.tprod k p) = ∏ i, ε (p i) := by
  simp [augPower]

variable (ε e) in
/-- The projection of one factor to the line of `e` along `Ω`. -/
abbrev killFactor (g : I) : Module.End k (⨂[k] _ : I, V) :=
  factorHom k I V g (ε.smulRight e)

omit [Fintype I] in
/-- `killFactor` on a pure tensor. -/
theorem killFactor_tprod (g : I) (p : I → V) :
    killFactor ε e g (PiTensorProduct.tprod k p) =
      PiTensorProduct.tprod k (Function.update p g (ε (p g) • e)) :=
  factorHom_tprod g (ε.smulRight e) p

omit [Fintype I] in
/-- The projections of the factors commute. -/
theorem killFactor_comm (g h : I) : Commute (killFactor ε e g) (killFactor ε e h) := by
  rcases eq_or_ne g h with rfl | hgh
  · exact Commute.refl _
  · exact commute_factorHom hgh _ _

omit [Fintype I] in
/-- The projection of a factor is idempotent. -/
theorem killFactor_mul_self (he : ε e = 1) (g : I) :
    killFactor ε e g * killFactor ε e g = killFactor ε e g := by
  rw [← map_mul]
  congr 1
  ext v
  simp [he]

/-- The product of the augmentations does not see a projection. -/
theorem augPower_killFactor (he : ε e = 1) (g : I) :
    augPower I ε ∘ₗ killFactor ε e g = augPower I ε := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun p => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, killFactor_tprod,
    augPower_tprod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases eq_or_ne i g with rfl | hi
  · simp [he]
  · simp [hi]

/-- The unit vector of an index. -/
abbrev unitVec (k : Type*) [Field k] {I : Type*} [DecidableEq I] (g : I) : I → k :=
  Pi.single g 1

variable (I) (ε e) in
/-- The cochains of degree `j`: alternating maps whose values on unit vectors have factors in `Ω`
at their indices. -/
def cubeSub (j : ℕ) : Submodule k ((I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V) where
  carrier := {x | ∀ (t : Fin j → I) (i : Fin j),
    killFactor ε e (t i) (x fun l => unitVec k (t l)) = 0}
  zero_mem' t i := by simp
  add_mem' {x y} hx hy t i := by simp [hx t i, hy t i]
  smul_mem' r x hx t i := by simp [hx t i]

omit [Fintype I] in
/-- Membership in the cochains. -/
theorem mem_cubeSub {j : ℕ} {x : (I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V} :
    x ∈ cubeSub I ε e j ↔ ∀ (t : Fin j → I) (i : Fin j),
      killFactor ε e (t i) (x fun l => unitVec k (t l)) = 0 :=
  Iff.rfl

variable (k V I) in
/-- The differential: contraction with the vector `(1, …, 1)`. -/
def cubeD (j : ℕ) : ((I → k) [⋀^Fin (j + 1)]→ₗ[k] ⨂[k] _ : I, V) →ₗ[k]
    (I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V :=
  (LinearMap.applyₗ (1 : I → k)) ∘ₗ AlternatingMap.curryLeftLinearMap

omit [Fintype I] [DecidableEq I] in
/-- The differential on values. -/
theorem cubeD_apply (j : ℕ) (x : (I → k) [⋀^Fin (j + 1)]→ₗ[k] ⨂[k] _ : I, V) (v : Fin j → I → k) :
    cubeD k V I j x v = x (Matrix.vecCons 1 v) :=
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The differential squares to zero. -/
theorem cubeD_cubeD (j : ℕ) (x : (I → k) [⋀^Fin (j + 2)]→ₗ[k] ⨂[k] _ : I, V) :
    cubeD k V I j (cubeD k V I (j + 1) x) = 0 :=
  AlternatingMap.ext fun v => by
    rw [cubeD_apply, cubeD_apply]
    exact x.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by simp)

/-- The vector `(1, …, 1)` is the sum of the unit vectors. -/
theorem sum_unitVec : (∑ g : I, unitVec k g) = 1 :=
  funext fun i => by simp [Finset.sum_apply, Pi.single_apply]

/-- A value with `(1, …, 1)` in front is the sum over the unit vectors in front. -/
theorem map_vecCons_one {j : ℕ} (x : (I → k) [⋀^Fin (j + 1)]→ₗ[k] ⨂[k] _ : I, V)
    (v : Fin j → I → k) : x (Matrix.vecCons 1 v) = ∑ g, x (Matrix.vecCons (unitVec k g) v) := by
  rw [← sum_unitVec (k := k) (I := I)]
  induction (Finset.univ : Finset I) using Finset.induction with
  | empty => simpa using x.map_coord_zero (m := Matrix.vecCons (0 : I → k) v) 0 rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, x.map_vecCons_add, ih]

/-- The differential preserves the cochains. -/
theorem cubeD_mem {j : ℕ} {x : (I → k) [⋀^Fin (j + 1)]→ₗ[k] ⨂[k] _ : I, V}
    (hx : x ∈ cubeSub I ε e (j + 1)) : cubeD k V I j x ∈ cubeSub I ε e j := by
  intro t i
  rw [cubeD_apply, map_vecCons_one, map_sum]
  refine Finset.sum_eq_zero fun g _ => ?_
  have := hx (Fin.cons g t) i.succ
  rw [Fin.cons_succ] at this
  refine (congrArg _ (congrArg _ ?_)).trans this
  funext l
  refine Fin.cases ?_ (fun l => ?_) l <;> simp

/-- The augmentation vanishes on boundaries. -/
theorem augPower_cubeD (he : ε e = 1) {x : (I → k) [⋀^Fin 1]→ₗ[k] ⨂[k] _ : I, V}
    (hx : x ∈ cubeSub I ε e 1) (v : Fin 0 → I → k) : augPower I ε (cubeD k V I 0 x v) = 0 := by
  rw [cubeD_apply, map_vecCons_one, map_sum]
  refine Finset.sum_eq_zero fun g _ => ?_
  have h := hx (fun _ => g) 0
  have hv : Matrix.vecCons (unitVec k g) v = fun _ => unitVec k g :=
    funext fun l => by
      obtain rfl : l = 0 := Subsingleton.elim _ _
      rfl
  rw [hv, ← augPower_killFactor he g, LinearMap.comp_apply, h, map_zero]

variable (ε e) in
/-- The product of the projections of the first `m` factors in the numbering `Fintype.equivFin`. -/
def killPrefix : ℕ → Module.End k (⨂[k] _ : I, V)
  | 0 => 1
  | m + 1 => if h : m < Fintype.card I then
      killFactor ε e ((Fintype.equivFin I).symm ⟨m, h⟩) * killPrefix m else killPrefix m

/-- The projections commute with the prefix products. -/
theorem commute_killPrefix (g : I) (m : ℕ) :
    Commute (killFactor ε e g) (killPrefix ε e m) := by
  induction m with
  | zero => exact Commute.one_right _
  | succ m ih =>
    rw [killPrefix]
    split_ifs
    · exact (killFactor_comm g _).mul_right ih
    · exact ih

/-- A prefix product beyond an index ends with its projection. -/
theorem killPrefix_apply_eq_zero (g : I) {m : ℕ} (hm : (Fintype.equivFin I g : ℕ) < m)
    {y : ⨂[k] _ : I, V} (hy : killFactor ε e g y = 0) : killPrefix ε e m y = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [killPrefix]
    rcases eq_or_ne (Fintype.equivFin I g : ℕ) m with rfl | hne
    · rw [dif_pos (Fintype.equivFin I g).isLt, Fin.eta, Equiv.symm_apply_apply,
        (commute_killPrefix g _).eq, Module.End.mul_apply, hy, map_zero]
    · have := ih (by omega)
      split_ifs <;> simp [this]

/-- The complete prefix product is the projection to the line of the tensor power of `e`. -/
theorem killPrefix_tprod (m : ℕ) (p : I → V) :
    killPrefix ε e m (PiTensorProduct.tprod k p) = PiTensorProduct.tprod k
      fun i => if (Fintype.equivFin I i : ℕ) < m then ε (p i) • e else p i := by
  induction m with
  | zero => simp [killPrefix]
  | succ m ih =>
    rw [killPrefix]
    split_ifs with h
    · rw [Module.End.mul_apply, ih, killFactor_tprod]
      congr 1
      funext i
      rcases eq_or_ne i ((Fintype.equivFin I).symm ⟨m, h⟩) with rfl | hi
      · simp
      · have : (Fintype.equivFin I i : ℕ) ≠ m := fun hh => hi (by
          rw [Equiv.eq_symm_apply]; exact Fin.ext hh)
        rw [Function.update_of_ne hi]
        exact if_congr (by omega) rfl rfl
    · rw [ih]
      congr 1
      funext i
      exact if_congr (by have := (Fintype.equivFin I i).isLt; omega) rfl rfl

/-- The complete prefix product factors through the augmentation. -/
theorem killPrefix_card :
    killPrefix ε e (Fintype.card I) = (augPower I ε).smulRight
      (PiTensorProduct.tprod k fun _ : I => e) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun p => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.smulRight_apply, augPower_tprod,
    killPrefix_tprod, Fin.is_lt, if_true]
  exact (PiTensorProduct.tprod k).map_smul_univ (fun i => ε (p i)) (fun _ => e)

variable (ε e) in
/-- The part of the tensors whose first factor in `Ω` has the index `g`. -/
def firstKernel (g : I) : Module.End k (⨂[k] _ : I, V) :=
  killPrefix ε e (Fintype.equivFin I g : ℕ) -
    killPrefix ε e ((Fintype.equivFin I g : ℕ) + 1)

/-- The parts cover the kernel of the complete prefix product. -/
theorem sum_firstKernel :
    ∑ g, firstKernel (k := k) ε e (g : I) = 1 - killPrefix ε e (Fintype.card I) := by
  rw [← (Fintype.equivFin I).symm.sum_comp]
  simp only [firstKernel, Equiv.apply_symm_apply]
  rw [Fin.sum_univ_eq_sum_range fun m =>
    killPrefix (I := I) ε e m - killPrefix ε e (m + 1), Finset.sum_range_sub']
  rfl

/-- The part of an index is killed by its projection. -/
theorem killFactor_mul_firstKernel (he : ε e = 1) (g : I) :
    killFactor ε e g * firstKernel ε e g = 0 := by
  rw [firstKernel, killPrefix, dif_pos (Fintype.equivFin I g).isLt, Fin.eta,
    Equiv.symm_apply_apply, mul_sub, ← mul_assoc, killFactor_mul_self he, sub_self]

/-- The projections commute with the parts. -/
theorem commute_firstKernel (g h : I) : Commute (killFactor ε e g) (firstKernel ε e h) :=
  (commute_killPrefix g _).sub_right (commute_killPrefix g _)

variable (ε e) in
/-- The contracting homotopy before alternation. -/
def cubeInsert {j : ℕ} (x : (I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V) :
    (I → k) →ₗ[k] (I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V where
  toFun v := (∑ g, v g • firstKernel ε e g).compAlternatingMap x
  map_add' v w := AlternatingMap.ext fun t => by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := AlternatingMap.ext fun t => by
    simp [mul_smul, ← Finset.smul_sum]

/-- **Exactness**: a cocycle killed by the complete prefix product is a boundary. -/
theorem exists_cubeD_eq_of_killPrefix (he : ε e = 1) {j : ℕ}
    {x : (I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V} (hx : x ∈ cubeSub I ε e j)
    (hd : ∀ (i : Fin j) (v : Fin j → I → k), x (Fin.removeNth i.succ (Matrix.vecCons 1 v)) = 0)
    (hker : ∀ v, killPrefix ε e (Fintype.card I) (x v) = 0) :
    ∃ y ∈ cubeSub I ε e (j + 1), cubeD k V I j y = x := by
  refine ⟨AlternatingMap.alternatizeUncurryFin (cubeInsert ε e x), fun t i => ?_, ?_⟩
  · rw [AlternatingMap.alternatizeUncurryFin_apply, map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hval : cubeInsert ε e x (unitVec k (t l))
        (Fin.removeNth l fun m => unitVec k (t m)) =
        firstKernel ε e (t l) (x fun m => unitVec k (Fin.removeNth l t m)) := by
      simp [cubeInsert, Pi.single_apply, ite_smul, Fin.removeNth]
      rfl
    rw [hval, map_zsmul, ← Module.End.mul_apply]
    rcases eq_or_ne i l with rfl | hil
    · rw [killFactor_mul_firstKernel he, LinearMap.zero_apply]
      exact zsmul_zero _
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hil
      rw [(commute_firstKernel _ _).eq, Module.End.mul_apply]
      have := hx (Fin.removeNth l t) m
      rw [Fin.removeNth] at this
      rw [show t (l.succAbove m) = Fin.removeNth l t m from rfl] at *
      rw [this, map_zero]
      exact zsmul_zero _
  · refine AlternatingMap.ext fun v => ?_
    rw [cubeD_apply, AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ]
    rw [Finset.sum_eq_zero fun i _ => ?_, add_zero]
    · simp [cubeInsert, sum_firstKernel, hker]
    · simp only [cubeInsert, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.compAlternatingMap_apply, hd i v, map_zero]
      exact zsmul_zero _

/-- Cocycles of positive degree are boundaries. -/
theorem exists_cubeD_eq (he : ε e = 1) {j : ℕ}
    {x : (I → k) [⋀^Fin (j + 1)]→ₗ[k] ⨂[k] _ : I, V} (hx : x ∈ cubeSub I ε e (j + 1))
    (hd : cubeD k V I j x = 0) : ∃ y ∈ cubeSub I ε e (j + 2), cubeD k V I (j + 1) y = x := by
  refine exists_cubeD_eq_of_killPrefix he hx (fun i v => ?_) fun v => ?_
  · have h := congrArg (fun f => f (Fin.removeNth i v)) hd
    simp only [cubeD_apply, AlternatingMap.zero_apply] at h
    refine (congrArg _ ?_).trans h
    exact Fin.cons_comp_succ_succAbove 1 v i
  · have : (killPrefix ε e (Fintype.card I)).compAlternatingMap x = 0 := by
      refine Module.Basis.ext_alternating (Pi.basisFun k I) fun t _ => ?_
      simp only [LinearMap.compAlternatingMap_apply, Pi.basisFun_apply,
        AlternatingMap.zero_apply]
      exact killPrefix_apply_eq_zero (t 0) (Fintype.equivFin I (t 0)).isLt (hx t 0)
    exact congrArg (fun f => f v) this

/-- Cocycles of degree zero are boundaries. -/
theorem exists_cubeD_eq_zero (he : ε e = 1) {x : (I → k) [⋀^Fin 0]→ₗ[k] ⨂[k] _ : I, V}
    (hd : ∀ v, augPower I ε (x v) = 0) : ∃ y ∈ cubeSub I ε e 1, cubeD k V I 0 y = x :=
  exists_cubeD_eq_of_killPrefix he (fun _ i => i.elim0) (fun i => i.elim0) fun v => by
    rw [killPrefix_card]
    simp [hd v]

omit [DecidableEq I] in
/-- There are no cochains above the top degree. -/
theorem eq_zero_of_card_lt {j : ℕ} (hj : Fintype.card I < j)
    (x : (I → k) [⋀^Fin j]→ₗ[k] ⨂[k] _ : I, V) : x = 0 :=
  Module.Basis.ext_alternating (Pi.basisFun k I) fun t ht => by
    have := Fintype.card_le_of_injective t ht
    rw [Fintype.card_fin] at this
    omega

end GarsideBaxter.FiniteGeneration
