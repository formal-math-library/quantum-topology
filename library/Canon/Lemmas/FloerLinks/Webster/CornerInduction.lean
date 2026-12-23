/-
Induction along a map of algebras that need not keep the unit.
-/
import Canon.Lemmas.FloerLinks.Webster.StandardGlobalDimension
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Induction along a non-unital map of algebras

For a map `φ : A →ₙₐ[k] B` the image `e = φ 1` is an idempotent and `B e` is a bimodule, projective
on the left. If it is a summand of a free right `A`-module, given by elements `u j` and coordinates
`c`, then `B e ⊗_A -` does not raise the projective dimension.

## Main results

* `FloerLinks.Webster.hasProjectiveDimensionLT_induced`
* `FloerLinks.Webster.HasRightSplitting.baseChange`
-/

universe v w

open MulOpposite TensorProduct CategoryTheory

noncomputable section

namespace FloerLinks.Webster

section

variable {k : Type v} [CommRing k] {A B : Type w} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  (φ : A →ₙₐ[k] B)

/-- The image of the unit is idempotent. -/
theorem map_one_mul_map_one : φ 1 * φ 1 = φ 1 := by rw [← map_mul, one_mul]

/-- The left ideal `B (φ 1)`. -/
def cornerIdeal : Submodule B B where
  carrier := {y | y * φ 1 = y}
  add_mem' {x y} (hx : x * φ 1 = x) (hy : y * φ 1 = y) := by
    show (x + y) * φ 1 = x + y
    rw [add_mul, hx, hy]
  zero_mem' := zero_mul _
  smul_mem' r y (hy : y * φ 1 = y) := by
    show r * y * φ 1 = r * y
    rw [mul_assoc, hy]

/-- Membership in `B (φ 1)`. -/
theorem mem_cornerIdeal {y : B} : y ∈ cornerIdeal φ ↔ y * φ 1 = y := Iff.rfl

/-- Multiples by the image of the map lie in `B (φ 1)`. -/
theorem mul_map_mem_cornerIdeal (y : B) (a : A) : y * φ a ∈ cornerIdeal φ :=
  (mem_cornerIdeal φ).2 (by rw [mul_assoc, ← map_mul, mul_one])

/-- The right action of `A` on `B (φ 1)`. -/
instance cornerIdealModule : Module Aᵐᵒᵖ (cornerIdeal φ) where
  smul a y := ⟨y.1 * φ a.unop, mul_map_mem_cornerIdeal φ y.1 a.unop⟩
  one_smul y := Subtype.ext y.2
  mul_smul a b y := Subtype.ext (show y.1 * φ (a * b).unop = y.1 * φ b.unop * φ a.unop by
    rw [unop_mul, map_mul, mul_assoc])
  smul_zero _ := Subtype.ext (zero_mul _)
  smul_add a x y := Subtype.ext (add_mul x.1 y.1 (φ a.unop))
  add_smul a b y := Subtype.ext (show y.1 * φ (a.unop + b.unop) = y.1 * φ a.unop + y.1 * φ b.unop by
    rw [map_add, mul_add])
  zero_smul y := Subtype.ext (show y.1 * φ (0 : Aᵐᵒᵖ).unop = 0 by
    rw [unop_zero, map_zero, mul_zero])

/-- The two actions on `B (φ 1)` commute. -/
instance : SMulCommClass B Aᵐᵒᵖ (cornerIdeal φ) :=
  ⟨fun b a y => Subtype.ext (mul_assoc b y.1 (φ a.unop)).symm⟩

/-- The left ideal `B (φ 1)` is projective. -/
instance : Module.Projective B (cornerIdeal φ) :=
  Module.Projective.of_split (cornerIdeal φ).subtype
    ((LinearMap.toSpanSingleton B B (φ 1)).codRestrict (cornerIdeal φ) fun y => by
      show y * φ 1 * φ 1 = y * φ 1
      rw [mul_assoc, map_one_mul_map_one])
    (LinearMap.ext fun y => Subtype.ext y.2)

/-- The right module `B (φ 1)` is a summand of a free one. -/
def HasRightSplitting : Prop :=
  ∃ (ι : Type w) (u : ι → B) (c : B →ₗ[k] ι →₀ A), (∀ y a j, c (y * φ a) j = c y j * a) ∧
    ∀ y, ((c y).sum fun j a => u j * φ a) = y * φ 1

variable {φ}

/-- A summand of a free module of finite rank gives a splitting. -/
theorem hasRightSplitting_of_fintype {ι : Type*} [Fintype ι] (u : ι → B) (c : B →ₗ[k] ι → A)
    (hc : ∀ y a j, c (y * φ a) j = c y j * a) (hu : ∀ y, ∑ j, u j * φ (c y j) = y * φ 1) :
    HasRightSplitting φ := by
  classical
  let e : ULift.{w} (Fin (Fintype.card ι)) ≃ ι := Equiv.ulift.trans (Fintype.equivFin ι).symm
  refine ⟨ULift.{w} (Fin (Fintype.card ι)), fun j => u (e j),
    (Finsupp.linearEquivFunOnFinite k A _).symm.toLinearMap ∘ₗ LinearMap.funLeft k A e ∘ₗ c,
    fun y a j => hc y a (e j), fun y => ?_⟩
  rw [Finsupp.sum_fintype _ _ fun j => by rw [map_zero, mul_zero], ← hu, ← e.sum_comp]
  rfl

/-- Coordinates indexed in any universe give a splitting. -/
theorem hasRightSplitting_of_basis {ι : Type} (u : ι → B) (c : B →ₗ[k] ι →₀ A)
    (hc : ∀ y a j, c (y * φ a) j = c y j * a)
    (hu : ∀ y, ((c y).sum fun j a => u j * φ a) = y * φ 1) : HasRightSplitting φ := by
  let e : ULift.{w} ι ≃ ι := Equiv.ulift
  refine ⟨ULift.{w} ι, fun j => u (e j),
    (Finsupp.domLCongr (R := k) (M := A) e.symm).toLinearMap ∘ₗ c, fun y a j => ?_, fun y => ?_⟩
  · simp [Finsupp.equivMapDomain_apply, hc]
  · show (Finsupp.domLCongr (R := k) e.symm (c y)).sum _ = _
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.sum_equivMapDomain, ← hu]
    simp

/-- A splitting can be moved along an isomorphism of the source. -/
theorem HasRightSplitting.comp_algEquiv (h : HasRightSplitting φ) {A' : Type w} [Ring A']
    [Algebra k A'] (e : A' ≃ₐ[k] A) :
    HasRightSplitting (φ.comp (e : A' →ₙₐ[k] A)) := by
  obtain ⟨ι, u, c, hc, hu⟩ := h
  refine ⟨ι, u, Finsupp.mapRange.linearMap e.symm.toLinearMap ∘ₗ c, fun y a j => ?_, fun y => ?_⟩
  · show e.symm (c (y * φ (e a)) j) = e.symm (c y j) * a
    rw [hc, map_mul, e.symm_apply_apply]
  · show ((c y).mapRange e.symm (map_zero e.symm)).sum (fun j a => u j * φ (e a)) = y * φ (e 1)
    rw [Finsupp.sum_mapRange_index fun j => by rw [map_zero, map_zero, mul_zero], map_one, ← hu]
    simp only [e.apply_symm_apply]

/-- A splitting gives projectivity on the right. -/
theorem HasRightSplitting.projective (h : HasRightSplitting φ) :
    Module.Projective Aᵐᵒᵖ (cornerIdeal φ) := by
  obtain ⟨ι, u, c, hc, hu⟩ := h
  let uc (j : ι) : cornerIdeal φ := ⟨u j * φ 1, mul_map_mem_cornerIdeal φ (u j) 1⟩
  let i : cornerIdeal φ →ₗ[Aᵐᵒᵖ] ι →₀ Aᵐᵒᵖ :=
    { toFun := fun y => (c y.1).mapRange op op_zero
      map_add' := fun x y => Finsupp.ext fun j => by simp
      map_smul' := fun a y => Finsupp.ext fun j => by
        show op (c (y.1 * φ a.unop) j) = a * op (c y.1 j)
        rw [hc, op_mul, op_unop] }
  refine Module.Projective.of_split i (Finsupp.linearCombination Aᵐᵒᵖ uc)
    (LinearMap.ext fun y => Subtype.ext ?_)
  show (Finsupp.linearCombination Aᵐᵒᵖ uc ((c y.1).mapRange op op_zero)).1 = y.1
  refine Eq.trans ?_ ((hu y.1).trans y.2)
  rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), Finsupp.sum,
    Finsupp.sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show u j * φ 1 * φ (c y.1 j) = u j * φ (c y.1 j)
  rw [mul_assoc, ← map_mul, one_mul]

variable (φ)

/-- The map `id ⊗ φ` on tensor products with an algebra. -/
def baseChangeMap (S : Type w) [Ring S] [Algebra k S] : S ⊗[k] A →ₙₐ[k] S ⊗[k] B where
  toFun := TensorProduct.map LinearMap.id (φ : A →ₗ[k] B)
  map_smul' := map_smul _
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' x y := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', add_mul]
    | tmul s a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', mul_add]
      | tmul t b =>
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        show (s * t) ⊗ₜ[k] φ (a * b) = (s ⊗ₜ[k] φ a) * (t ⊗ₜ[k] φ b)
        rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul]

/-- The base change on a pure tensor. -/
@[simp] theorem baseChangeMap_tmul (S : Type w) [Ring S] [Algebra k S] (s : S) (a : A) :
    baseChangeMap φ S (s ⊗ₜ a) = s ⊗ₜ φ a := rfl

variable {φ}

/-- Coordinates for a splitting give coordinates after base change. -/
theorem exists_baseChange_coord {ι : Type*} (u : ι → B) (c : B →ₗ[k] ι →₀ A)
    (hc : ∀ y a j, c (y * φ a) j = c y j * a)
    (hu : ∀ y, ((c y).sum fun j a => u j * φ a) = y * φ 1) (S : Type w) [Ring S] [Algebra k S] :
    ∃ c' : S ⊗[k] B →ₗ[k] ι →₀ S ⊗[k] A,
      (∀ s z j, c' (s ⊗ₜ z) j = s ⊗ₜ c z j) ∧
      (∀ y a j, c' (y * baseChangeMap φ S a) j = c' y j * a) ∧
      ∀ y, ((c' y).sum fun j a => (1 ⊗ₜ u j) * baseChangeMap φ S a) = y * baseChangeMap φ S 1 := by
  classical
  refine ⟨(TensorProduct.finsuppRight k k S A ι).toLinearMap ∘ₗ c.lTensor S, fun s z j => by simp,
    fun y a j => ?_, fun y => ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    induction a using TensorProduct.induction_on generalizing y with
    | zero => simp
    | add a a' ha ha' =>
      rw [map_add (baseChangeMap φ S), mul_add, map_add, map_add, Finsupp.add_apply, ha, ha',
        mul_add]
    | tmul t b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [add_mul, map_add, Finsupp.add_apply, hy, hy']
      | tmul s z => simp [hc]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' =>
      rw [map_add, map_add, Finsupp.sum_add_index' (by simp) (by simp [mul_add]), hy, hy', add_mul]
    | tmul s z =>
      have key : finsuppRight k k S A ι (s ⊗ₜ c z) =
          (c z).mapRange (s ⊗ₜ[k] ·) (tmul_zero _ _) :=
        Finsupp.ext fun j => by simp
      rw [LinearMap.lTensor_tmul, key, Finsupp.sum_mapRange_index (by simp),
        show baseChangeMap φ S 1 = 1 ⊗ₜ φ 1 from rfl, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, ← hu z, Finsupp.sum, Finsupp.sum, tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [baseChangeMap_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- A splitting survives base change. -/
theorem HasRightSplitting.baseChange (h : HasRightSplitting φ) (S : Type w) [Ring S]
    [Algebra k S] : HasRightSplitting (baseChangeMap φ S) := by
  obtain ⟨ι, u, c, hc, hu⟩ := h
  obtain ⟨c', -, hc', hu'⟩ := exists_baseChange_coord u c hc hu S
  exact ⟨ι, fun j => 1 ⊗ₜ u j, c', hc', hu'⟩

variable (φ)

/-- The induced module `B (φ 1) ⊗_A N`. -/
abbrev Induced (N : Type w) [AddCommGroup N] [Module A N] : Type w :=
  Bimodule.balancedTensor B A (cornerIdeal φ) N

/-- **Induction does not raise the projective dimension.** -/
theorem hasProjectiveDimensionLT_induced (h : HasRightSplitting φ) (N : Type w) [AddCommGroup N]
    [Module A N] (d : ℕ) (hN : HasProjectiveDimensionLT (ModuleCat.of A N) (d + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of B (Induced φ N)) (d + 1) :=
  have := h.projective
  hasProjectiveDimensionLT_balancedTensor_add (m := 0)
    (hasProjectiveDimensionLT_succ_of_projective (A := B) (cornerIdeal φ) 0) d N hN

variable {N : Type w} [AddCommGroup N] [Module A N]

/-- The class of `y (φ 1) ⊗ n`. -/
def inducedTmul (y : B) (n : N) : Induced φ N :=
  Bimodule.balancedTensor.tmul B A (⟨y * φ 1, mul_map_mem_cornerIdeal φ y 1⟩ : cornerIdeal φ) n

/-- The class is additive in the first entry. -/
theorem inducedTmul_add (y y' : B) (n : N) :
    inducedTmul φ (y + y') n = inducedTmul φ y n + inducedTmul φ y' n := by
  rw [inducedTmul, inducedTmul, inducedTmul, ← Bimodule.balancedTensor.add_tmul]
  exact congrArg (Bimodule.balancedTensor.tmul B A · n) (Subtype.ext (add_mul y y' (φ 1)))

/-- The class is additive in the second entry. -/
theorem inducedTmul_add_right (y : B) (n n' : N) :
    inducedTmul φ y (n + n') = inducedTmul φ y n + inducedTmul φ y n' :=
  Bimodule.balancedTensor.tmul_add _ _ _

/-- The left action on a class. -/
theorem smul_inducedTmul (b y : B) (n : N) :
    b • inducedTmul φ y n = inducedTmul φ (b * y) n := by
  rw [inducedTmul, inducedTmul, Bimodule.balancedTensor.smul_tmul]
  exact congrArg (Bimodule.balancedTensor.tmul B A · n) (Subtype.ext (mul_assoc b y (φ 1)).symm)

/-- An element of the source moves to the module. -/
theorem inducedTmul_mul_map (y : B) (a : A) (n : N) :
    inducedTmul φ (y * φ a) n = inducedTmul φ y (a • n) := by
  rw [inducedTmul, inducedTmul, ← Bimodule.balancedTensor.op_smul_tmul]
  refine congrArg (Bimodule.balancedTensor.tmul B A · n) (Subtype.ext ?_)
  show y * φ a * φ 1 = y * φ 1 * φ a
  rw [mul_assoc, ← map_mul, mul_one, mul_assoc, ← map_mul, one_mul]

/-- The unit can be absorbed. -/
theorem inducedTmul_mul_map_one (y : B) (n : N) :
    inducedTmul φ (y * φ 1) n = inducedTmul φ y n := by rw [inducedTmul_mul_map, one_smul]

/-- The classes generate the induced module. -/
theorem induced_induction {motive : Induced φ N → Prop} (x : Induced φ N) (zero : motive 0)
    (tmul : ∀ y n, motive (inducedTmul φ y n))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  induction x using Bimodule.balancedTensor.induction_on with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | tmul y n =>
    rw [show y = ⟨y.1 * φ 1, mul_map_mem_cornerIdeal φ y.1 1⟩ from Subtype.ext y.2.symm]
    exact tmul y.1 n

/-- A map of modules that is semilinear along `φ` extends to the induced module. -/
def inducedLift {M : Type*} [AddCommGroup M] [Module B M] (f : N →+ M)
    (hf : ∀ a n, f (a • n) = φ a • f n) : Induced φ N →ₗ[B] M :=
  Bimodule.balancedTensor.lift
    (AddMonoidHom.mk' (fun y => AddMonoidHom.mk' (fun n => y.1 • f n) fun n n' => by
        rw [map_add, smul_add])
      fun y y' => AddMonoidHom.ext fun n => add_smul y.1 y'.1 (f n))
    (fun a y n => show (y.1 * φ a) • f n = y.1 • f (a • n) by rw [hf, mul_smul])
    fun b y n => mul_smul b y.1 (f n)

/-- The extension on a class. -/
theorem inducedLift_inducedTmul {M : Type*} [AddCommGroup M] [Module B M] (f : N →+ M)
    (hf : ∀ a n, f (a • n) = φ a • f n) (y : B) (n : N) :
    inducedLift φ f hf (inducedTmul φ y n) = y • f n := by
  show (y * φ 1) • f n = y • f n
  rw [mul_smul, ← hf, one_smul]

/-- A scalar moves to the module. -/
theorem algebraMap_smul_inducedTmul [Module k N] [IsScalarTower k A N] (r : k) (y : B) (n : N) :
    r • inducedTmul φ y n = inducedTmul φ y (r • n) := by
  rw [← algebraMap_smul B r (inducedTmul φ y n), smul_inducedTmul, ← algebraMap_smul A r n,
    ← inducedTmul_mul_map, Algebra.algebraMap_eq_smul_one r, Algebra.algebraMap_eq_smul_one r,
    map_smul, smul_mul_assoc, one_mul, mul_smul_comm, ← inducedTmul_mul_map_one φ (r • y),
    smul_mul_assoc]

variable {ι : Type*} [Module k N] [IsScalarTower k A N] (c : B →ₗ[k] ι →₀ A)
  (hc : ∀ y a j, c (y * φ a) j = c y j * a)

/-- The coordinates of the induced module for coordinates of `B (φ 1)`. -/
def inducedCoord : Induced φ N →ₗ[k] ι →₀ N :=
  have hadd : ∀ y y' : cornerIdeal φ, ∀ n : N, (c (y + y').1).mapRange (· • n) (zero_smul A n) =
      (c y.1).mapRange (· • n) (zero_smul A n) + (c y'.1).mapRange (· • n) (zero_smul A n) :=
    fun y y' n => Finsupp.ext fun j => by simp [add_smul]
  let f : Induced φ N →+ ι →₀ N := Bimodule.balancedTensor.liftAddHom
    (AddMonoidHom.mk' (fun y => AddMonoidHom.mk'
        (fun n => (c y.1).mapRange (· • n) (zero_smul A n))
        fun n n' => Finsupp.ext fun j => by simp)
      fun y y' => AddMonoidHom.ext fun n => hadd y y' n)
    fun a y n => Finsupp.ext fun j => by
      show c (y.1 * φ a) j • n = c y.1 j • a • n
      rw [hc, mul_smul]
  { f with
    map_smul' := fun r x => by
      induction x using induced_induction with
      | zero => simp
      | add x x' hx hx' => simp only [smul_add, AddMonoidHom.toFun_eq_coe, map_add] at hx hx' ⊢
                           rw [hx, hx']
      | tmul y n =>
        rw [algebraMap_smul_inducedTmul]
        exact Finsupp.ext fun j => smul_comm (c (y * φ 1) j) r n }

/-- The coordinates of a class. -/
theorem inducedCoord_inducedTmul (y : B) (n : N) (j : ι) :
    inducedCoord φ c hc (inducedTmul φ y n) j = c y j • n := by
  show c (y * φ 1) j • n = c y j • n
  rw [hc, mul_one]

/-- An element is rebuilt from its coordinates. -/
theorem sum_inducedCoord (u : ι → B) (hu : ∀ y, ((c y).sum fun j a => u j * φ a) = y * φ 1)
    (x : Induced φ N) : ((inducedCoord φ c hc x).sum fun j n => inducedTmul φ (u j) n) = x := by
  have h0 : ∀ j, inducedTmul φ (u j) (0 : N) = 0 := fun j => Bimodule.balancedTensor.tmul_zero _
  induction x using induced_induction with
  | zero => simp
  | add x x' hx hx' =>
    rw [map_add, Finsupp.sum_add_index' h0 (fun j => inducedTmul_add_right φ (u j)), hx, hx']
  | tmul y n =>
    have key : inducedCoord φ c hc (inducedTmul φ y n) = (c y).mapRange (· • n) (zero_smul A n) :=
      Finsupp.ext fun j => by rw [inducedCoord_inducedTmul, Finsupp.mapRange_apply]
    rw [key, Finsupp.sum_mapRange_index h0, ← inducedTmul_mul_map_one φ y n, ← hu y]
    simp only [← inducedTmul_mul_map]
    exact (map_sum (AddMonoidHom.mk' (fun z => inducedTmul φ z n) fun z z' =>
      inducedTmul_add φ z z' n) _ _).symm

end

/-! ### Restriction -/

section Restriction

variable {k : Type v} [CommRing k] {A B : Type w} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  (φ : A →ₙₐ[k] B) (M : Type w) [AddCommGroup M] [Module B M] [Module k M] [IsScalarTower k B M]

/-- The elements of a `B`-module fixed by `φ 1`, a module over `A`. -/
def restricted : Submodule k M where
  carrier := {x | φ 1 • x = x}
  add_mem' {x y} (hx : φ 1 • x = x) (hy : φ 1 • y = y) := by
    show φ 1 • (x + y) = x + y
    rw [smul_add, hx, hy]
  zero_mem' := smul_zero (φ 1)
  smul_mem' r x (hx : φ 1 • x = x) := by
    show φ 1 • r • x = r • x
    rw [smul_comm, hx]

variable {φ M}

/-- The image of `φ 1` is fixed. -/
theorem map_smul_mem_restricted (a : A) (x : M) : φ a • x ∈ restricted φ M := by
  show φ 1 • φ a • x = φ a • x
  rw [← mul_smul, ← map_mul, one_mul]

/-- The action of `A` through `φ`. -/
instance restrictedModule : Module A (restricted φ M) where
  smul a x := ⟨φ a • x.1, map_smul_mem_restricted a x.1⟩
  one_smul x := Subtype.ext x.2
  mul_smul a b x := Subtype.ext (show φ (a * b) • x.1 = φ a • φ b • x.1 by rw [map_mul, mul_smul])
  smul_zero a := Subtype.ext (smul_zero (φ a))
  smul_add a x y := Subtype.ext (smul_add (φ a) x.1 y.1)
  add_smul a b x := Subtype.ext (show φ (a + b) • x.1 = φ a • x.1 + φ b • x.1 by
    rw [map_add, add_smul])
  zero_smul x := Subtype.ext (show φ 0 • x.1 = 0 by rw [map_zero, zero_smul])

/-- The value of the action through `φ`. -/
theorem coe_smul_restricted (a : A) (x : restricted φ M) :
    ((a • x : restricted φ M) : M) = φ a • (x : M) := rfl

/-- The scalars agree. -/
instance : IsScalarTower k A (restricted φ M) :=
  ⟨fun r a x => Subtype.ext (show φ (r • a) • x.1 = r • φ a • x.1 by rw [map_smul, smul_assoc])⟩

variable (φ M) in
/-- The projection onto the fixed elements. -/
def restrictedProj : M →ₗ[k] restricted φ M :=
  (Algebra.lsmul k k M (φ 1)).codRestrict _ fun x => map_smul_mem_restricted 1 x

/-- The value of the projection. -/
@[simp] theorem coe_restrictedProj (x : M) : (restrictedProj φ M x : M) = φ 1 • x := rfl

/-- An element that acts as a nilpotent one of `B` is nilpotent on the fixed elements. -/
theorem isNilpotent_lsmul_restricted {a : A} {b : B} (hab : φ a = b * φ 1)
    (hb : IsNilpotent (Algebra.lsmul k k M b)) :
    IsNilpotent (Algebra.lsmul k k (restricted φ M) a) := by
  obtain ⟨m, hm⟩ := hb
  refine ⟨m, LinearMap.ext fun x => Subtype.ext ?_⟩
  have h : ∀ j, (((Algebra.lsmul k k (restricted φ M) a) ^ j) x).1 =
      ((Algebra.lsmul k k M b) ^ j) x.1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      set y := ((Algebra.lsmul k k (restricted φ M) a) ^ j) x
      show φ a • (y : M) = b • (y : M)
      rw [hab, mul_smul]
      exact congrArg (fun z : M => b • z) y.2
  rw [h, hm]
  rfl

end Restriction

end FloerLinks.Webster
