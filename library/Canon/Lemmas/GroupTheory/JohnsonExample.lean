/-
A test automorphism of the free group of rank six for the sign of the Johnson homomorphism.
-/
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel

/-!
# A free group example for the Johnson homomorphism

On the free group on `a₁, a₂, a₃, b₁, b₂, b₃` (the generators `0, …, 5`) the endomorphism `theta`
fixes the `aᵢ` and sends `bᵢ` to `⁅aⱼ, aₖ⁆ bᵢ`, `(i, j, k)` cyclic.  With the symplectic form
`⟨aᵢ, bᵢ⟩ = 1` its displacement at `x` is the contraction of `a₁ ∧ a₂ ∧ a₃` with `⟨·, x⟩`, and no
multiple other than this one describes the displacement of `b₁`.
-/

open scoped commutatorElement

noncomputable section

namespace JohnsonExample

/-- The exponent sum of a word in each generator. -/
def weight : FreeGroup (Fin 6) →* Multiplicative (Fin 6 → ℤ) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (Pi.single i 1)

/-- The class of a word in `ℤ⁶`. -/
def cls (x : FreeGroup (Fin 6)) : Fin 6 → ℤ := Multiplicative.toAdd (weight x)

/-- The symplectic form `⟨aᵢ, bᵢ⟩ = 1`, `⟨bᵢ, aᵢ⟩ = -1`. -/
def form : LinearMap.BilinForm ℤ (Fin 6 → ℤ) :=
  LinearMap.mk₂ ℤ
    (fun v w => v 0 * w 3 + v 1 * w 4 + v 2 * w 5 - v 3 * w 0 - v 4 * w 1 - v 5 * w 2)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The commutators `⁅a₂, a₃⁆`, `⁅a₃, a₁⁆`, `⁅a₁, a₂⁆`. -/
def shift : Fin 6 → FreeGroup (Fin 6) :=
  ![1, 1, 1, ⁅(FreeGroup.of 1 : FreeGroup (Fin 6)), FreeGroup.of 2⁆,
    ⁅(FreeGroup.of 2 : FreeGroup (Fin 6)), FreeGroup.of 0⁆,
    ⁅(FreeGroup.of 0 : FreeGroup (Fin 6)), FreeGroup.of 1⁆]

/-- The endomorphism which multiplies each generator by its commutator. -/
def theta : FreeGroup (Fin 6) →* FreeGroup (Fin 6) :=
  FreeGroup.lift fun i => shift i * FreeGroup.of i

/-- The element `a₁ ∧ a₂ ∧ a₃`. -/
def wedge : ⋀[ℤ]^3 (Fin 6 → ℤ) :=
  exteriorPower.ιMulti ℤ 3 ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]

/-- Classes add. -/
theorem cls_mul (x y : FreeGroup (Fin 6)) : cls (x * y) = cls x + cls y := by
  simp [cls]

/-- The class of a generator. -/
theorem cls_of (i : Fin 6) : cls (FreeGroup.of i) = Pi.single i 1 := by
  simp [cls, weight]

/-- The class of a power. -/
theorem cls_zpow (x : FreeGroup (Fin 6)) (m : ℤ) : cls (x ^ m) = m • cls x := by
  simp [cls]

/-- The class of a commutator is zero. -/
theorem cls_commutator (x y : FreeGroup (Fin 6)) : cls ⁅x, y⁆ = 0 := by
  simp [cls, commutatorElement_def]

/-- The projection to the quotient by the second term of the lower central series. -/
abbrev proj : FreeGroup (Fin 6) →*
    FreeGroup (Fin 6) ⧸ (⊤ : Subgroup (FreeGroup (Fin 6))).lowerCentralSeries 2 :=
  QuotientGroup.mk' _

/-- Commutators are central modulo the second term. -/
theorem proj_commutator_comm (a b x : FreeGroup (Fin 6)) :
    Commute (proj ⁅a, b⁆) (proj x) := by
  have h1 : ⁅a, b⁆ ∈ (⊤ : Subgroup (FreeGroup (Fin 6))).lowerCentralSeries 1 :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  have h2 : ⁅⁅a, b⁆, x⁆ ∈ (⊤ : Subgroup (FreeGroup (Fin 6))).lowerCentralSeries 2 :=
    Subgroup.commutator_mem_commutator h1 (Subgroup.mem_top x)
  exact commutatorElement_eq_one_iff_commute.1
    ((map_commutatorElement proj _ _).symm.trans ((QuotientGroup.eq_one_iff _).2 h2))

/-- Commutators are additive in the first entry modulo the second term. -/
theorem proj_zpow_commutator (a b : FreeGroup (Fin 6)) (m : ℤ) :
    proj ⁅a ^ m, b⁆ = proj ⁅a, b⁆ ^ m := by
  have hadd : ∀ u v : FreeGroup (Fin 6),
      proj ⁅u * v, b⁆ = proj ⁅u, b⁆ * proj ⁅v, b⁆ := fun u v => by
    have e : ⁅u * v, b⁆ = u * ⁅v, b⁆ * u⁻¹ * ⁅u, b⁆ := by
      simp only [commutatorElement_def]; group
    rw [e, map_mul, map_mul, map_mul, map_inv, ← (proj_commutator_comm v b u).eq,
      mul_inv_cancel_right, (proj_commutator_comm v b _).eq]
  let F : Multiplicative ℤ →* FreeGroup (Fin 6) ⧸
      (⊤ : Subgroup (FreeGroup (Fin 6))).lowerCentralSeries 2 :=
    { toFun := fun n => proj ⁅a ^ n.toAdd, b⁆
      map_one' := by rw [toAdd_one, zpow_zero, commutatorElement_one_left]; exact map_one proj
      map_mul' := fun p q => by rw [toAdd_mul, zpow_add, hadd] }
  have : F = zpowersHom _ (proj ⁅a, b⁆) := MonoidHom.ext_mint
    ((congrArg (fun u => proj ⁅u, b⁆) (zpow_one a)).trans (zpow_one _).symm)
  exact DFunLike.congr_fun this (Multiplicative.ofAdd m)

/-- The left factors of the commutators which express the displacement of `x`. -/
def leftFactor (x : FreeGroup (Fin 6)) : Fin 3 → FreeGroup (Fin 6) :=
  ![FreeGroup.of 1 ^ cls x 3, FreeGroup.of 2 ^ cls x 4, FreeGroup.of 0 ^ cls x 5]

/-- The right factors of the commutators which express the displacement of `x`. -/
def rightFactor : Fin 3 → FreeGroup (Fin 6) :=
  ![FreeGroup.of 2, FreeGroup.of 0, FreeGroup.of 1]

/-- The displacement of `x` modulo the second term. -/
theorem theta_mul_inv_mem (x : FreeGroup (Fin 6)) :
    theta x * x⁻¹ * ((List.ofFn fun i => ⁅leftFactor x i, rightFactor i⁆).prod)⁻¹ ∈
      (⊤ : Subgroup (FreeGroup (Fin 6))).lowerCentralSeries 2 := by
  set c := fun i => proj (shift i) with hc
  have hcomm : ∀ i y, Commute (c i) (proj y) := fun i y => by
    fin_cases i <;>
      first
      | exact proj_commutator_comm _ _ _
      | (simp only [hc, shift]; exact (map_one proj).symm ▸ Commute.one_left _)
  let R : FreeGroup (Fin 6) →* FreeGroup (Fin 6) ⧸
      (⊤ : Subgroup (FreeGroup (Fin 6))).lowerCentralSeries 2 :=
    MonoidHom.mk' (fun y => c 3 ^ cls y 3 * c 4 ^ cls y 4 * c 5 ^ cls y 5 * proj y) fun y z => by
      have h : ∀ i (w : FreeGroup (Fin 6)) (n : ℤ), Commute (proj w) (c i ^ n) := fun i w n =>
        ((hcomm i w).symm).zpow_right n
      have h' : ∀ i j (n m : ℤ), Commute (c i ^ n) (c j ^ m) := fun i j n m =>
        ((hcomm i (shift j))).zpow_zpow n m
      simp only [cls_mul, Pi.add_apply, zpow_add, map_mul]
      simp only [mul_assoc]
      rw [(h 3 y _).left_comm, (h 4 y _).left_comm, (h 5 y _).left_comm,
        (h' 5 3 _ _).left_comm, (h' 4 3 _ _).left_comm, (h' 5 4 _ _).left_comm]
  have hR : proj.comp theta = R := FreeGroup.ext_hom _ _ fun i => by
    fin_cases i <;>
      simp [R, theta, cls_of, hc, shift, -Subgroup.lowerCentralSeries_succ]
  have hx : proj (theta x) = R x := DFunLike.congr_fun hR x
  have hp : proj (List.ofFn fun i => ⁅leftFactor x i, rightFactor i⁆).prod =
      c 3 ^ cls x 3 * c 4 ^ cls x 4 * c 5 ^ cls x 5 := by
    rw [map_list_prod, List.map_ofFn, List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      List.ofFn_succ, List.prod_cons, List.ofFn_zero, List.prod_nil, mul_one, ← mul_assoc]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (proj_zpow_commutator _ _ _)
      (proj_zpow_commutator _ _ _)) (proj_zpow_commutator _ _ _)
  rw [← QuotientGroup.eq_one_iff]
  change proj (theta x * x⁻¹ * _⁻¹) = 1
  rw [map_mul, map_mul, map_inv, map_inv, hx, hp]
  exact mul_inv_eq_one.2 (mul_inv_cancel_right _ (proj x))

/-- The classes of the commutators are the contraction of `a₁ ∧ a₂ ∧ a₃`. -/
theorem sum_factors_eq (x : FreeGroup (Fin 6)) :
    ∑ i, ExteriorAlgebra.ι ℤ (cls (leftFactor x i)) * ExteriorAlgebra.ι ℤ (cls (rightFactor i)) =
      CliffordAlgebra.contractLeft (form.flip (cls x))
        (wedge : ExteriorAlgebra ℤ (Fin 6 → ℤ)) := by
  have hs : ExteriorAlgebra.ι ℤ (Pi.single 2 1 : Fin 6 → ℤ) *
      ExteriorAlgebra.ι ℤ (Pi.single 0 1) =
      -(ExteriorAlgebra.ι ℤ (Pi.single 0 1) * ExteriorAlgebra.ι ℤ (Pi.single 2 1)) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  have hd : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 → ∀ w : Fin 6 → ℤ,
      form.flip w (Pi.single i 1) = w (i + 3) := fun i hi w => by
    rcases hi with rfl | rfl | rfl <;> simp [form]
  have hw : (wedge : ExteriorAlgebra ℤ (Fin 6 → ℤ)) = ExteriorAlgebra.ι ℤ (Pi.single 0 1) *
      (ExteriorAlgebra.ι ℤ (Pi.single 1 1) * ExteriorAlgebra.ι ℤ (Pi.single 2 1)) := by
    simp [wedge, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  rw [hw, Fin.sum_univ_three, CliffordAlgebra.contractLeft_ι_mul,
    CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι, hd 0 (by simp),
    hd 1 (by simp), hd 2 (by simp)]
  simp only [leftFactor, rightFactor, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, cls_zpow, cls_of, map_smul,
    smul_mul_assoc, Algebra.algebraMap_eq_smul_one, mul_sub, mul_smul_comm, mul_one, hs, smul_neg]
  abel

/-- The upper triangular matrix with entries `a`, `b` beside the diagonal and `c` in the corner. -/
def corner (a b c : ℤ) : GL (Fin 3) ℤ where
  val := !![1, a, c; 0, 1, b; 0, 0, 1]
  inv := !![1, -a, a * b - c; 0, 1, -b; 0, 0, 1]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]; ring
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]; ring

/-- The product of two such matrices. -/
theorem corner_mul (a b c a' b' c' : ℤ) :
    corner a b c * corner a' b' c' = corner (a + a') (b + b') (c + c' + a * b') := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [corner, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The identity matrix is of this form. -/
theorem corner_zero : corner 0 0 0 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corner]

/-- The inverse of such a matrix. -/
theorem corner_inv (a b c : ℤ) : (corner a b c)⁻¹ = corner (-a) (-b) (a * b - c) := by
  rw [inv_eq_iff_mul_eq_one, corner_mul, ← corner_zero]
  congr 1 <;> ring

/-- The commutator of two such matrices lies in the corner. -/
theorem corner_commutator (a b c a' b' c' : ℤ) :
    ⁅corner a b c, corner a' b' c'⁆ = corner 0 0 (a * b' - b * a') := by
  rw [commutatorElement_def, corner_inv, corner_inv, corner_mul, corner_mul, corner_mul]
  congr 1 <;> ring

/-- The representation which reads `a₂` and `a₃`. -/
def readOff : FreeGroup (Fin 6) →* GL (Fin 3) ℤ :=
  FreeGroup.lift ![1, corner 1 0 0, corner 0 1 0, 1, 1, 1]

/-- Its entries beside the diagonal are the classes. -/
theorem exists_readOff (x : FreeGroup (Fin 6)) :
    ∃ c, readOff x = corner (cls x 1) (cls x 2) c := by
  induction x using FreeGroup.induction_on with
  | C1 => exact ⟨0, by simp [cls, corner_zero]⟩
  | of i =>
    refine ⟨0, ?_⟩
    fin_cases i <;> simp [readOff, cls_of, corner_zero]
  | inv_of i ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨cls (FreeGroup.of i) 1 * cls (FreeGroup.of i) 2 - c,
      (map_inv readOff _).trans ((congrArg _ hc).trans ((corner_inv _ _ c).trans ?_))⟩
    simp [cls]
  | mul x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨_, by rw [map_mul, hc, hd, corner_mul, cls_mul, Pi.add_apply, Pi.add_apply]⟩

/-- The second term is killed. -/
theorem readOff_eq_one {x : FreeGroup (Fin 6)}
    (hx : x ∈ (⊤ : Subgroup (FreeGroup (Fin 6))).lowerCentralSeries 2) : readOff x = 1 := by
  have h0 : ∀ p ∈ (⊤ : Subgroup (FreeGroup (Fin 6))).lowerCentralSeries 1, cls p = 0 := by
    intro p hp
    have h : p ∈ weight.ker := Abelianization.commutator_subset_ker weight hp
    simp [cls, MonoidHom.mem_ker.1 h]
  refine (Subgroup.commutator_le (H₃ := readOff.ker)).2 (fun p hp q _ => ?_) hx
  obtain ⟨c, hc⟩ := exists_readOff p
  obtain ⟨d, hd⟩ := exists_readOff q
  rw [MonoidHom.mem_ker, map_commutatorElement, hc, hd, corner_commutator, h0 p hp]
  simp [corner_zero]

/-- **No other value**: if commutators express the displacement of `b₁` modulo the second term and
their classes sum to the contraction of a multiple of `a₁ ∧ a₂ ∧ a₃`, the multiple is that one. -/
theorem eq_one_of_displacement {n : ℕ} {y z : Fin n → FreeGroup (Fin 6)} {k : ℤ}
    (h : theta (FreeGroup.of 3) * (FreeGroup.of 3)⁻¹ *
        ((List.ofFn fun i => ⁅y i, z i⁆).prod)⁻¹ ∈
      (⊤ : Subgroup (FreeGroup (Fin 6))).lowerCentralSeries 2)
    (hs : ∑ i, ExteriorAlgebra.ι ℤ (cls (y i)) * ExteriorAlgebra.ι ℤ (cls (z i)) =
      CliffordAlgebra.contractLeft (form.flip (cls (FreeGroup.of 3)))
        ((k • wedge : ⋀[ℤ]^3 (Fin 6 → ℤ)) : ExteriorAlgebra ℤ (Fin 6 → ℤ))) : k = 1 := by
  have hprod : ∀ {m : ℕ} (y z : Fin m → FreeGroup (Fin 6)),
      readOff (List.ofFn fun i => ⁅y i, z i⁆).prod =
        corner 0 0 (∑ i, (cls (y i) 1 * cls (z i) 2 - cls (y i) 2 * cls (z i) 1)) := by
    intro m
    induction m with
    | zero => intro y z; simp [corner_zero]
    | succ m ih =>
      intro y z
      obtain ⟨c, hc⟩ := exists_readOff (y 0)
      obtain ⟨d, hd⟩ := exists_readOff (z 0)
      rw [List.ofFn_succ, List.prod_cons, map_mul, ih, map_commutatorElement, hc, hd,
        corner_commutator, corner_mul, Fin.sum_univ_succ]
      congr 1; simp
  have h1 := readOff_eq_one h
  rw [map_mul, map_inv, mul_inv_eq_one, hprod] at h1
  have e : readOff (theta (FreeGroup.of 3) * (FreeGroup.of 3)⁻¹) = corner 0 0 1 := by
    simp [theta, shift, readOff, map_commutatorElement, corner_commutator]
  rw [e] at h1
  have h2 := congrArg (fun g : GL (Fin 3) ℤ => (g : Matrix (Fin 3) (Fin 3) ℤ) 0 2) h1
  simp only [corner, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
  set D : ExteriorAlgebra ℤ (Fin 6 → ℤ) →ₗ[ℤ] ExteriorAlgebra ℤ (Fin 6 → ℤ) :=
    (CliffordAlgebra.contractLeft (LinearMap.proj 2)).comp
      (CliffordAlgebra.contractLeft (LinearMap.proj 1)) with hD
  have hf : ∀ u v : Fin 6 → ℤ, D (ExteriorAlgebra.ι ℤ u * ExteriorAlgebra.ι ℤ v) =
      algebraMap ℤ _ (u 1 * v 2 - u 2 * v 1) := fun u v => by
    rw [hD, LinearMap.comp_apply, CliffordAlgebra.contractLeft_ι_mul,
      CliffordAlgebra.contractLeft_ι, ← Algebra.commutes, ← Algebra.smul_def, map_sub, map_smul,
      map_smul, CliffordAlgebra.contractLeft_ι, CliffordAlgebra.contractLeft_ι, map_sub, map_mul,
      map_mul, Algebra.smul_def, Algebra.smul_def]
    simp only [LinearMap.proj_apply, ← map_mul, mul_comm]
  have hw : (wedge : ExteriorAlgebra ℤ (Fin 6 → ℤ)) = ExteriorAlgebra.ι ℤ (Pi.single 0 1) *
      (ExteriorAlgebra.ι ℤ (Pi.single 1 1) * ExteriorAlgebra.ι ℤ (Pi.single 2 1)) := by
    simp [wedge, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  have hv : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 →
      form.flip (cls (FreeGroup.of 3)) (Pi.single i 1) = if i = 0 then 1 else 0 := fun i hi => by
    rcases hi with rfl | rfl | rfl <;> simp [form, cls_of]
  have h3 := congrArg D hs
  rw [map_sum, Submodule.coe_smul, map_smul, map_smul, hw, CliffordAlgebra.contractLeft_ι_mul,
    CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι, hv 0 (by simp),
    hv 1 (by simp), hv 2 (by simp)] at h3
  simp only [hf, Fin.reduceEq, if_true, if_false, map_zero, map_one, mul_zero, zero_mul, one_mul,
    sub_zero, ← map_sum, Algebra.smul_def, ← map_mul] at h3
  have h4 := (ExteriorAlgebra.algebraMap_leftInverse (R := ℤ) (Fin 6 → ℤ)).injective h3
  rw [← h2] at h4
  simpa using h4.symm

end JohnsonExample
