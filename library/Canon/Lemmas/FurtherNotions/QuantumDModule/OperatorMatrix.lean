/-
Matrices of operators on an algebra.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.CanonicalMatrix

/-!
# Matrices of operators on an algebra

For an algebra `N` and a finite-dimensional space `E` the linear maps `N → E ⊗ N` are the elements
of `E ⊗ End N` (`exists_valueAt_eq`).  A matrix over `N` acts by left multiplication (`leftMul`),
and a matrix of operators whose values are multiplicative moves past it (`secondLeg_mul_leftMul`).
-/

open TensorProduct Hopf Hopf.RibbonCompletion

noncomputable section

namespace FurtherNotions.QuantumDModule

variable {k E F N : Type*} [Field k] [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
  [Ring N] [Algebra k N]

variable (k E N) in
/-- Left multiplication of an algebra on itself, on the entries of a matrix. -/
def leftMul : Module.End k E ⊗[k] N →ₐ[k] Module.End k E ⊗[k] Module.End k N :=
  Algebra.TensorProduct.map (AlgHom.id k _) (Algebra.lmul k N)

/-- The value of a tensor of operators on `N` at an element. -/
def valueAt (h : N) : E ⊗[k] Module.End k N →ₗ[k] E ⊗[k] N :=
  (LinearMap.applyₗ h).lTensor _

theorem leftMul_tmul_one (g : Module.End k E) :
    leftMul k E N (g ⊗ₜ[k] 1) = g ⊗ₜ[k] (1 : Module.End k N) := by
  rw [leftMul, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

theorem valueAt_leftMul_mul (h : N) (m : Module.End k E ⊗[k] N)
    (t : Module.End k E ⊗[k] Module.End k N) :
    valueAt h (leftMul k E N m * t) = m * valueAt h t := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | tmul g u =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
    | tmul f φ => simp [valueAt, leftMul]

theorem valueAt_mul_leftMul (h u : N) (t : Module.End k E ⊗[k] Module.End k N) :
    valueAt h (t * leftMul k E N (1 ⊗ₜ[k] u)) = valueAt (u * h) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | tmul f φ => simp [valueAt, leftMul]

theorem valueAt_ext [FiniteDimensional k E] {s t : E ⊗[k] Module.End k N}
    (h : ∀ u, valueAt u s = valueAt u t) : s = t :=
  lid_rTensor_ext fun ω => LinearMap.ext fun u => by
    have e := congrArg (fun z => TensorProduct.lid k N (ω.rTensor N z)) (h u)
    simp only [valueAt, lid_rTensor_lTensor] at e
    exact e

/-- Every linear map from `N` to `E ⊗ N` is a tensor of operators on `N`. -/
theorem exists_valueAt_eq [FiniteDimensional k E] (D : N →ₗ[k] E ⊗[k] N) :
    ∃ t : E ⊗[k] Module.End k N, ∀ h, valueAt h t = D h := by
  let b := Module.finBasis k E
  refine ⟨∑ i, b i ⊗ₜ[k] ((TensorProduct.lid k N).toLinearMap ∘ₗ (b.coord i).rTensor N ∘ₗ D),
    fun h => ?_⟩
  have e : ∀ s : E ⊗[k] N,
      ∑ i, b i ⊗ₜ[k] TensorProduct.lid k N ((b.coord i).rTensor N s) = s := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul v x =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, tmul_smul, smul_tmul',
        ← TensorProduct.sum_tmul, Module.Basis.coord_apply, b.sum_repr]
    | add p q hp hq => simp only [map_add, tmul_add, Finset.sum_add_distrib, hp, hq]
  rw [valueAt, map_sum]
  exact e (D h)

theorem valueAt_rTensor (h : N) (g : E →ₗ[k] F) (t : E ⊗[k] Module.End k N) :
    valueAt h (g.rTensor _ t) = g.rTensor N (valueAt h t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul f φ => rfl

/-- Matrices of operators are intertwined when their values are. -/
theorem intertwines_of_valueAt [FiniteDimensional k E] [FiniteDimensional k F] {f : E →ₗ[k] F}
    {s : Module.End k E ⊗[k] Module.End k N} {t : Module.End k F ⊗[k] Module.End k N}
    (h : ∀ u, (LinearMap.llcomp k E E F f).rTensor N (valueAt u s) =
      (LinearMap.lcomp k F f).rTensor N (valueAt u t)) :
    (LinearMap.llcomp k E E F f).rTensor (Module.End k N) s =
      (LinearMap.lcomp k F f).rTensor (Module.End k N) t :=
  valueAt_ext fun u => by rw [valueAt_rTensor, valueAt_rTensor, h]

theorem valueAt_firstLeg (h : N) (t : Module.End k E ⊗[k] Module.End k N) :
    valueAt h (firstLeg k E F _ t) = firstLeg k E F _ (valueAt h t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul f φ => rw [firstLeg_tmul]; exact (firstLeg_tmul f (φ h)).symm

theorem valueAt_secondLeg (h : N) (t : Module.End k F ⊗[k] Module.End k N) :
    valueAt h (secondLeg k E F _ t) = secondLeg k E F _ (valueAt h t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul f φ => rw [secondLeg_tmul]; exact (secondLeg_tmul f (φ h)).symm

theorem valueAt_secondLeg_mul (h : N) (t : Module.End k F ⊗[k] Module.End k N)
    (f : Module.End k E) (n : N) :
    valueAt h (secondLeg k E F _ t * leftMul k _ N (firstLeg k E F _ (f ⊗ₜ[k] n))) =
      firstLeg k E F _ (f ⊗ₜ[k] 1) * secondLeg k E F _ (valueAt (n * h) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
  | tmul g φ =>
    have e : valueAt (n * h) (g ⊗ₜ[k] φ) = g ⊗ₜ[k] φ (n * h) := rfl
    rw [firstLeg_tmul, secondLeg_tmul, firstLeg_tmul, e, secondLeg_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, leftMul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.tmul_mul_tmul]
    exact congrArg (· ⊗ₜ[k] φ (n * h)) (TensorProduct.ext' fun _ _ => rfl)

/-- A matrix of operators on `N` with multiplicative values, past a left multiplication. -/
theorem secondLeg_mul_leftMul [FiniteDimensional k E] [FiniteDimensional k F]
    {T : Module.End k F ⊗[k] Module.End k N} {D : N →ₐ[k] Module.End k F ⊗[k] N}
    (hT : ∀ h, valueAt h T = D h)
    {I : Module.End k E ⊗[k] N →ₐ[k] Module.End k (E ⊗[k] F) ⊗[k] N}
    (hI : ∀ f n, I (f ⊗ₜ[k] n) = firstLeg k E F N (f ⊗ₜ[k] 1) * secondLeg k E F N (D n))
    (t : Module.End k E ⊗[k] N) :
    secondLeg k E F _ T * leftMul k _ _ (firstLeg k E F _ t) =
      leftMul k _ _ (I t) * secondLeg k E F _ T := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
  | tmul f n =>
    refine valueAt_ext fun h => ?_
    rw [valueAt_secondLeg_mul, valueAt_leftMul_mul, valueAt_secondLeg, hT, hT, hI, map_mul, map_mul,
      mul_assoc]

/-- Left multiplication commutes with isomorphisms of the matrix space. -/
theorem conjLeg_leftMul (e : E ≃ₗ[k] F) (t : Module.End k E ⊗[k] N) :
    conjLeg (Module.End k N) e (leftMul k E N t) = leftMul k F N (conjLeg N e t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f u => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The same with the two factors exchanged. -/
theorem firstLeg_mul_leftMul [FiniteDimensional k E] [FiniteDimensional k F]
    {T : Module.End k E ⊗[k] Module.End k N} {D : N →ₐ[k] Module.End k E ⊗[k] N}
    (hT : ∀ h, valueAt h T = D h)
    {I : Module.End k F ⊗[k] N →ₐ[k] Module.End k (F ⊗[k] E) ⊗[k] N}
    (hI : ∀ f n, I (f ⊗ₜ[k] n) = firstLeg k F E N (f ⊗ₜ[k] 1) * secondLeg k F E N (D n))
    (t : Module.End k F ⊗[k] N) :
    firstLeg k E F _ T * leftMul k _ _ (secondLeg k E F _ t) =
      leftMul k _ _ (conjLeg N (TensorProduct.comm k F E) (I t)) * firstLeg k E F _ T := by
  have h := congrArg (conjLeg (Module.End k N) (TensorProduct.comm k F E))
    (secondLeg_mul_leftMul hT hI t)
  rw [map_mul, map_mul, conjLeg_leftMul, conjLeg_leftMul, conjLeg_comm_firstLeg,
    conjLeg_comm_secondLeg] at h
  exact h

/-- The product of two matrices of operators with multiplicative values. -/
theorem firstLeg_mul_secondLeg [FiniteDimensional k E] [FiniteDimensional k F]
    {T : Module.End k E ⊗[k] Module.End k N} {D : N →ₐ[k] Module.End k E ⊗[k] N}
    (hT : ∀ h, valueAt h T = D h)
    {I : Module.End k F ⊗[k] N →ₐ[k] Module.End k (F ⊗[k] E) ⊗[k] N}
    (hI : ∀ f n, I (f ⊗ₜ[k] n) = firstLeg k F E N (f ⊗ₜ[k] 1) * secondLeg k F E N (D n))
    (S : Module.End k F ⊗[k] Module.End k N) (h : N) :
    valueAt h (firstLeg k E F _ T * secondLeg k E F _ S) =
      conjLeg N (TensorProduct.comm k F E) (I (valueAt h S)) := by
  induction S using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | tmul g φ =>
    have e : valueAt h (g ⊗ₜ[k] φ) = g ⊗ₜ[k] φ h := rfl
    rw [e, hI, map_mul (conjLeg N _), conjLeg_comm_firstLeg, conjLeg_comm_secondLeg, ← hT]
    generalize T = T
    induction T using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
    | tmul f ψ =>
      have e : valueAt (φ h) (f ⊗ₜ[k] ψ) = f ⊗ₜ[k] ψ (φ h) := rfl
      rw [e, firstLeg_tmul, secondLeg_tmul, secondLeg_tmul, firstLeg_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact congrArg (· ⊗ₜ[k] ψ (φ h)) (TensorProduct.ext' fun _ _ => rfl)

end FurtherNotions.QuantumDModule

end
