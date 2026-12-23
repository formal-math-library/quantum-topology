import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.Tensor

/-!
# The third order constraint

The function `μ` on the free group with coboundary `u ⊗ v` and the function with values in
`ℤ^(2g)` given by a contraction `ω(q, r) p - ω(p, q) r` of the triple products form a group
extension of `ℤ^(2g)`.  Read on the surface word it gives the second contraction of the tensor of
an automorphism `α` that fixes the word: `-2 k α + 3 (e - α • e)`, `e` the sum of the generators.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.contractSecond_tensor`: that formula.
-/

open Matrix

open scoped commutatorElement

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open _root_.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB)

variable {g : ℕ}

/-- The contraction `p, q ↦ ω(v, e q)` of the second index of a matrix. -/
def contractVec : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ →ₗ[ℤ] Vec g →ₗ[ℤ] Vec g :=
  LinearMap.mk₂ ℤ (fun A v => A *ᵥ fun q => omega v (Pi.single q 1))
    (fun A B v => by simp [Matrix.add_mulVec])
    (fun c A v => Matrix.smul_mulVec ..)
    (fun A u v => by rw [← Matrix.mulVec_add]; congr 1; funext q; simp)
    (fun c A v => by
      rw [← Matrix.mulVec_smul]; congr 1; funext q
      rw [map_smul, LinearMap.smul_apply]; rfl)

/-- The contraction of a tensor of vectors. -/
theorem contractVec_vecMulVec (u v w : Vec g) :
    contractVec (vecMulVec u v) w = omega w v • u := by
  have h : ∑ q, v q * omega w (Pi.single q 1) = omega w v := by
    conv_rhs => rw [pi_eq_sum_univ' v, map_sum]
    simp only [map_smul, smul_eq_mul]
  ext p
  simp only [contractVec, LinearMap.mk₂_apply, Matrix.mulVec, dotProduct, vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, ← h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- The contraction of the product of a vector and a matrix. -/
def leftMul : Vec g →ₗ[ℤ] Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ →ₗ[ℤ] Vec g :=
  LinearMap.mk₂ ℤ (fun u B => contractForm B • u - contractVec Bᵀ u)
    (fun u u' B => by simp; abel)
    (fun c u B => by rw [map_smul, smul_sub, smul_comm c])
    (fun u B B' => by simp [add_smul]; abel)
    (fun c u B => by
      rw [Matrix.transpose_smul, map_smul, map_smul, LinearMap.smul_apply, smul_sub, smul_assoc])

/-- The contraction of the product of a matrix and a vector. -/
def rightMul : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ →ₗ[ℤ] Vec g →ₗ[ℤ] Vec g :=
  LinearMap.mk₂ ℤ (fun A v => -contractVec A v - contractForm A • v)
    (fun A A' v => by simp [add_smul]; abel)
    (fun c A v => by
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_sub, smul_neg, smul_assoc])
    (fun A v v' => by simp; abel)
    (fun c A v => by rw [map_smul, smul_sub, smul_neg, smul_comm c])

/-- The two contractions agree on products of three vectors. -/
theorem rightMul_vecMulVec (u v w : Vec g) :
    rightMul (vecMulVec u v) w = leftMul u (vecMulVec v w) := by
  simp only [rightMul, leftMul, LinearMap.mk₂_apply, Matrix.transpose_vecMulVec,
    contractVec_vecMulVec, contractForm_vecMulVec, omega_swap v w, neg_smul]
  abel

variable (g) in
/-- The truncated contracted Magnus group. -/
@[ext]
structure ThirdOrderGroup where
  /-- The class. -/
  first : Vec g
  /-- The second order part. -/
  second : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ
  /-- The contracted third order part. -/
  third : Vec g

namespace ThirdOrderGroup

instance : Mul (ThirdOrderGroup g) :=
  ⟨fun p q => ⟨p.first + q.first, p.second + q.second + vecMulVec p.first q.first,
    p.third + q.third + leftMul p.first q.second + rightMul p.second q.first⟩⟩

instance : One (ThirdOrderGroup g) := ⟨⟨0, 0, 0⟩⟩

instance : Inv (ThirdOrderGroup g) :=
  ⟨fun p => ⟨-p.first, -p.second + vecMulVec p.first p.first,
    -p.third + leftMul p.first p.second + rightMul p.second p.first -
      rightMul (vecMulVec p.first p.first) p.first⟩⟩

/-- The class of a product. -/
@[simp] theorem mul_first (p q : ThirdOrderGroup g) : (p * q).first = p.first + q.first := rfl

/-- The second order part of a product. -/
@[simp] theorem mul_second (p q : ThirdOrderGroup g) :
    (p * q).second = p.second + q.second + vecMulVec p.first q.first := rfl

/-- The third order part of a product. -/
@[simp] theorem mul_third (p q : ThirdOrderGroup g) : (p * q).third =
    p.third + q.third + leftMul p.first q.second + rightMul p.second q.first := rfl

/-- The class of the unit. -/
@[simp] theorem one_first : (1 : ThirdOrderGroup g).first = 0 := rfl

/-- The second order part of the unit. -/
@[simp] theorem one_second : (1 : ThirdOrderGroup g).second = 0 := rfl

/-- The third order part of the unit. -/
@[simp] theorem one_third : (1 : ThirdOrderGroup g).third = 0 := rfl

/-- The class of an inverse. -/
@[simp] theorem inv_first (p : ThirdOrderGroup g) : p⁻¹.first = -p.first := rfl

/-- The second order part of an inverse. -/
@[simp] theorem inv_second (p : ThirdOrderGroup g) :
    p⁻¹.second = -p.second + vecMulVec p.first p.first := rfl

/-- The third order part of an inverse. -/
@[simp] theorem inv_third (p : ThirdOrderGroup g) : p⁻¹.third =
    -p.third + leftMul p.first p.second + rightMul p.second p.first -
      rightMul (vecMulVec p.first p.first) p.first := rfl

instance : Group (ThirdOrderGroup g) where
  mul_assoc p q r := by
    refine ThirdOrderGroup.ext (by simp [add_assoc]) ?_ ?_
    · simp only [mul_second, mul_first, add_vecMulVec, vecMulVec_add]; abel
    · simp only [mul_third, mul_second, mul_first, map_add, LinearMap.add_apply,
        rightMul_vecMulVec]
      abel
  one_mul p := by ext1 <;> simp
  mul_one p := by ext1 <;> simp
  inv_mul_cancel p := by
    refine ThirdOrderGroup.ext (by simp) ?_ ?_
    · simp only [mul_second, inv_second, inv_first, neg_vecMulVec, one_second]; abel
    · simp only [mul_third, inv_third, inv_second, inv_first, map_add, map_neg,
        LinearMap.add_apply, LinearMap.neg_apply, one_third]
      abel

/-- The third order part of a commutator. -/
theorem commutator_third (p q : ThirdOrderGroup g) : (⁅p, q⁆ : ThirdOrderGroup g).third =
    leftMul p.first q.second + rightMul p.second q.first - leftMul q.first p.second -
      rightMul q.second p.first -
      rightMul (vecMulVec p.first q.first - vecMulVec q.first p.first) (p.first + q.first) := by
  have h : p * q = ⁅p, q⁆ * (q * p) := by
    simp [commutatorElement_def, mul_assoc]
  set c := (⁅p, q⁆ : ThirdOrderGroup g) with hc
  have h1 := congrArg first h
  simp only [mul_first] at h1
  have hu : c.first = 0 := by linear_combination (norm := abel) -h1
  have h2 := congrArg second h
  simp only [mul_second, mul_first, hu, zero_vecMulVec, add_zero] at h2
  have hA : c.second = vecMulVec p.first q.first - vecMulVec q.first p.first := by
    linear_combination (norm := abel) -h2
  have h3 := congrArg third h
  simp only [mul_third, mul_second, mul_first, hu, map_zero, LinearMap.zero_apply, add_zero,
    hA] at h3
  rw [add_comm p.first q.first]
  linear_combination (norm := abel) -h3

/-- The third order part of a product of commutators. -/
theorem prod_commutator_third {n : ℕ} (y z : Fin n → ThirdOrderGroup g) :
    (List.ofFn fun i => ⁅y i, z i⁆).prod.third = ∑ i, (⁅y i, z i⁆ : ThirdOrderGroup g).third ∧
      (List.ofFn fun i => ⁅y i, z i⁆).prod.first = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i => y i.succ) (fun i => z i.succ)
    have hu : (⁅y 0, z 0⁆ : ThirdOrderGroup g).first = 0 := by simp [commutatorElement_def]
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    simp [ih1, ih2, hu]

end ThirdOrderGroup

open ThirdOrderGroup

/-- The lift of a word. -/
def thirdLift : FreeGroup (Fin g ⊕ Fin g) →* ThirdOrderGroup g :=
  FreeGroup.lift fun a => ⟨Pi.single a 1, 0, 0⟩

/-- The lift lies over the class. -/
@[simp] theorem thirdLift_first (x : FreeGroup (Fin g ⊕ Fin g)) : (thirdLift x).first = cl x := by
  induction x using FreeGroup.induction_on with
  | C1 => simp
  | of a => simp [thirdLift]
  | inv_of a h => rw [map_inv, inv_first, h, cl_inv]
  | mul x y hx hy => rw [map_mul, mul_first, hx, hy, cl_mul]

/-- The antisymmetric part of the second order lift. -/
theorem thirdLift_second (x : FreeGroup (Fin g ⊕ Fin g)) :
    (thirdLift x).second - (thirdLift x).secondᵀ = secondFun x := by
  induction x using FreeGroup.induction_on with
  | C1 => simp [secondFun]
  | of a => simp [thirdLift, secondFun]
  | inv_of a _ =>
    have h : wedgeTensor (cl (FreeGroup.of a)) (cl (FreeGroup.of a)) = 0 := by
      ext p q; simp
    have h0 : secondFun (FreeGroup.of a) = 0 := quadraticLift_of _ _ a
    have h1 := secondFun_mul (FreeGroup.of a) (FreeGroup.of a)⁻¹
    rw [mul_inv_cancel, h0, cl_inv, map_neg, h, neg_zero, add_zero, zero_add,
      show secondFun (1 : FreeGroup (Fin g ⊕ Fin g)) = 0 from quadraticLift_one _ _] at h1
    rw [← h1]
    simp [thirdLift]
  | mul x y hx hy =>
    rw [map_mul, mul_second, secondFun_mul, ← hx, ← hy, thirdLift_first, thirdLift_first,
      Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_vecMulVec]
    change _ = _ + (vecMulVec (cl x) (cl y) - vecMulVec (cl y) (cl x))
    abel

/-- The contraction of the second order lift is the function of the form. -/
theorem contractForm_second (x : FreeGroup (Fin g ⊕ Fin g)) :
    contractForm (thirdLift x).second = formFun x := by
  induction x using FreeGroup.induction_on with
  | C1 => simp [formFun]
  | of a => simp [thirdLift, formFun]
  | inv_of a _ => simp [thirdLift, formFun, quadraticLift_inv, contractForm_vecMulVec]
  | mul x y hx hy =>
    rw [map_mul, mul_second, map_add, map_add, hx, hy, contractForm_vecMulVec, formFun_mul,
      thirdLift_first, thirdLift_first]

/-- The third order part of a commutator of two words of intersection number `1`. -/
theorem third_commutator (x y : FreeGroup (Fin g ⊕ Fin g)) (h : omega (cl x) (cl y) = 1) :
    (thirdLift ⁅x, y⁆).third =
      (2 : ℤ) • (formFun y • cl x - formFun x • cl y) + contractVec (secondFun y) (cl x) -
        contractVec (secondFun x) (cl y) + (3 : ℤ) • (cl x + cl y) := by
  rw [map_commutatorElement, commutator_third, ← thirdLift_second x, ← thirdLift_second y]
  simp only [thirdLift_first, leftMul, rightMul, LinearMap.mk₂_apply, contractForm_second,
    map_sub, LinearMap.sub_apply, map_add, contractVec_vecMulVec, contractForm_vecMulVec,
    omega_self, h, omega_swap (cl x) (cl y)]
  module

/-- The sum of the generators. -/
def generatorSum (g : ℕ) : Vec g := fun _ => 1

/-- The contraction of the last two indices. -/
def contractSecond (T : Tens g) : Vec g :=
  fun p => ∑ q, ∑ r, omegaMatrix g q r * T r p q

/-- The second contraction on the images of the generators. -/
theorem contractSecond_eq_sum (α : wordStabilizer g) : contractSecond (tensor (α : Aut g)) =
    ∑ i : Fin g, (contractVec (secondFun ((α : Aut g) (genB i))) (cl ((α : Aut g) (genA i))) -
      contractVec (secondFun ((α : Aut g) (genA i))) (cl ((α : Aut g) (genB i)))) := by
  have hr : ∀ a, secondFun ((α : Aut g) (FreeGroup.of a)) =
      -pairing (tensor (α : Aut g)) (cl ((α : Aut g) (FreeGroup.of a))) := by
    intro a
    have h0 : secondFun (FreeGroup.of a) = 0 := quadraticLift_of _ _ a
    rw [pairing_tensor, displacement, MulAut.inv_apply_self, h0]
    simp
  have hexp : ∀ (q : Fin g ⊕ Fin g), (Pi.single q 1 : Vec g) =
      ∑ i : Fin g, (omega (Pi.single q 1) (cl ((α : Aut g) (genB i))) • cl ((α : Aut g) (genA i)) -
        omega (Pi.single q 1) (cl ((α : Aut g) (genA i))) • cl ((α : Aut g) (genB i))) := by
    intro q
    simp only [cl_apply, ← omega_mulVec α⁻¹ (Pi.single q 1) (classMatrix (α : Aut g) *ᵥ cl _),
      Matrix.mulVec_mulVec, ← classMatrix_mul, Subgroup.coe_inv, inv_mul_cancel, classMatrix_one,
      Matrix.one_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub, ← Matrix.mulVec_sum]
    have key : ∀ w : Vec g, ∑ i : Fin g, (omega w (cl (genB i)) • cl (genA i) -
        omega w (cl (genA i)) • cl (genB i)) = w := by
      intro w
      funext a
      rcases a with j | j <;> simp [genA, genB, Pi.single_apply]
    rw [key, Matrix.mulVec_mulVec, ← classMatrix_mul, mul_inv_cancel, classMatrix_one,
      Matrix.one_mulVec]
  have hΩ : ∀ q r : Fin g ⊕ Fin g, omegaMatrix g q r = ∑ i : Fin g,
      (omega (Pi.single r 1) (cl ((α : Aut g) (genA i))) *
          omega (cl ((α : Aut g) (genB i))) (Pi.single q 1) -
        omega (Pi.single r 1) (cl ((α : Aut g) (genB i))) *
          omega (cl ((α : Aut g) (genA i))) (Pi.single q 1)) := by
    intro q r
    have h := congrArg (fun v => omega v (Pi.single q 1)) (hexp r)
    simp only [map_sum, map_sub, map_smul, LinearMap.sum_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul] at h
    rw [omega_swap (Pi.single q 1), Finset.sum_sub_distrib] at h
    rw [Finset.sum_sub_distrib, show omegaMatrix g q r = omega (Pi.single q 1) (Pi.single r 1) by
      simp [omega_eq_dotProduct]]
    linear_combination -h
  funext p
  simp only [contractSecond, hr, genA, genB, map_neg, LinearMap.neg_apply, Finset.sum_apply,
    Pi.sub_apply, Pi.neg_apply, contractVec, LinearMap.mk₂_apply, Matrix.mulVec, dotProduct,
    pairing, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, hΩ]
  conv_rhs => arg 2; ext i; rw [sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (t := (Finset.univ : Finset (Fin g ⊕ Fin g))) (s := (Finset.univ : Finset (Fin g)))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- **The second contraction of the tensor.** -/
theorem contractSecond_tensor (α : wordStabilizer g) : contractSecond (tensor (α : Aut g)) =
    (-2 : ℤ) • crossed (α : Aut g) +
      (3 : ℤ) • (generatorSum g - classMatrix (α : Aut g) *ᵥ generatorSum g) := by
  have hfix : (α : Aut g) (Surface.surfaceRelator g) = Surface.surfaceRelator g := α.2
  have h := congrArg (fun x => (thirdLift x).third) hfix
  simp only [Surface.surfaceRelator, ← commutatorElement_def, map_list_prod, List.map_ofFn,
    Function.comp_def, map_commutatorElement, (prod_commutator_third _ _).1] at h
  simp only [← map_commutatorElement thirdLift] at h
  have hω : ∀ (β : wordStabilizer g) i,
      omega (cl ((β : Aut g) (genA i))) (cl ((β : Aut g) (genB i))) = 1 := fun β i => by
    rw [cl_apply, cl_apply, omega_mulVec]
    simp [genA, genB]
  have h1 := fun i : Fin g => third_commutator (genA i) (genB i) (by simp [genA, genB] : omega (cl (genA i)) (cl (genB i)) = (1 : ℤ))
  rw [Finset.sum_congr rfl fun i _ => h1 i,
    Finset.sum_congr rfl fun i _ => third_commutator _ _ (hω α i)] at h
  have hk : ∀ a, formFun ((α : Aut g) (FreeGroup.of a)) =
      omega (crossed (α : Aut g)) (cl ((α : Aut g) (FreeGroup.of a))) := fun a => by
    rw [omega_crossed, MulAut.inv_apply_self, show formFun (FreeGroup.of a) = 0 from
      quadraticLift_of _ _ a, sub_zero]
  have key : ∑ i : Fin g, (formFun ((α : Aut g) (genB i)) • cl ((α : Aut g) (genA i)) -
      formFun ((α : Aut g) (genA i)) • cl ((α : Aut g) (genB i))) = crossed (α : Aut g) := by
    refine eq_of_omega_eq fun q => ?_
    obtain ⟨w, hw⟩ : ∃ w, classMatrix (α : Aut g) *ᵥ w = crossed (α : Aut g) :=
      ⟨classMatrix (α : Aut g)⁻¹ *ᵥ crossed (α : Aut g), by
        rw [Matrix.mulVec_mulVec, ← classMatrix_mul, mul_inv_cancel, classMatrix_one,
          Matrix.one_mulVec]⟩
    simp only [hk, ← hw, cl_apply, omega_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub,
      ← Matrix.mulVec_sum]
    congr 3
    funext a
    rcases a with j | j <;> simp [genA, genB, Pi.single_apply]
  have hsum : ∑ i : Fin g, (cl (genA i) + cl (genB i)) = generatorSum g := by
    funext a
    rcases a with j | j <;> simp [genA, genB, generatorSum, Pi.single_apply]
  have hsum' : ∑ i : Fin g, (cl ((α : Aut g) (genA i)) + cl ((α : Aut g) (genB i))) =
      classMatrix (α : Aut g) *ᵥ generatorSum g := by
    rw [← hsum, Matrix.mulVec_sum]
    simp [cl_apply, Matrix.mulVec_add]
  have hz : ∀ i, formFun (genA (g := g) i) = 0 ∧ formFun (genB (g := g) i) = 0 ∧
      secondFun (genA (g := g) i) = 0 ∧ secondFun (genB (g := g) i) = 0 :=
    fun i => ⟨quadraticLift_of _ _ _, quadraticLift_of _ _ _, quadraticLift_of _ _ _,
      quadraticLift_of _ _ _⟩
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum] at h key hsum hsum'
  simp only [hz, zero_smul, Finset.sum_const_zero, sub_self, smul_zero, map_zero,
    LinearMap.zero_apply, zero_add, hsum] at h
  rw [contractSecond_eq_sum, Finset.sum_sub_distrib, smul_sub, ← hsum', ← key]
  linear_combination (norm := module) h

end FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
