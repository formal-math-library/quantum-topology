import Canon.Lemmas.FurtherTheory.EquivariantResolution.Derivative
import Canon.Lemmas.FurtherTheory.EquivariantResolution.Generators

/-!
# The contraction of the Chevalley–Eilenberg resolution

The resolution `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ` has a linear operator whose commutator with the differential
multiplies each product of root vectors by its height.  So the resolution is contractible onto the
trivial module.
-/

noncomputable section

open MatrixFactorization

namespace FurtherTheory.EquivariantResolution

variable {n ℓ : ℕ}

/-! ### Operators on forms -/

theorem int_ext {Z V : Type*} [AddCommGroup V] [Module ℂ V] (a b : Root n ℓ)
    (m : Finset (Root n ℓ) → Z → V) :
    Forms.int a (Forms.ext b m) = (if b = a then m else 0) - Forms.ext b (Forms.int a m) := by
  have h := Forms.int_mul (LinearMap.lsmul ℂ V) LinearMap.id a
    (Forms.single ({b} : Finset (Root n ℓ)) fun _ : Z => (1 : ℂ)) m
  have hs : Forms.totalSign LinearMap.id
      (Forms.single ({b} : Finset (Root n ℓ)) fun _ : Z => (1 : ℂ)) =
      -Forms.single {b} fun _ => (1 : ℂ) := by
    rw [Forms.totalSign_single]
    funext T z
    by_cases h : T = {b} <;> simp [Forms.single, h]
  rw [hs, Forms.neg_mul, Forms.int_single] at h
  refine h.trans ?_
  rw [sub_eq_add_neg]
  refine congrArg₂ (· + ·) ?_ rfl
  by_cases hab : b = a
  · subst hab
    rw [if_pos (Finset.mem_singleton_self b), if_pos rfl, Finset.erase_singleton,
      Forms.single_empty_mul]
    funext T z
    simp
  · rw [if_neg (by simpa using Ne.symm hab), if_neg hab, Forms.zero_mul]

/-- An operator on coefficients, on `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ`. -/
abbrev coeffMap (L : Env n ℓ →ₗ[ℂ] Env n ℓ) : Module.End ℂ (Chains n ℓ) :=
  L.compLeft (Finset (Root n ℓ))

/-- The exterior product with a root vector. -/
def extChain (a : Root n ℓ) : Module.End ℂ (Chains n ℓ) where
  toFun v T := Forms.ext a (fun T (_ : Unit) => v T) T ()
  map_add' v w := funext fun T => congrFun (congrFun (Forms.ext_add a (fun T _ => v T)
    fun T _ => w T) T) ()
  map_smul' c v := funext fun T => congrFun (congrFun (Forms.ext_smul a c fun T _ => v T) T) ()

/-- The interior product that removes a root vector. -/
def intChain (a : Root n ℓ) : Module.End ℂ (Chains n ℓ) where
  toFun v T := Forms.int a (fun T (_ : Unit) => v T) T ()
  map_add' v w := funext fun T => congrFun (congrFun (Forms.int_add a (fun T _ => v T)
    fun T _ => w T) T) ()
  map_smul' c v := funext fun T => congrFun (congrFun (Forms.int_smul a c fun T _ => v T) T) ()

theorem extChain_coeffMap (a : Root n ℓ) (L : Env n ℓ →ₗ[ℂ] Env n ℓ) (v : Chains n ℓ) :
    extChain a (coeffMap L v) = coeffMap L (extChain a v) :=
  funext fun T => congrFun (congrFun (ext_map L a fun T _ => v T) T) ()

theorem intChain_coeffMap (a : Root n ℓ) (L : Env n ℓ →ₗ[ℂ] Env n ℓ) (v : Chains n ℓ) :
    intChain a (coeffMap L v) = coeffMap L (intChain a v) :=
  funext fun T => congrFun (congrFun (int_map L a fun T _ => v T) T) ()

theorem extChain_extChain (a b : Root n ℓ) (v : Chains n ℓ) :
    extChain a (extChain b v) = -extChain b (extChain a v) :=
  funext fun T => congrFun (congrFun (Forms.ext_ext a b fun T _ => v T) T) ()

theorem intChain_extChain (a b : Root n ℓ) (v : Chains n ℓ) :
    intChain a (extChain b v) = (if b = a then v else 0) - extChain b (intChain a v) := by
  funext T
  refine (congrFun (congrFun (int_ext a b fun T _ => v T) T) ()).trans ?_
  split_ifs <;> rfl

/-! ### The contraction -/

/-- Multiplication of the coefficients with a root vector from the right. -/
abbrev rightRoot (a : Root n ℓ) : Module.End ℂ (Chains n ℓ) :=
  coeffMap (LinearMap.mulRight ℂ (envRoot a))

/-- The differential of `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ`, without the sign of the degree. -/
def boundary (n ℓ : ℕ) : Module.End ℂ (Chains n ℓ) :=
  ∑ a : Root n ℓ, (intChain a * rightRoot a -
    ∑ j : {j : Fin n // a.row < j ∧ j < a.col}, extChain a *
      (intChain ⟨a.copy, j, a.col, j.2.2⟩ * intChain ⟨a.copy, a.row, j, j.2.1⟩))

/-- The contraction, without the sign of the degree. -/
def coneChain (n ℓ : ℕ) : Module.End ℂ (Chains n ℓ) :=
  ∑ a : Root n ℓ, extChain a * coeffMap (coneCoeff a)

theorem intChain_coneChain (a : Root n ℓ) (v : Chains n ℓ) :
    intChain a (coneChain n ℓ v) = coeffMap (coneCoeff a) v - coneChain n ℓ (intChain a v) := by
  simp only [coneChain, LinearMap.sum_apply, Module.End.mul_apply, map_sum, intChain_extChain,
    Finset.sum_sub_distrib, intChain_coeffMap]
  rw [Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ a)]

theorem extChain_coneChain (a : Root n ℓ) (v : Chains n ℓ) :
    extChain a (coneChain n ℓ v) = -coneChain n ℓ (extChain a v) := by
  simp only [coneChain, LinearMap.sum_apply, Module.End.mul_apply, map_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [extChain_extChain, extChain_coeffMap]

theorem coeffMap_coneCoeff_rightRoot (a b : Root n ℓ) (v : Chains n ℓ) :
    coeffMap (coneCoeff b) (rightRoot a v) = rightRoot a (coeffMap (coneCoeff b) v) +
      (if a.copy = b.copy ∧ a.col = b.col then coeffMap (coneEntry b.copy b.row a.row) v else 0) -
        if a.copy = b.copy ∧ a.row = b.row then coeffMap (coneEntry b.copy a.col b.col) v
        else 0 := by
  funext T
  refine (coneMatrix_mul_apply (v T) a b.copy b.row b.col).trans ?_
  split_ifs <;> rfl

/-- The terms by which the coefficients of a product with a root vector differ. -/
def coneShift (a b : Root n ℓ) : Module.End ℂ (Chains n ℓ) :=
  (if a.copy = b.copy ∧ a.col = b.col then coeffMap (coneEntry b.copy b.row a.row) else 0) -
    if a.copy = b.copy ∧ a.row = b.row then coeffMap (coneEntry b.copy a.col b.col) else 0

theorem coneChain_rightRoot (a : Root n ℓ) (v : Chains n ℓ) :
    coneChain n ℓ (rightRoot a v) =
      rightRoot a (coneChain n ℓ v) + ∑ b, extChain b (coneShift a b v) := by
  simp only [coneChain, LinearMap.sum_apply, Module.End.mul_apply, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← extChain_coeffMap, ← map_add, coeffMap_coneCoeff_rightRoot, add_sub_assoc]
  congr 2
  rw [coneShift]
  split_ifs <;> rfl

open EquivariantSplitting in
theorem sum_coneShift (b : Root n ℓ) (v : Chains n ℓ) :
    ∑ a, coneShift a b (intChain a v) = (rootHeight b : ℂ) • intChain b v +
      ∑ j : {j : Fin n // b.row < j ∧ j < b.col},
        (coeffMap (coneEntry b.copy b.row j) (intChain ⟨b.copy, j, b.col, j.2.2⟩ v) -
          coeffMap (coneEntry b.copy j b.col) (intChain ⟨b.copy, b.row, j, j.2.1⟩ v)) := by
  have hd : ∀ (i : Fin n) (w : Chains n ℓ),
      coeffMap (coneEntry b.copy i i) w = -((i : ℕ) : ℂ) • w := fun i w =>
    funext fun T => coneMatrix_diag (w T) b.copy i
  have hz : ∀ {i j : Fin n} (w : Chains n ℓ), j < i → coeffMap (coneEntry b.copy i j) w = 0 :=
    fun w h => funext fun T => coneMatrix_of_lt (w T) b.copy h
  have h₁ := sum_col b (fun a => if a.copy = b.copy ∧ a.col = b.col then
    coeffMap (coneEntry b.copy b.row a.row) (intChain a v) else 0) fun a ha => by
      split_ifs with h
      · exact hz _ (not_le.1 fun h' => ha ⟨h.1, h.2, h'⟩)
      · rfl
  have h₂ := sum_row b (fun a => if a.copy = b.copy ∧ a.row = b.row then
    coeffMap (coneEntry b.copy a.col b.col) (intChain a v) else 0) fun a ha => by
      split_ifs with h
      · exact hz _ (not_le.1 fun h' => ha ⟨h.1, h.2, h'⟩)
      · rfl
  simp only [and_self, if_true, hd] at h₁ h₂
  have h₃ : ∀ a, coneShift a b (intChain a v) =
      (if a.copy = b.copy ∧ a.col = b.col then
        coeffMap (coneEntry b.copy b.row a.row) (intChain a v) else 0) -
      if a.copy = b.copy ∧ a.row = b.row then
        coeffMap (coneEntry b.copy a.col b.col) (intChain a v) else 0 := fun a => by
    rw [coneShift]
    split_ifs <;> rfl
  simp only [h₃, Finset.sum_sub_distrib]
  rw [h₁, h₂, coe_rootHeight]
  module

open EquivariantSplitting in
/-- The commutator of the differential and the contraction. -/
theorem boundary_coneChain (v : Chains n ℓ) :
    boundary n ℓ (coneChain n ℓ v) + coneChain n ℓ (boundary n ℓ v) =
      ∑ a : Root n ℓ, rightRoot a (coeffMap (coneCoeff a) v) +
        ∑ a : Root n ℓ, (rootHeight a : ℂ) • extChain a (intChain a v) := by
  have hT : ∀ a : Root n ℓ, intChain a (rightRoot a (coneChain n ℓ v)) +
      coneChain n ℓ (intChain a (rightRoot a v)) =
      rightRoot a (coeffMap (coneCoeff a) v) + ∑ b, extChain b (coneShift a b (intChain a v)) :=
    fun a => by
      rw [intChain_coeffMap, intChain_coneChain, map_sub, intChain_coeffMap, coneChain_rightRoot]
      abel
  have hU : ∀ a b c : Root n ℓ, extChain a (intChain b (intChain c (coneChain n ℓ v))) +
      coneChain n ℓ (extChain a (intChain b (intChain c v))) =
      extChain a (coeffMap (coneCoeff c) (intChain b v) - coeffMap (coneCoeff b) (intChain c v)) :=
    fun a b c => by
      rw [intChain_coneChain, map_sub, intChain_coneChain, intChain_coeffMap, map_sub, map_sub,
        map_sub, extChain_coneChain]
      abel
  have hS : ∑ a : Root n ℓ, ∑ b, extChain b (coneShift a b (intChain a v)) =
      ∑ b : Root n ℓ, ((rootHeight b : ℂ) • extChain b (intChain b v) +
        ∑ j : {j : Fin n // b.row < j ∧ j < b.col}, extChain b
          (coeffMap (coneEntry b.copy b.row j) (intChain ⟨b.copy, j, b.col, j.2.2⟩ v) -
            coeffMap (coneEntry b.copy j b.col) (intChain ⟨b.copy, b.row, j, j.2.1⟩ v))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by
      rw [← map_sum, sum_coneShift, map_add, map_smul, map_sum]
  simp only [boundary, LinearMap.sum_apply, LinearMap.sub_apply, Module.End.mul_apply, map_sum,
    map_sub]
  rw [← Finset.sum_add_distrib]
  simp only [sub_add_sub_comm, ← Finset.sum_add_distrib, hT, hU]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hS, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  abel

/-! ### The differential of the resolution -/

theorem ext_universalForm (a : Root n ℓ) :
    Forms.ext a (universalForm n ℓ) = fun T u => intChain a (universalForm n ℓ T u) := by
  funext T u S
  show _ = Forms.int a (fun T (_ : Unit) => monomial _ T) S ()
  rw [Forms.ext_apply, Forms.int]
  by_cases hS : a ∈ S
  · have h : S ≠ T.erase a := fun e => Finset.notMem_erase a T (e ▸ hS)
    rw [if_pos hS]
    split_ifs <;> simp [universalForm, monomial, h]
  · rw [if_neg hS]
    by_cases h : insert a S = T
    · subst h
      simp [universalForm, monomial, Finset.erase_insert hS]
    · have h' : a ∈ T → S ≠ T.erase a := fun hT e => h (e ▸ Finset.insert_erase hT)
      split_ifs with hT
      · simp [universalForm, monomial, h, Pi.single_eq_of_ne (h' hT)]
      · simp [monomial, h]

theorem int_universalForm (a : Root n ℓ) :
    Forms.int a (universalForm n ℓ) = fun T u => extChain a (universalForm n ℓ T u) := by
  funext T u S
  show _ = Forms.ext a (fun T (_ : Unit) => monomial _ T) S ()
  rw [Forms.ext_apply, Forms.int]
  by_cases hS : a ∈ S
  · rw [if_pos hS]
    by_cases h : S.erase a = T
    · subst h
      simp [universalForm, monomial, Finset.insert_erase hS]
    · have h' : a ∉ T → S ≠ insert a T := fun hT e => h (e ▸ Finset.erase_insert hT)
      split_ifs with hT
      · simp [monomial, h]
      · simp [universalForm, monomial, h, Pi.single_eq_of_ne (h' hT)]
  · have h : S ≠ insert a T := fun e => hS (e ▸ Finset.mem_insert_self a T)
    rw [if_neg hS]
    split_ifs <;> simp [universalForm, monomial, h]

theorem boundary_monomial (T : Finset (Root n ℓ)) :
    boundary n ℓ (monomial T) = ceForm leftRoot (universalForm n ℓ) T () := by
  have h₁ : ∀ a : Root n ℓ, (fun T u => leftRoot a (universalForm n ℓ T u)) =
      fun T u => rightRoot a (universalForm n ℓ T u) := fun a => by
    funext T u S
    by_cases h : S = T
    · subst h; simp [universalForm, monomial]
    · simp [universalForm, monomial, h]
  simp only [ceForm, h₁, ext_map, bracketTerm, int_universalForm, ext_universalForm, boundary]
  simp only [LinearMap.sum_apply, LinearMap.sub_apply, Module.End.mul_apply, Finset.sum_apply,
    Pi.sub_apply, intChain_coeffMap]
  rfl

theorem degreeSign_extChain (a : Root n ℓ) (v : Chains n ℓ) :
    degreeSign (extChain a v) = -extChain a (degreeSign v) :=
  funext fun T => congrFun (congrFun (totalSign_ext LinearMap.id a fun T _ => v T) T) ()

theorem degreeSign_intChain (a : Root n ℓ) (v : Chains n ℓ) :
    degreeSign (intChain a v) = -intChain a (degreeSign v) :=
  funext fun T => congrFun (congrFun (totalSign_int LinearMap.id a fun T _ => v T) T) ()

theorem degreeSign_coeffMap (L : Env n ℓ →ₗ[ℂ] Env n ℓ) (v : Chains n ℓ) :
    degreeSign (coeffMap L v) = coeffMap L (degreeSign v) :=
  funext fun T => (map_smul L _ (v T)).symm

theorem degreeSign_degreeSign (v : Chains n ℓ) : degreeSign (degreeSign v) = v :=
  funext fun T => by simp [degreeSign, smul_smul, ← mul_pow]

theorem degreeSign_boundary (v : Chains n ℓ) :
    degreeSign (boundary n ℓ v) = -boundary n ℓ (degreeSign v) := by
  simp only [boundary, LinearMap.sum_apply, LinearMap.sub_apply, Module.End.mul_apply, map_sum,
    map_sub, degreeSign_extChain, degreeSign_intChain, degreeSign_coeffMap, map_neg, neg_neg,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_neg_distrib]
  abel

theorem degreeSign_coneChain (v : Chains n ℓ) :
    degreeSign (coneChain n ℓ v) = -coneChain n ℓ (degreeSign v) := by
  simp only [coneChain, LinearMap.sum_apply, Module.End.mul_apply, map_sum, degreeSign_extChain,
    degreeSign_coeffMap, Finset.sum_neg_distrib]

theorem boundary_smul (u : Env n ℓ) (v : Chains n ℓ) :
    boundary n ℓ (u • v) = u • boundary n ℓ v := by
  have h : ∀ w : Chains n ℓ, u • w = coeffMap (LinearMap.mulLeft ℂ u) w := fun _ => rfl
  have hr : ∀ (a : Root n ℓ) (w : Chains n ℓ), rightRoot a (coeffMap (LinearMap.mulLeft ℂ u) w) =
      coeffMap (LinearMap.mulLeft ℂ u) (rightRoot a w) := fun a w =>
    funext fun T => mul_assoc u (w T) (envRoot a)
  simp only [boundary, LinearMap.sum_apply, LinearMap.sub_apply, Module.End.mul_apply, h, hr,
    intChain_coeffMap, extChain_coeffMap, map_sum, map_sub]

/-- The differential of the resolution in terms of the operators on chains. -/
theorem ceChain_eq (v : Chains n ℓ) : ceChain v = -boundary n ℓ (degreeSign v) := by
  rw [← sum_smul_monomial v]
  simp only [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [map_smul, ceChain_monomial, degreeSign_smul_monomial, map_smul, boundary_smul,
    boundary_monomial, neg_smul, smul_neg, smul_comm]

end FurtherTheory.EquivariantResolution
