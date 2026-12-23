import Canon.Lemmas.FurtherTheory.EquivariantResolution.Extension
import Canon.Lemmas.FurtherTheory.EquivariantSplitting.ConeField

/-!
# The height of elements of the enveloping algebra

Conjugation by a diagonal matrix multiplies each root vector by a power of a parameter.  Its
derivative on `U(𝔫^ℓ)` is written as a sum `∑ c_a(u) x_a` over the roots.

## Main definitions

* `FurtherTheory.EquivariantResolution.coneEntry`: the operators `c_a`, as entries of a matrix.
-/

noncomputable section

open MatrixFactorization

namespace FurtherTheory.EquivariantResolution

variable {n ℓ : ℕ}

/-- Multiplication by one family from the right, minus multiplication by another from the left, is a
right action. -/
theorem isRootFamily_op {A : Type*} [Ring A] [Algebra ℂ A] {x e : Root n ℓ → A}
    (hx : IsRootFamily x) (he : IsRootFamily e) : IsRootFamily fun a =>
      MulOpposite.op (LinearMap.mulRight ℂ (x a) - LinearMap.mulLeft ℂ (e a)) := fun a b => by
  refine MulOpposite.unop_injective (LinearMap.ext fun f => ?_)
  have h : ∀ c d : Root n ℓ, (MulOpposite.unop (if h : c.Composes d then
      MulOpposite.op (LinearMap.mulRight ℂ (x (c.comp d h)) - LinearMap.mulLeft ℂ (e (c.comp d h)))
      else 0)) f = f * (if h : c.Composes d then x (c.comp d h) else 0) -
        (if h : c.Composes d then e (c.comp d h) else 0) * f := fun c d => by
    split_ifs <;> simp
  have h₁ := congrArg (f * ·) (hx a b)
  have h₂ := congrArg (· * f) (he a b)
  simp only [mul_sub, sub_mul] at h₁ h₂
  beta_reduce
  rw [MulOpposite.unop_sub, MulOpposite.unop_sub, LinearMap.sub_apply, LinearMap.sub_apply, h, h,
    MulOpposite.unop_mul, MulOpposite.unop_mul, Module.End.mul_apply, Module.End.mul_apply]
  simp only [MulOpposite.unop_op, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, sub_mul, mul_sub, mul_assoc] at h₁ h₂ ⊢
  linear_combination (norm := abel) h₁ - h₂

/-- The matrices with entries in the enveloping algebra, one for each copy. -/
abbrev EnvMatrix (n ℓ : ℕ) : Type :=
  Fin ℓ → Matrix (Fin n) (Fin n) (Env n ℓ)

/-- A root vector, as a matrix with entries in the enveloping algebra. -/
def rootUnit (a : Root n ℓ) : EnvMatrix n ℓ :=
  fun k => ((rootVector a).1 k).map (algebraMap ℂ (Env n ℓ))

theorem isRootFamily_rootUnit : IsRootFamily (rootUnit (n := n) (ℓ := ℓ)) := by
  have h : IsRootFamily fun a : Root n ℓ => (rootVector a).1 := fun a b => by
    rw [rootVector_mul, rootVector_mul]
  exact h.map (RingHom.pi fun k => (algebraMap ℂ (Env n ℓ)).mapMatrix.comp (Pi.evalRingHom _ k))

/-- The scalar matrices. -/
def scalarEnv (n ℓ : ℕ) : Env n ℓ →+* EnvMatrix n ℓ :=
  RingHom.pi fun _ => Matrix.scalar (Fin n)

/-- A root vector of the enveloping algebra, as a scalar matrix, plus its matrix. -/
def rootShift (a : Root n ℓ) : EnvMatrix n ℓ :=
  scalarEnv n ℓ (envRoot a) + rootUnit a

theorem scalarEnv_mul_rootUnit (u : Env n ℓ) (b : Root n ℓ) :
    scalarEnv n ℓ u * rootUnit b = rootUnit b * scalarEnv n ℓ u := by
  funext k
  ext i j
  simp [scalarEnv, rootUnit, Algebra.commutes]

theorem isRootFamily_rootShift : IsRootFamily (rootShift (n := n) (ℓ := ℓ)) := fun a b => by
  have h₁ := (isRootFamily_envRoot (n := n) (ℓ := ℓ)).map (scalarEnv n ℓ) a b
  have h₂ := isRootFamily_rootUnit a b
  have h : ∀ c d : Root n ℓ, (if h : c.Composes d then rootShift (c.comp d h) else 0) =
      (if h : c.Composes d then scalarEnv n ℓ (envRoot (c.comp d h)) else 0) +
        (if h : c.Composes d then rootUnit (c.comp d h) else 0) := fun c d => by
    split_ifs
    · rfl
    · simp
  rw [h, h]
  have h₃ := scalarEnv_mul_rootUnit (envRoot a) b
  have h₄ := scalarEnv_mul_rootUnit (envRoot b) a
  simp only [rootShift, mul_add, add_mul]
  linear_combination (norm := abel) h₁ + h₂ + h₃ - h₄

/-- The matrix of operators on the enveloping algebra whose entries above the diagonal are the
coefficients of the height derivation. -/
def coneMatrix (n ℓ : ℕ) : Env n ℓ →ₗ[ℂ] EnvMatrix n ℓ :=
  LinearMap.applyₗ (fun _ => Matrix.diagonal fun i : Fin n => -((i : ℕ) : Env n ℓ)) ∘ₗ
    (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap ∘ₗ
      (liftRoots _ (isRootFamily_op isRootFamily_rootShift isRootFamily_rootUnit)).toLinearMap

theorem coneMatrix_one : coneMatrix n ℓ 1 =
    fun _ => Matrix.diagonal fun i : Fin n => -((i : ℕ) : Env n ℓ) := by
  simp [coneMatrix]

theorem coneMatrix_mul (u : Env n ℓ) (a : Root n ℓ) : coneMatrix n ℓ (u * envRoot a) =
    coneMatrix n ℓ u * rootShift a - rootUnit a * coneMatrix n ℓ u := by
  simp [coneMatrix]

theorem rootUnit_mul_apply (b : Root n ℓ) (M : EnvMatrix n ℓ) (k : Fin ℓ) (i j : Fin n) :
    (rootUnit b * M) k i j = if b.copy = k ∧ b.row = i then M k b.col j else 0 := by
  show (rootUnit b k * M k) i j = _
  rw [Matrix.mul_apply, Finset.sum_eq_single b.col (fun p _ hp => ?_)
    fun h => absurd (Finset.mem_univ _) h]
  · by_cases hk : b.copy = k
    · subst hk
      by_cases hi : b.row = i <;> simp [rootUnit, rootVector, hi]
    · simp [rootUnit, rootVector, hk, Ne.symm hk]
  · by_cases hk : b.copy = k
    · subst hk
      simp [rootUnit, rootVector, hp.symm]
    · simp [rootUnit, rootVector, Ne.symm hk]

theorem mul_rootUnit_apply (b : Root n ℓ) (M : EnvMatrix n ℓ) (k : Fin ℓ) (i j : Fin n) :
    (M * rootUnit b) k i j = if b.copy = k ∧ b.col = j then M k i b.row else 0 := by
  show (M k * rootUnit b k) i j = _
  rw [Matrix.mul_apply, Finset.sum_eq_single b.row (fun p _ hp => ?_)
    fun h => absurd (Finset.mem_univ _) h]
  · by_cases hk : b.copy = k
    · subst hk
      by_cases hi : b.col = j <;> simp [rootUnit, rootVector, hi]
    · simp [rootUnit, rootVector, hk, Ne.symm hk]
  · by_cases hk : b.copy = k
    · subst hk
      simp [rootUnit, rootVector, hp.symm]
    · simp [rootUnit, rootVector, Ne.symm hk]

theorem coneMatrix_mul_apply (u : Env n ℓ) (a : Root n ℓ) (k : Fin ℓ) (i j : Fin n) :
    coneMatrix n ℓ (u * envRoot a) k i j = coneMatrix n ℓ u k i j * envRoot a +
      (if a.copy = k ∧ a.col = j then coneMatrix n ℓ u k i a.row else 0) -
        if a.copy = k ∧ a.row = i then coneMatrix n ℓ u k a.col j else 0 := by
  rw [coneMatrix_mul, rootShift, mul_add, ← mul_rootUnit_apply, ← rootUnit_mul_apply]
  have h : (coneMatrix n ℓ u * scalarEnv n ℓ (envRoot a)) k i j =
      coneMatrix n ℓ u k i j * envRoot a :=
    Matrix.mul_diagonal _ _ _ _
  rw [← h]
  rfl

theorem coneMatrix_of_lt (u : Env n ℓ) (k : Fin ℓ) {i j : Fin n} (h : j < i) :
    coneMatrix n ℓ u k i j = 0 := by
  induction u using env_induction_right generalizing i j with
  | one =>
    rw [coneMatrix_one]
    exact Matrix.diagonal_apply_ne _ h.ne'
  | add u v hu hv => rw [map_add, Pi.add_apply, Matrix.add_apply, hu h, hv h, add_zero]
  | smul c u hu => rw [map_smul, Pi.smul_apply, Matrix.smul_apply, hu h, smul_zero]
  | mul a u hu =>
    have hr := a.row_lt_col
    rw [coneMatrix_mul_apply, hu h, zero_mul, zero_add]
    split_ifs with h₁ h₂ h₂
    · rw [hu (hr.trans (h₁.2.trans_lt h)), hu (h.trans (h₂.2.symm.trans_lt hr)), sub_zero]
    · rw [hu (hr.trans (h₁.2.trans_lt h)), sub_zero]
    · rw [hu (h.trans (h₂.2.symm.trans_lt hr)), sub_zero]
    · rw [sub_zero]

theorem coneMatrix_diag (u : Env n ℓ) (k : Fin ℓ) (i : Fin n) :
    coneMatrix n ℓ u k i i = -((i : ℕ) : ℂ) • u := by
  induction u using env_induction_right with
  | one => simp [coneMatrix_one, Algebra.smul_def]
  | add u v hu hv => rw [map_add, Pi.add_apply, Matrix.add_apply, hu, hv, smul_add]
  | smul c u hu => rw [map_smul, Pi.smul_apply, Matrix.smul_apply, hu, smul_comm]
  | mul a u hu =>
    have hr := a.row_lt_col
    rw [coneMatrix_mul_apply, hu, smul_mul_assoc]
    split_ifs with h₁ h₂ h₂
    · exact absurd (h₂.2.trans h₁.2.symm) hr.ne
    · rw [coneMatrix_of_lt _ _ (hr.trans_eq h₁.2), add_zero, sub_zero]
    · rw [coneMatrix_of_lt _ _ (h₂.2.symm.trans_lt hr), add_zero, sub_zero]
    · rw [add_zero, sub_zero]

/-! ### The height derivation -/

theorem sum_dite_eq_sum_subtype {α M : Type*} [Fintype α] [AddCommMonoid M] (p : α → Prop)
    [DecidablePred p] (f : ∀ a, p a → M) :
    ∑ a, (if h : p a then f a h else 0) = ∑ a : {a // p a}, f a.1 a.2 := by
  refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun a ha => ?_)
    fun a => ?_).symm
  · exact dif_neg fun h => ha ⟨⟨a, h⟩, rfl⟩
  · exact (dif_pos a.2).symm

/-- A sum over the roots in the column of a root, up to its row. -/
theorem sum_comp_left {M : Type*} [AddCommMonoid M] (b : Root n ℓ) (g : Root n ℓ → M)
    (hg : ∀ a : Root n ℓ, ¬(a.copy = b.copy ∧ a.col = b.col ∧ a.row ≤ b.row) → g a = 0) :
    ∑ a, g a = g b + ∑ a : Root n ℓ, if h : a.Composes b then g (a.comp b h) else 0 := by
  let e : Option {a : Root n ℓ // a.Composes b} → Root n ℓ := fun o =>
    o.elim b fun a => a.1.comp b a.2
  have he : Function.Injective e := by
    rintro (_ | a) (_ | a') h
    · rfl
    · exact absurd (congrArg Root.row h) (a'.1.row_lt_col.trans_eq a'.2.2).ne'
    · exact absurd (congrArg Root.row h) (a.1.row_lt_col.trans_eq a.2.2).ne
    · exact congrArg some (Subtype.ext (Root.ext' (congrArg Root.copy h :) (congrArg Root.row h :)
        (a.2.2.trans a'.2.2.symm)))
  have := Fintype.sum_of_injective e he (fun o => g (e o)) g (fun a ha => hg a fun h => ha ?_)
    fun _ => rfl
  · rw [← this, Fintype.sum_option, sum_dite_eq_sum_subtype]
    rfl
  · rcases h.2.2.eq_or_lt with h' | h'
    · exact ⟨none, Root.ext' h.1.symm h'.symm h.2.1.symm⟩
    · exact ⟨some ⟨⟨b.copy, a.row, b.row, h'⟩, rfl, rfl⟩, Root.ext' h.1.symm rfl h.2.1.symm⟩

/-- A sum over the roots in the row of a root, from its column on. -/
theorem sum_comp_right {M : Type*} [AddCommMonoid M] (b : Root n ℓ) (g : Root n ℓ → M)
    (hg : ∀ a : Root n ℓ, ¬(a.copy = b.copy ∧ a.row = b.row ∧ b.col ≤ a.col) → g a = 0) :
    ∑ a, g a = g b + ∑ a : Root n ℓ, if h : b.Composes a then g (b.comp a h) else 0 := by
  let e : Option {a : Root n ℓ // b.Composes a} → Root n ℓ := fun o =>
    o.elim b fun a => b.comp a.1 a.2
  have he : Function.Injective e := by
    rintro (_ | a) (_ | a') h
    · rfl
    · exact absurd (congrArg Root.col h) (a'.2.2.trans_lt a'.1.row_lt_col).ne
    · exact absurd (congrArg Root.col h) (a.2.2.trans_lt a.1.row_lt_col).ne'
    · exact congrArg some (Subtype.ext (Root.ext' (a.2.1.symm.trans a'.2.1)
        (a.2.2.symm.trans a'.2.2) (congrArg Root.col h :)))
  have := Fintype.sum_of_injective e he (fun o => g (e o)) g (fun a ha => hg a fun h => ha ?_)
    fun _ => rfl
  · rw [← this, Fintype.sum_option, sum_dite_eq_sum_subtype]
    rfl
  · rcases h.2.2.eq_or_lt with h' | h'
    · exact ⟨none, Root.ext' h.1.symm h.2.1.symm h'⟩
    · exact ⟨some ⟨⟨b.copy, b.col, a.col, h'⟩, rfl, rfl⟩, Root.ext' h.1.symm h.2.1.symm rfl⟩

/-- An entry of the matrix of operators. -/
def coneEntry (k : Fin ℓ) (i j : Fin n) : Env n ℓ →ₗ[ℂ] Env n ℓ where
  toFun u := coneMatrix n ℓ u k i j
  map_add' u v := by rw [map_add]; rfl
  map_smul' c u := by rw [map_smul]; rfl

/-- The coefficient of a root in the height derivation. -/
abbrev coneCoeff (a : Root n ℓ) : Env n ℓ →ₗ[ℂ] Env n ℓ :=
  coneEntry a.copy a.row a.col

theorem coneCoeff_apply (a : Root n ℓ) (u : Env n ℓ) :
    coneCoeff a u = coneMatrix n ℓ u a.copy a.row a.col :=
  rfl

open EquivariantSplitting in
/-- The sum `∑ c_a(u) x_a` multiplies a product of root vectors by its height. -/
theorem sum_coneCoeff_mul (u : Env n ℓ) (b : Root n ℓ) :
    ∑ a, coneCoeff a (u * envRoot b) * envRoot a =
      (∑ a, coneCoeff a u * envRoot a) * envRoot b + (rootHeight b : ℂ) • (u * envRoot b) := by
  set M := coneMatrix n ℓ u with hM
  have h₁ : (∑ a : Root n ℓ, if b.copy = a.copy ∧ b.col = a.col then
      M a.copy a.row b.row * envRoot a else 0) = M b.copy b.row b.row * envRoot b +
        ∑ a : Root n ℓ, if h : a.Composes b then M a.copy a.row b.row * envRoot (a.comp b h)
          else 0 := by
    rw [sum_comp_left b _ fun a ha => ?_, if_pos ⟨rfl, rfl⟩]
    · refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
      split_ifs with h h'
      · rfl
      · exact absurd ⟨h.1.symm, rfl⟩ h'
      · rfl
    · split_ifs with h
      · rw [hM, coneMatrix_of_lt u _ (not_le.1 fun h' => ha ⟨h.1.symm, h.2.symm, h'⟩), zero_mul]
      · rfl
  have h₂ : (∑ a : Root n ℓ, if b.copy = a.copy ∧ b.row = a.row then
      M a.copy b.col a.col * envRoot a else 0) = M b.copy b.col b.col * envRoot b +
        ∑ a : Root n ℓ, if h : b.Composes a then M b.copy b.col a.col * envRoot (b.comp a h)
          else 0 := by
    rw [sum_comp_right b _ fun a ha => ?_, if_pos ⟨rfl, rfl⟩]
    · refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
      split_ifs with h h'
      · rfl
      · exact absurd ⟨rfl, rfl⟩ h'
      · rfl
    · split_ifs with h
      · rw [hM, coneMatrix_of_lt u _ (not_le.1 fun h' => ha ⟨h.1.symm, h.2.symm, h'⟩), zero_mul]
      · rfl
  have h₃ : ∑ a, coneCoeff a u * (envRoot a * envRoot b - envRoot b * envRoot a) =
      (∑ a : Root n ℓ, if h : a.Composes b then M a.copy a.row b.row * envRoot (a.comp b h) else 0)
        - ∑ a : Root n ℓ, if h : b.Composes a then M b.copy b.col a.col * envRoot (b.comp a h)
          else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [isRootFamily_envRoot a b, mul_sub, coneCoeff_apply]
    congr 1
    · split_ifs with h
      · rw [h.2]
      · rw [mul_zero]
    · split_ifs with h
      · rw [h.1, h.2]
      · rw [mul_zero]
  have h₄ : ∀ a : Root n ℓ, coneCoeff a (u * envRoot b) * envRoot a =
      coneCoeff a u * envRoot a * envRoot b -
        coneCoeff a u * (envRoot a * envRoot b - envRoot b * envRoot a) +
      (if b.copy = a.copy ∧ b.col = a.col then M a.copy a.row b.row * envRoot a else 0) -
        if b.copy = a.copy ∧ b.row = a.row then M a.copy b.col a.col * envRoot a else 0 :=
    fun a => by
      rw [coneCoeff_apply, coneMatrix_mul_apply, sub_mul, add_mul, ite_mul, ite_mul, zero_mul,
        mul_sub, ← mul_assoc, ← mul_assoc, sub_sub_cancel, coneCoeff_apply]
  simp only [h₄, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h₁, h₂, h₃, hM, coneMatrix_diag, coneMatrix_diag, ← Finset.sum_mul, coe_rootHeight]
  simp only [smul_mul_assoc]
  module

end FurtherTheory.EquivariantResolution
