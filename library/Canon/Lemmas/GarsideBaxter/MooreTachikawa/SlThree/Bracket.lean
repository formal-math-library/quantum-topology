/-
The Poisson bracket on the coordinates of the trinion of SL₃.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Model
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.Pants
import Canon.Lemmas.Poisson.PolynomialBracket

/-!
# The bracket on the coordinates of the trinion of `SL₃`

The table of brackets of the coordinates is that of the Lie algebra `E₆`, so it extends to a
Poisson bracket on their polynomials.  The Jacobi identity reduces leg by leg to identities of the
Levi-Civita symbol.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.varPoisson`: the bracket.
* `GarsideBaxter.MooreTachikawa.SlThree.legPerm`: the relabelling of the legs of a coordinate.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.varPoisson_X`: the brackets of the coordinates.
* `GarsideBaxter.MooreTachikawa.SlThree.rename_legPerm_bracket`: it is symmetric in the legs.
-/

noncomputable section

open MvPolynomial Function Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The Kronecker symbol. -/
def kronecker (a b : Fin 3) : ℂ :=
  if a = b then 1 else 0

/-- The Kronecker symbol is symmetric. -/
theorem kronecker_comm (a b : Fin 3) : kronecker a b = kronecker b a := by
  simp [kronecker, eq_comm]

/-- The Kronecker symbol picks the term of its index. -/
theorem sum_kronecker_smul {M : Type*} [AddCommMonoid M] [Module ℂ M] (a : Fin 3)
    (f : Fin 3 → M) : ∑ b, kronecker a b • f b = f a := by
  simp [kronecker]

/-- The Levi-Civita symbol of three indices. -/
def sign (a b c : Fin 3) : ℂ :=
  InvariantTheory.levi ℂ ![a, b, c]

/-- The symbol through Kronecker symbols. -/
theorem sign_eq (a b c : Fin 3) : sign a b c =
    kronecker a 0 * kronecker b 1 * kronecker c 2 - kronecker a 0 * kronecker b 2 * kronecker c 1 -
      kronecker a 1 * kronecker b 0 * kronecker c 2 +
      kronecker a 1 * kronecker b 2 * kronecker c 0 +
      kronecker a 2 * kronecker b 0 * kronecker c 1 -
      kronecker a 2 * kronecker b 1 * kronecker c 0 := by
  rw [sign, InvariantTheory.levi, det_fin_three]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Matrix.one_apply, kronecker]

/-- The symbol changes its sign with the first two indices. -/
theorem sign_swap (a b c : Fin 3) : sign b a c = -sign a b c := by
  simp only [sign_eq]
  ring

/-- The symbol is invariant under cyclic permutations. -/
theorem sign_rotate (a b c : Fin 3) : sign b c a = sign a b c := by
  simp only [sign_eq]
  ring

/-- Contraction of two symbols in one index. -/
theorem sum_sign_mul_sign (a b c d : Fin 3) : ∑ x, sign a b x * sign c x d =
    kronecker a d * kronecker b c - kronecker a c * kronecker b d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [sign_eq, kronecker]

/-- The invariance of the symbol under `𝔤𝔩₃`. -/
theorem sign_infinitesimal (a b u v w : Fin 3) :
    kronecker w b * sign u v a + kronecker v b * sign u a w + kronecker u b * sign a v w =
      kronecker a b * sign u v w := by
  fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;> fin_cases w <;>
    simp [sign_eq, kronecker]

/-- The product of the symbols of the legs. -/
theorem legSign_eq (u v w : Fin 3 → Fin 3) :
    legSign u v w = sign (u 0) (v 0) (w 0) * sign (u 1) (v 1) (w 1) * sign (u 2) (v 2) (w 2) := by
  simp [legSign, Fin.prod_univ_three, sign]

/-- The product of the symbols changes its sign with the first two arguments. -/
theorem legSign_swap (u v w : Fin 3 → Fin 3) : legSign v u w = -legSign u v w := by
  simp only [legSign_eq, fun i ↦ sign_swap (u i) (v i) (w i)]
  ring

/-- Changing a leg of a tensor of basis vectors. -/
theorem update_legs (a b c d : Fin 3) :
    update ![a, b, c] 0 d = ![d, b, c] ∧ update ![a, b, c] 1 d = ![a, d, c] ∧
      update ![a, b, c] 2 d = ![a, b, d] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

/-- A tensor of basis vectors leg by leg. -/
theorem eq_legs (u : Fin 3 → Fin 3) : ∃ a b c, u = ![a, b, c] :=
  ⟨u 0, u 1, u 2, by funext i; fin_cases i <;> rfl⟩

/-- Two tensors of basis vectors agree off the first leg. -/
theorem update_eq_update_iff (u v : Fin 3 → Fin 3) :
    (update u 0 0 = update v 0 0 ↔ u 1 = v 1 ∧ u 2 = v 2) ∧
      (update u 1 0 = update v 1 0 ↔ u 0 = v 0 ∧ u 2 = v 2) ∧
      (update u 2 0 = update v 2 0 ↔ u 0 = v 0 ∧ u 1 = v 1) := by
  simp [funext_iff, Fin.forall_fin_succ]

/-- The moments of a tensor and a cotensor of basis vectors. -/
def pairingMoments (u v : Fin 3 → Fin 3) : VarPolynomial :=
  (kronecker (u 1) (v 1) * kronecker (u 2) (v 2)) • momentEntry 0 (u 0) (v 0) +
    (kronecker (u 0) (v 0) * kronecker (u 2) (v 2)) • momentEntry 1 (u 1) (v 1) +
    (kronecker (u 0) (v 0) * kronecker (u 1) (v 1)) • momentEntry 2 (u 2) (v 2)

/-- The bracket of a tensor and a cotensor. -/
theorem bracketTable_tensor_cotensor (u v : Fin 3 → Fin 3) :
    bracketTable (.tensor u) (.cotensor v) = -pairingMoments u v ∧
      bracketTable (.cotensor v) (.tensor u) = pairingMoments u v := by
  have h : ∀ (p q : Prop) [Decidable p] [Decidable q] (x : VarPolynomial),
      ((if p then 1 else 0 : ℂ) * if q then 1 else 0) • x = if p ∧ q then x else 0 := by
    intro p q _ _ x
    by_cases p <;> by_cases q <;> simp [*]
  simp only [bracketTable, pairingMoments, Fin.sum_univ_three, kronecker, h,
    (update_eq_update_iff u v).1, (update_eq_update_iff u v).2.1, (update_eq_update_iff u v).2.2,
    and_self]

/-- The bracket of two moments of one leg. -/
theorem bracketTable_moment_moment (l i j a b : Fin 3) :
    bracketTable (.moment l i j) (.moment l a b) =
      kronecker i b • (X (.moment l a j) : VarPolynomial) -
        kronecker a j • X (.moment l i b) := by
  simp [bracketTable, kronecker, ite_smul]

/-- The moments of different legs commute. -/
theorem bracketTable_moment_of_ne {l m : Fin 3} (h : l ≠ m) (i j a b : Fin 3) :
    bracketTable (.moment l i j) (.moment m a b) = 0 := by
  simp [bracketTable, h]

/-- The bracket of a moment with a tensor. -/
theorem bracketTable_moment_tensor (l i j : Fin 3) (u : Fin 3 → Fin 3) :
    bracketTable (.moment l i j) (.tensor u) =
        (kronecker i j * 3⁻¹) • (X (.tensor u) : VarPolynomial) -
          kronecker (u l) j • X (.tensor (update u l i)) ∧
      bracketTable (.tensor u) (.moment l i j) =
        kronecker (u l) j • (X (.tensor (update u l i)) : VarPolynomial) -
          (kronecker i j * 3⁻¹) • X (.tensor u) := by
  constructor <;> simp only [bracketTable, kronecker] <;> split_ifs <;> simp

/-- The bracket of a moment with a cotensor. -/
theorem bracketTable_moment_cotensor (l i j : Fin 3) (u : Fin 3 → Fin 3) :
    bracketTable (.moment l i j) (.cotensor u) =
        kronecker (u l) i • (X (.cotensor (update u l j)) : VarPolynomial) -
          (kronecker i j * 3⁻¹) • X (.cotensor u) ∧
      bracketTable (.cotensor u) (.moment l i j) =
        (kronecker i j * 3⁻¹) • (X (.cotensor u) : VarPolynomial) -
          kronecker (u l) i • X (.cotensor (update u l j)) := by
  constructor <;> simp only [bracketTable, kronecker] <;> split_ifs <;> simp

/-- The table is skew-symmetric. -/
theorem bracketTable_swap : ∀ x y, bracketTable x y = -bracketTable y x
  | .moment l i j, .moment l' a b => by
    rcases eq_or_ne l l' with rfl | h
    · rw [bracketTable_moment_moment, bracketTable_moment_moment, neg_sub,
        kronecker_comm a j, kronecker_comm i b]
    · simp [bracketTable, h, h.symm]
  | .moment .., .tensor _ | .moment .., .cotensor _ | .tensor _, .moment ..
  | .cotensor _, .moment .. => by simp [bracketTable]
  | .tensor u, .cotensor v => by simp [bracketTable_tensor_cotensor]
  | .cotensor v, .tensor u => by simp [bracketTable_tensor_cotensor]
  | .tensor u, .tensor v | .cotensor u, .cotensor v => by
    simp [bracketTable, fun w ↦ legSign_swap u v w, neg_smul]

/-- The table vanishes on the diagonal. -/
theorem bracketTable_self (x : Var) : bracketTable x x = 0 := by
  have h : (2 : ℂ) • bracketTable x x = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 (bracketTable_swap x x)
  simpa using h

/-- The field of a coordinate. -/
def coordField (x : Var) : VarPolynomial →ₗ[ℂ] VarPolynomial :=
  PoissonAlgebra.polyBracket bracketTable (X x)

/-- The field of a coordinate at a coordinate. -/
@[simp]
theorem coordField_X (x y : Var) : coordField x (X y) = bracketTable x y :=
  PoissonAlgebra.polyBracket_X_X bracketTable_swap x y

/-- The cyclic sum of the Jacobi identity. -/
def jacobiSum (x y z : Var) : VarPolynomial :=
  coordField x (bracketTable y z) + coordField y (bracketTable z x) +
    coordField z (bracketTable x y)

/-- The cyclic sum is cyclic. -/
theorem jacobiSum_rotate (x y z : Var) : jacobiSum y z x = jacobiSum x y z := by
  simp only [jacobiSum]
  abel

/-- The cyclic sum is alternating. -/
theorem jacobiSum_swap (x y z : Var) : jacobiSum x z y = -jacobiSum x y z := by
  simp only [jacobiSum, bracketTable_swap z y, bracketTable_swap y x, bracketTable_swap x z,
    map_neg]
  abel

/-- The traceless part through the Kronecker symbol. -/
theorem momentEntry_eq (l a b : Fin 3) : momentEntry l a b =
    X (.moment l a b) - (kronecker a b * 3⁻¹) • ∑ k, X (.moment l k k) := by
  simp [momentEntry, kronecker]

/-- The fields on the traceless part of a moment. -/
theorem coordField_momentEntry (x : Var) (l a b : Fin 3) :
    coordField x (momentEntry l a b) = bracketTable x (.moment l a b) -
      (kronecker a b * 3⁻¹) • ∑ k, bracketTable x (.moment l k k) := by
  simp only [momentEntry_eq, map_sub, map_smul, map_sum, coordField_X]

/-- The traceless part of a moment under a tensor. -/
theorem coordField_tensor_momentEntry (u : Fin 3 → Fin 3) (l a b : Fin 3) :
    coordField (.tensor u) (momentEntry l a b) =
      kronecker (u l) b • (X (.tensor (update u l a)) : VarPolynomial) -
        (kronecker a b * 3⁻¹) • X (.tensor u) := by
  have h : ∑ k, bracketTable (.tensor u) (.moment l k k) = 0 := by
    simp only [(bracketTable_moment_tensor _ _ _ _).2, Finset.sum_sub_distrib,
      sum_kronecker_smul, update_eq_self]
    simp only [← Finset.sum_smul, ← Finset.sum_mul, kronecker, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [coordField_momentEntry, h, smul_zero, sub_zero, (bracketTable_moment_tensor _ _ _ _).2]

/-- The traceless part of a moment under a moment. -/
theorem coordField_moment_momentEntry (l i j a b : Fin 3) :
    coordField (.moment l i j) (momentEntry l a b) =
      kronecker i b • momentEntry l a j - kronecker a j • momentEntry l i b := by
  have h : ∑ k, bracketTable (.moment l i j) (.moment l k k) = 0 := by
    simp only [bracketTable_moment_moment, Finset.sum_sub_distrib, sum_kronecker_smul]
    simp [fun k ↦ kronecker_comm k j, sum_kronecker_smul]
  rw [coordField_momentEntry, h, smul_zero, sub_zero, bracketTable_moment_moment]
  simp only [momentEntry_eq, smul_sub, smul_smul]
  rw [kronecker_comm a j, kronecker_comm i b]
  module

/-- A moment of another leg leaves the traceless part fixed. -/
theorem coordField_moment_momentEntry_of_ne {l m : Fin 3} (h : l ≠ m) (i j a b : Fin 3) :
    coordField (.moment l i j) (momentEntry m a b) = 0 := by
  simp [coordField_momentEntry, bracketTable, h]

/-- Jacobi: three moments. -/
theorem jacobiSum_moment (l m n i j a b c d : Fin 3) :
    jacobiSum (.moment l i j) (.moment m a b) (.moment n c d) = 0 := by
  rcases eq_or_ne l m with rfl | h₁
  · rcases eq_or_ne l n with rfl | h₂
    · simp only [jacobiSum, bracketTable_moment_moment, map_sub, map_smul, coordField_X,
        fun x y ↦ kronecker_comm x y]
      module
    · simp [jacobiSum, bracketTable, h₂, h₂.symm, apply_ite (coordField _), map_sub]
  rcases eq_or_ne l n with rfl | h₂
  · simp [jacobiSum, bracketTable, h₁, h₁.symm, apply_ite (coordField _), map_sub]
  rcases eq_or_ne m n with rfl | h₃
  all_goals simp [jacobiSum, bracketTable, apply_ite (coordField _), h₁.symm, h₂.symm, *]

/-- Jacobi: two moments and a tensor. -/
theorem jacobiSum_moment_moment_tensor (l m i j a b : Fin 3) (u : Fin 3 → Fin 3) :
    jacobiSum (.moment l i j) (.moment m a b) (.tensor u) = 0 := by
  rcases eq_or_ne l m with rfl | h
  · simp only [jacobiSum, bracketTable_moment_moment,
      (bracketTable_moment_tensor _ _ _ _).1, (bracketTable_moment_tensor _ _ _ _).2,
      map_sub, map_smul, coordField_X, update_self, update_idem, fun x y ↦ kronecker_comm x y]
    module
  · simp only [jacobiSum, bracketTable_moment_of_ne h, map_zero,
      (bracketTable_moment_tensor _ _ _ _).1, (bracketTable_moment_tensor _ _ _ _).2,
      map_sub, map_smul, coordField_X, update_of_ne h, update_of_ne h.symm, update_comm h]
    module

/-- Jacobi: two moments and a cotensor. -/
theorem jacobiSum_moment_moment_cotensor (l m i j a b : Fin 3) (u : Fin 3 → Fin 3) :
    jacobiSum (.moment l i j) (.moment m a b) (.cotensor u) = 0 := by
  rcases eq_or_ne l m with rfl | h
  · simp only [jacobiSum, bracketTable_moment_moment,
      (bracketTable_moment_cotensor _ _ _ _).1, (bracketTable_moment_cotensor _ _ _ _).2,
      map_sub, map_smul, coordField_X, update_self, update_idem, fun x y ↦ kronecker_comm x y]
    module
  · simp only [jacobiSum, bracketTable_moment_of_ne h, map_zero,
      (bracketTable_moment_cotensor _ _ _ _).1, (bracketTable_moment_cotensor _ _ _ _).2,
      map_sub, map_smul, coordField_X, update_of_ne h, update_of_ne h.symm, update_comm h]
    module

/-- Moving an index between the values of one leg. -/
theorem sum_kronecker_update {M : Type*} [AddCommMonoid M] [Module ℂ M] (l i j : Fin 3)
    (F : (Fin 3 → Fin 3) → M) :
    ∑ w, kronecker (w l) i • F w = ∑ w, kronecker (w l) j • F (update w l i) := by
  simp only [kronecker, ite_smul, one_smul, zero_smul, ← Finset.sum_filter]
  refine Finset.sum_nbij' (update · l j) (update · l i) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro w hw
    simp [show i = w l by simpa [eq_comm] using hw]
  · intro w hw
    simp [show j = w l by simpa [eq_comm] using hw]
  · intro w hw
    simp [show i = w l by simpa [eq_comm] using hw]

/-- The product of the symbols is invariant under each `𝔤𝔩₃`. -/
theorem legSign_infinitesimal (l i j : Fin 3) (u v w : Fin 3 → Fin 3) :
    kronecker (w l) j * legSign u v (update w l i) +
        kronecker (v l) j * legSign u (update v l i) w +
        kronecker (u l) j * legSign (update u l i) v w =
      kronecker i j * legSign u v w := by
  have h := sign_infinitesimal i j (u l) (v l) (w l)
  fin_cases l <;> simp [legSign_eq] at h ⊢
  · linear_combination (sign (u 1) (v 1) (w 1) * sign (u 2) (v 2) (w 2)) * h
  · linear_combination (sign (u 0) (v 0) (w 0) * sign (u 2) (v 2) (w 2)) * h
  · linear_combination (sign (u 0) (v 0) (w 0) * sign (u 1) (v 1) (w 1)) * h

/-- Jacobi: a moment and two tensors. -/
theorem jacobiSum_moment_tensor_tensor (l i j : Fin 3) (u v : Fin 3 → Fin 3) :
    jacobiSum (.moment l i j) (.tensor u) (.tensor v) = 0 := by
  have hQ : ∀ a b, bracketTable (.tensor a) (.tensor b) =
      -∑ w, legSign a b w • (X (.cotensor w) : VarPolynomial) := fun a b ↦ rfl
  have hM : ∑ w, (legSign u v w * kronecker (w l) i) •
      (X (.cotensor (update w l j)) : VarPolynomial) =
        ∑ w, (kronecker (w l) j * legSign u v (update w l i)) • X (.cotensor w) := by
    have h := sum_kronecker_update l i j
      fun w ↦ legSign u v w • (X (.cotensor (update w l j)) : VarPolynomial)
    refine (Finset.sum_congr rfl fun w _ ↦ ?_).trans (h.trans (Finset.sum_congr rfl fun w _ ↦ ?_))
    · rw [smul_smul, mul_comm]
    · by_cases hw : w l = j
      · rw [update_idem, ← hw, update_eq_self, smul_smul]
      · simp [kronecker, hw]
  simp only [jacobiSum, hQ, (bracketTable_moment_tensor _ _ _ _).1,
    (bracketTable_moment_tensor _ _ _ _).2, map_neg, map_sub, map_smul, map_sum, coordField_X,
    (bracketTable_moment_cotensor _ _ _ _).1, smul_sub, smul_smul, Finset.sum_sub_distrib,
    Finset.smul_sum, smul_neg]
  rw [hM]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have h := legSign_infinitesimal l i j u v w
  rw [legSign_swap v (update u l i) w] at h
  rw [legSign_swap u v w]
  linear_combination (norm := module) (-1 : ℂ) •
    congrArg (fun r : ℂ ↦ r • (X (.cotensor w) : VarPolynomial)) h

/-- The field of a moment at the moments of a tensor and a cotensor. -/
theorem coordField_moment_pairingMoments (l i j : Fin 3) (u v : Fin 3 → Fin 3) :
    coordField (.moment l i j) (pairingMoments u v) =
      kronecker (v l) i • pairingMoments u (update v l j) -
        kronecker (u l) j • pairingMoments (update u l i) v := by
  fin_cases l <;>
    simp [pairingMoments, coordField_moment_momentEntry, coordField_moment_momentEntry_of_ne,
      fun x y ↦ kronecker_comm x y] <;>
    module

/-- Jacobi: a moment, a tensor and a cotensor. -/
theorem jacobiSum_moment_tensor_cotensor (l i j : Fin 3) (u v : Fin 3 → Fin 3) :
    jacobiSum (.moment l i j) (.tensor u) (.cotensor v) = 0 := by
  simp only [jacobiSum, (bracketTable_tensor_cotensor _ _).1, map_neg,
    coordField_moment_pairingMoments, (bracketTable_moment_tensor _ _ _ _).1,
    (bracketTable_moment_cotensor _ _ _ _).2, map_sub, map_smul, coordField_X,
    (bracketTable_tensor_cotensor _ _).2]
  module

/-- The contraction of a product of three factors with Kronecker symbols in two legs. -/
theorem sum_mul_kronecker_smul (f g h : Fin 3 → ℂ) (p q : Fin 3) (N : Fin 3 → VarPolynomial) :
    (∑ a, ∑ b, ∑ c, (f a * g b * h c * (kronecker p b * kronecker q c)) • N a =
      (g p * h q) • ∑ a, f a • N a) ∧
    (∑ a, ∑ b, ∑ c, (f a * g b * h c * (kronecker p a * kronecker q c)) • N b =
      (f p * h q) • ∑ b, g b • N b) ∧
    ∑ a, ∑ b, ∑ c, (f a * g b * h c * (kronecker p a * kronecker q b)) • N c =
      (f p * g q) • ∑ c, h c • N c := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [kronecker, Finset.smul_sum, smul_smul, mul_comm, mul_left_comm, ite_smul]

/-- The moments against the symbols. -/
theorem sum_sign_momentEntry (l a b c : Fin 3) :
    ∑ x, sign b c x • momentEntry l a x + ∑ x, sign c a x • momentEntry l b x +
      ∑ x, sign a b x • momentEntry l c x = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Fin.sum_univ_three, momentEntry_eq, sign_eq, kronecker] <;> module

/-- The moments against the symbols of two tensors. -/
theorem sum_legSign_pairingMoments (u v w : Fin 3 → Fin 3) :
    ∑ y, legSign v w y • pairingMoments u y =
      (sign (v 1) (w 1) (u 1) * sign (v 2) (w 2) (u 2)) •
          ∑ a, sign (v 0) (w 0) a • momentEntry 0 (u 0) a +
        (sign (v 0) (w 0) (u 0) * sign (v 2) (w 2) (u 2)) •
          ∑ a, sign (v 1) (w 1) a • momentEntry 1 (u 1) a +
        (sign (v 0) (w 0) (u 0) * sign (v 1) (w 1) (u 1)) •
          ∑ a, sign (v 2) (w 2) a • momentEntry 2 (u 2) a := by
  simp only [pairingMoments, smul_add, Finset.sum_add_distrib, smul_smul, legSign_eq, sum_legs,
    cons_val_zero, cons_val_one, cons_val_two, vecHead, vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, sum_mul_kronecker_smul]

/-- Jacobi: three tensors. -/
theorem jacobiSum_tensor (u v w : Fin 3 → Fin 3) :
    jacobiSum (.tensor u) (.tensor v) (.tensor w) = 0 := by
  have h : ∀ a b c : Fin 3 → Fin 3,
      coordField (.tensor a) (bracketTable (.tensor b) (.tensor c)) =
        ∑ y, legSign b c y • pairingMoments a y := fun a b c ↦ by
    rw [show bracketTable (.tensor b) (.tensor c) =
      -∑ y, legSign b c y • (X (.cotensor y) : VarPolynomial) from rfl]
    simp [(bracketTable_tensor_cotensor _ _).1]
  simp only [jacobiSum, h, sum_legSign_pairingMoments, sign_rotate (u 0) (v 0) (w 0),
    sign_rotate (u 1) (v 1) (w 1), sign_rotate (u 2) (v 2) (w 2),
    ← sign_rotate (w 0) (u 0) (v 0), ← sign_rotate (w 1) (u 1) (v 1),
    ← sign_rotate (w 2) (u 2) (v 2)]
  linear_combination (norm := module)
    (sign (u 1) (v 1) (w 1) * sign (u 2) (v 2) (w 2)) •
        sum_sign_momentEntry 0 (u 0) (v 0) (w 0) +
      (sign (u 0) (v 0) (w 0) * sign (u 2) (v 2) (w 2)) •
        sum_sign_momentEntry 1 (u 1) (v 1) (w 1) +
      (sign (u 0) (v 0) (w 0) * sign (u 1) (v 1) (w 1)) •
        sum_sign_momentEntry 2 (u 2) (v 2) (w 2)

/-- A sum of products over the legs is the product of the sums. -/
theorem sum_legs_mul (f g h : Fin 3 → ℂ) :
    ∑ y : Fin 3 → Fin 3, f (y 0) * g (y 1) * h (y 2) = (∑ a, f a) * (∑ b, g b) * ∑ c, h c := by
  simp [sum_legs, Fin.sum_univ_three]
  ring

/-- A contraction with the difference of two Kronecker symbols. -/
theorem sum_sub_kronecker_smul (p q : Fin 3) (α β : ℂ) (F : Fin 3 → VarPolynomial) :
    ∑ c, (kronecker p c * α - β * kronecker q c) • F c = α • F p - β • F q := by
  simp [kronecker, sub_smul, ite_smul, Finset.sum_sub_distrib]

/-- Jacobi: two tensors and a cotensor. -/
theorem jacobiSum_tensor_tensor_cotensor (u v w : Fin 3 → Fin 3) :
    jacobiSum (.tensor u) (.tensor v) (.cotensor w) = 0 := by
  have h : coordField (.cotensor w) (bracketTable (.tensor u) (.tensor v)) =
      -∑ z : Fin 3 → Fin 3, ((kronecker (u 0) (z 0) * kronecker (v 0) (w 0) -
        kronecker (u 0) (w 0) * kronecker (v 0) (z 0)) *
        (kronecker (u 1) (z 1) * kronecker (v 1) (w 1) -
          kronecker (u 1) (w 1) * kronecker (v 1) (z 1)) *
        (kronecker (u 2) (z 2) * kronecker (v 2) (w 2) -
          kronecker (u 2) (w 2) * kronecker (v 2) (z 2))) • (X (.tensor z) : VarPolynomial) := by
    simp only [bracketTable, map_neg, map_sum, map_smul, coordField_X, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun z _ ↦ ?_)
    rw [← Finset.sum_smul]
    congr 1
    rw [← sum_sign_mul_sign, ← sum_sign_mul_sign, ← sum_sign_mul_sign, ← sum_legs_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [legSign_eq]
    ring
  obtain ⟨u₀, u₁, u₂, rfl⟩ := eq_legs u
  obtain ⟨v₀, v₁, v₂, rfl⟩ := eq_legs v
  simp only [jacobiSum, h, (bracketTable_tensor_cotensor _ _).1,
    (bracketTable_tensor_cotensor _ _).2,
    pairingMoments, map_neg, map_add, map_smul, coordField_tensor_momentEntry, sum_legs,
    cons_val_zero, cons_val_one, cons_val_two, vecHead, vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, update_legs, mul_smul, ← Finset.smul_sum, sum_sub_kronecker_smul]
  module

/-- The exchange of tensors and cotensors and the transposition of the moments. -/
def dualVar : Var → Var
  | .moment l i j => .moment l j i
  | .tensor u => .cotensor u
  | .cotensor u => .tensor u

/-- The substitution of minus the dual coordinate for each coordinate. -/
def dualHom : VarPolynomial →ₐ[ℂ] VarPolynomial :=
  aeval fun x ↦ -X (dualVar x)

/-- The substitution at a coordinate. -/
@[simp]
theorem dualHom_X (x : Var) : dualHom (X x) = -X (dualVar x) :=
  aeval_X _ x

/-- The substitution respects the table. -/
theorem dualHom_bracketTable : ∀ x y,
    dualHom (bracketTable x y) = bracketTable (dualVar x) (dualVar y) := by
  have hm : ∀ l a b, dualHom (momentEntry l a b) = -momentEntry l b a := fun l a b ↦ by
    simp [momentEntry_eq, kronecker_comm a b, dualVar, Finset.sum_neg_distrib]
    abel
  have hp : ∀ u v, dualHom (pairingMoments u v) = -pairingMoments v u := fun u v ↦ by
    simp [pairingMoments, hm, fun a b ↦ kronecker_comm a b]
    abel
  rintro (⟨l, i, j⟩ | u | u) (⟨m, a, b⟩ | v | v)
  · rcases eq_or_ne l m with rfl | h
    · simp [dualVar, bracketTable_moment_moment, kronecker_comm j a, kronecker_comm b i]
      abel
    · simp [dualVar, bracketTable_moment_of_ne h]
  all_goals
    simp [dualVar, (bracketTable_moment_tensor _ _ _ _).1, (bracketTable_moment_tensor _ _ _ _).2,
      (bracketTable_moment_cotensor _ _ _ _).1, (bracketTable_moment_cotensor _ _ _ _).2,
      (bracketTable_tensor_cotensor _ _).1, (bracketTable_tensor_cotensor _ _).2, hp,
      fun a b ↦ kronecker_comm a b]
  all_goals try simp [bracketTable, dualVar, Finset.sum_neg_distrib]
  all_goals abel

/-- The substitution respects the fields. -/
theorem dualHom_coordField (x : Var) (p : VarPolynomial) :
    dualHom (coordField x p) = -coordField (dualVar x) (dualHom p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [coordField, dualHom, PoissonAlgebra.polyBracket_C_right]
  | add p q hp hq => simp only [map_add, hp, hq, neg_add]
  | mul_X p y hp =>
    simp only [coordField] at hp ⊢
    simp only [PoissonAlgebra.polyBracket_mul_right, map_add, map_mul, hp, dualHom_X, map_neg,
      mul_neg, PoissonAlgebra.polyBracket_X_X bracketTable_swap, dualHom_bracketTable]
    ring

/-- The substitution respects the cyclic sums. -/
theorem jacobiSum_dualVar (x y z : Var) :
    jacobiSum (dualVar x) (dualVar y) (dualVar z) = -dualHom (jacobiSum x y z) := by
  simp only [jacobiSum, map_add, dualHom_coordField, dualHom_bracketTable]
  abel

/-- Jacobi: two orders of three coordinates. -/
theorem jacobiSum_eq_zero_swap {x y z : Var} (h : jacobiSum x y z = 0) : jacobiSum x z y = 0 := by
  rw [jacobiSum_swap, h, neg_zero]

/-- **The Jacobi identity on the coordinates.** -/
theorem jacobiSum_eq_zero (x y z : Var) : jacobiSum x y z = 0 := by
  have hMQ := jacobiSum_moment_tensor_tensor
  have hQQP := jacobiSum_tensor_tensor_cotensor
  have hMPP : ∀ l i j u v, jacobiSum (.moment l i j) (.cotensor u) (.cotensor v) = 0 :=
    fun l i j u v ↦ by
      simpa [dualVar, hMQ] using jacobiSum_dualVar (.moment l j i) (.tensor u) (.tensor v)
  have hPPP : ∀ u v w, jacobiSum (.cotensor u) (.cotensor v) (.cotensor w) = 0 := fun u v w ↦ by
    simpa [dualVar, jacobiSum_tensor] using
      jacobiSum_dualVar (.tensor u) (.tensor v) (.tensor w)
  have hPPQ : ∀ u v w, jacobiSum (.cotensor u) (.cotensor v) (.tensor w) = 0 := fun u v w ↦ by
    simpa [dualVar, hQQP] using jacobiSum_dualVar (.tensor u) (.tensor v) (.cotensor w)
  have rot : ∀ {x y z}, jacobiSum x y z = 0 → jacobiSum y z x = 0 := fun h ↦ by
    rwa [jacobiSum_rotate]
  match x, y, z with
  | .moment .., .moment .., .moment .. => exact jacobiSum_moment ..
  | .moment .., .moment .., .tensor _ => exact jacobiSum_moment_moment_tensor ..
  | .moment .., .moment .., .cotensor _ => exact jacobiSum_moment_moment_cotensor ..
  | .moment .., .tensor _, .moment .. => exact rot (jacobiSum_moment_moment_tensor ..)
  | .moment .., .tensor _, .tensor _ => exact hMQ ..
  | .moment .., .tensor _, .cotensor _ => exact jacobiSum_moment_tensor_cotensor ..
  | .moment .., .cotensor _, .moment .. => exact rot (jacobiSum_moment_moment_cotensor ..)
  | .moment .., .cotensor _, .tensor _ =>
    exact jacobiSum_eq_zero_swap (jacobiSum_moment_tensor_cotensor ..)
  | .moment .., .cotensor _, .cotensor _ => exact hMPP ..
  | .tensor _, .moment .., .moment .. => exact rot (rot (jacobiSum_moment_moment_tensor ..))
  | .tensor _, .moment .., .tensor _ => exact rot (rot (hMQ ..))
  | .tensor _, .moment .., .cotensor _ =>
    exact rot (rot (jacobiSum_eq_zero_swap (jacobiSum_moment_tensor_cotensor ..)))
  | .tensor _, .tensor _, .moment .. => exact rot (hMQ ..)
  | .tensor _, .tensor _, .tensor _ => exact jacobiSum_tensor ..
  | .tensor _, .tensor _, .cotensor _ => exact hQQP ..
  | .tensor _, .cotensor _, .moment .. => exact rot (jacobiSum_moment_tensor_cotensor ..)
  | .tensor _, .cotensor _, .tensor _ => exact rot (hQQP ..)
  | .tensor _, .cotensor _, .cotensor _ => exact rot (rot (hPPQ ..))
  | .cotensor _, .moment .., .moment .. => exact rot (rot (jacobiSum_moment_moment_cotensor ..))
  | .cotensor _, .moment .., .tensor _ => exact rot (rot (jacobiSum_moment_tensor_cotensor ..))
  | .cotensor _, .moment .., .cotensor _ => exact rot (rot (hMPP ..))
  | .cotensor _, .tensor _, .moment .. =>
    exact rot (jacobiSum_eq_zero_swap (jacobiSum_moment_tensor_cotensor ..))
  | .cotensor _, .tensor _, .tensor _ => exact rot (rot (hQQP ..))
  | .cotensor _, .tensor _, .cotensor _ => exact rot (hPPQ ..)
  | .cotensor _, .cotensor _, .moment .. => exact rot (hMPP ..)
  | .cotensor _, .cotensor _, .tensor _ => exact hPPQ ..
  | .cotensor _, .cotensor _, .cotensor _ => exact hPPP ..

/-- The table is a Poisson bracket. -/
theorem exists_varPoisson :
    ∃ P : PoissonAlgebra ℂ VarPolynomial, ∀ x y, P.bracket (X x) (X y) = bracketTable x y := by
  obtain ⟨P, -, hP⟩ := PoissonAlgebra.exists_bracket_X_X bracketTable bracketTable_self
    bracketTable_swap fun i j k ↦ by
      have h := jacobiSum_eq_zero i j k
      simp only [jacobiSum, coordField, bracketTable_swap k i, map_neg] at h
      rw [PoissonAlgebra.polyBracket_swap bracketTable_swap (bracketTable i j)]
      linear_combination h
  exact ⟨P, hP⟩

/-- The Poisson bracket on the polynomials in the coordinates. -/
def varPoisson : PoissonAlgebra ℂ VarPolynomial :=
  exists_varPoisson.choose

/-- The bracket of two coordinates. -/
theorem varPoisson_X (x y : Var) : varPoisson.bracket (X x) (X y) = bracketTable x y :=
  exists_varPoisson.choose_spec x y

/-- The relabelling of the legs of a coordinate. -/
def legPerm (σ : Equiv.Perm (Fin 3)) : Var → Var
  | .moment l i j => .moment (σ l) i j
  | .tensor u => .tensor (u ∘ σ.symm)
  | .cotensor u => .cotensor (u ∘ σ.symm)

/-- The table is symmetric in the legs. -/
theorem rename_legPerm_bracketTable (σ : Equiv.Perm (Fin 3)) : ∀ x y,
    rename (legPerm σ) (bracketTable x y) = bracketTable (legPerm σ x) (legPerm σ y) := by
  have hu : ∀ (u : Fin 3 → Fin 3) l i, update u l i ∘ σ.symm = update (u ∘ σ.symm) (σ l) i :=
    fun u l i ↦ by
      simpa using Function.update_comp_equiv u σ.symm l i
  have he : ∀ (u v : Fin 3 → Fin 3) l, update (u ∘ σ.symm) l 0 = update (v ∘ σ.symm) l 0 ↔
      update u (σ.symm l) 0 = update v (σ.symm l) 0 := fun u v l ↦ by
    rw [← (σ.symm.surjective.injective_comp_right).eq_iff (a := update u (σ.symm l) 0), hu, hu,
      Equiv.apply_symm_apply]
  have hm : ∀ l a b, rename (legPerm σ) (momentEntry l a b) = momentEntry (σ l) a b :=
    fun l a b ↦ by simp [momentEntry_eq, legPerm]
  have hs : ∀ u v w, legSign (u ∘ σ.symm) (v ∘ σ.symm) (w ∘ σ.symm) = legSign u v w := fun u v w ↦
    Equiv.prod_comp σ.symm fun l ↦ InvariantTheory.levi ℂ ![u l, v l, w l]
  let e := σ.arrowCongr (Equiv.refl (Fin 3))
  have hw : ∀ F : (Fin 3 → Fin 3) → VarPolynomial, ∑ w, F w = ∑ w, F (w ∘ σ.symm) := fun F ↦
    (Equiv.sum_comp e F).symm
  have hl : ∀ F : Fin 3 → VarPolynomial, ∑ l, F l = ∑ l, F (σ l) := fun F ↦
    (Equiv.sum_comp σ F).symm
  rintro (⟨l, i, j⟩ | u | u) (⟨m, a, b⟩ | v | v)
  · rcases eq_or_ne l m with rfl | h
    · simp [legPerm, bracketTable_moment_moment]
    · simp [legPerm, bracketTable_moment_of_ne h, bracketTable_moment_of_ne (σ.injective.ne h)]
  all_goals
    simp only [legPerm, bracketTable, map_sub, map_neg, map_sum, map_zero, apply_ite (rename _),
      map_smul, rename_X, hu, hm, Function.comp_apply, Equiv.symm_apply_apply]
  case tensor.tensor =>
    rw [hw fun w ↦ legSign (u ∘ σ.symm) (v ∘ σ.symm) w • (X (.cotensor w) : VarPolynomial)]
    simp only [hs]
  case cotensor.cotensor =>
    rw [hw fun w ↦ legSign (u ∘ σ.symm) (v ∘ σ.symm) w • (X (.tensor w) : VarPolynomial)]
    simp only [hs]
  case tensor.cotensor | cotensor.tensor =>
    conv_rhs => rw [hl]
    simp [he]

/-- Relabelling the legs respects the bracket. -/
theorem rename_legPerm_bracket (σ : Equiv.Perm (Fin 3)) (p q : VarPolynomial) :
    rename (legPerm σ) (varPoisson.bracket p q) =
      varPoisson.bracket (rename (legPerm σ) p) (rename (legPerm σ) q) :=
  map_bracket_of_X (rename (legPerm σ))
    (fun x y ↦ by rw [varPoisson_X, rename_X, rename_X, varPoisson_X,
      rename_legPerm_bracketTable]) p q

end GarsideBaxter.MooreTachikawa.SlThree
