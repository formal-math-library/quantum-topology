/-
Operators that add boxes one after the other, as words in two letters.
-/
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Words in the operators that add boxes

The operators on the K-theory of the Hilbert schemes that add `N` boxes factor through spaces in
which the last box, or the last two boxes, are marked.  The relations between the maps of these
spaces give the commutators of the operators.

## Main definitions

* `FurtherNotions.HilbertAction.FlagSystem q t V₀ V₁ V₂`: the spaces without marked boxes, with one and
  with two of them, and the maps between them.
* `FurtherNotions.HilbertAction.Neighbours v w`: the pairs of neighbouring lists of exponents.
* `FurtherNotions.HilbertAction.FlagSystem.D`: the operator that adds boxes with a list of exponents.
* `FurtherNotions.HilbertAction.FlagSystem.diagonal`: the operators for the multiples of a list.

## Main results

* `FurtherNotions.HilbertAction.FlagSystem.commutator`: the commutator for two neighbouring lists.
* `FurtherNotions.HilbertAction.FlagSystem.commutator_repeatList` and `commutator_repeatList_singleton`:
  the commutators that give the multiples of a list.
* `FurtherNotions.HilbertAction.FlagSystem.sum_diagonal_mul_H`: recursions for the multiples.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open Finset

variable {K : Type*} [Field K]

/-- The maps between the spaces of states without a marked box, with one and with two marked boxes,
and the relations between them. -/
structure FlagSystem (q t : K) (V₀ V₁ V₂ : Type*) [AddCommGroup V₀] [Module K V₀]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] where
  /-- Adding a box and marking it. -/
  e : V₀ →ₗ[K] V₁
  /-- Forgetting the mark. -/
  d : V₁ →ₗ[K] V₀
  /-- Adding a box and marking it, when one box is marked already. -/
  e' : V₁ →ₗ[K] V₂
  /-- Forgetting the earlier of the two marks. -/
  d' : V₂ →ₗ[K] V₁
  /-- The weight of the marked box. -/
  z : (Module.End K V₁)ˣ
  /-- The weight of the later of the two marked boxes. -/
  z₁ : (Module.End K V₂)ˣ
  /-- The weight of the earlier of the two marked boxes. -/
  z₂ : (Module.End K V₂)ˣ
  /-- Adding a box and moving the mark to it. -/
  φ : Module.End K V₁
  /-- Adding a box and moving the earlier mark to it. -/
  φ₂ : Module.End K V₂
  /-- The exchange of the two marked boxes. -/
  T : Module.End K V₂
  T_mul_T : T * T = (1 - t) • T + t • 1
  d_d'_T : d ∘ₗ d' ∘ₗ T = d ∘ₗ d'
  T_e'_e : T ∘ₗ e' ∘ₗ e = e' ∘ₗ e
  T_z₁_T : T * z₁ * T = t • (z₂ : Module.End K V₂)
  z₁_z₂ : z₁ * z₂ = z₂ * z₁
  e'_z : e' ∘ₗ (z : Module.End K V₁) = (z₂ : Module.End K V₂) ∘ₗ e'
  z_d' : (z : Module.End K V₁) ∘ₗ d' = d' ∘ₗ (z₁ : Module.End K V₂)
  φ_d' : t • φ ∘ₗ d' = d' ∘ₗ φ₂ ∘ₗ T
  e'_φ : t • e' ∘ₗ φ = T ∘ₗ φ₂ ∘ₗ e'
  φ₂_z₁ : φ₂ * z₁ = z₂ * φ₂
  T_φ₂_φ₂ : T * (φ₂ * φ₂) = φ₂ * φ₂ * T
  e_d : e ∘ₗ d = φ - (q * t) • (↑z⁻¹ * φ * z)
  d'_e' : d' ∘ₗ e' = t • φ - (q * t) • (↑z⁻¹ * φ * z)

section Word

variable {R : Type*} [Ring R] (z : Rˣ) (φ : R)

/-- The product `z^(m₁) φ z^(m₂) φ ⋯ φ z^(m_N)` for a list of exponents. -/
def word : List ℤ → R
  | [] => 1
  | [m] => ↑(z ^ m)
  | m :: n :: l => ↑(z ^ m) * φ * word (n :: l)

@[simp]
theorem word_singleton (m : ℤ) : word z φ [m] = ↑(z ^ m) :=
  rfl

theorem word_cons (m : ℤ) {l : List ℤ} (hl : l ≠ []) :
    word z φ (m :: l) = ↑(z ^ m) * φ * word z φ l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons n l => rfl

theorem word_append {l l' : List ℤ} (hl : l ≠ []) (hl' : l' ≠ []) :
    word z φ (l ++ l') = word z φ l * φ * word z φ l' := by
  induction l with
  | nil => exact absurd rfl hl
  | cons m l ih =>
    rcases eq_or_ne l [] with rfl | h
    · rw [List.singleton_append, word_cons z φ m hl', word_singleton]
    · rw [List.cons_append, word_cons z φ m (by simp [h]), ih h, word_cons z φ m h]
      simp only [mul_assoc]

/-- A map that intertwines two pairs of operators intertwines the words in them. -/
theorem map_word {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    {z : (Module.End K V)ˣ} {φ : Module.End K V} {z' : (Module.End K V')ˣ} {φ' : Module.End K V'}
    {f : V →ₗ[K] V'} (hz : ∀ x, f ((z : Module.End K V) x) = (z' : Module.End K V') (f x))
    (hφ : ∀ x, f (φ x) = φ' (f x)) (l : List ℤ) (x : V) :
    f (word z φ l x) = word z' φ' l (f x) := by
  have hz' (y : V) : f ((↑z⁻¹ : Module.End K V) y) = (↑z'⁻¹ : Module.End K V') (f y) := by
    have h := hz ((↑z⁻¹ : Module.End K V) y)
    rw [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply] at h
    rw [h, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
  have hz (m : ℤ) (x : V) : f ((↑(z ^ m) : Module.End K V) x) =
      (↑(z' ^ m) : Module.End K V') (f x) := by
    induction m generalizing x with
    | zero => simp
    | succ n ih => simp only [zpow_add_one, Units.val_mul, Module.End.mul_apply, ih, hz]
    | pred n ih => simp only [zpow_sub_one, Units.val_mul, Module.End.mul_apply, ih, hz']
  induction l generalizing x with
  | nil => rfl
  | cons m l ih =>
    rcases eq_or_ne l [] with rfl | h
    · exact hz m x
    · simp only [word_cons _ _ m h, Module.End.mul_apply, hz, hφ, ih]

end Word

/-- The pairs of neighbouring lists: those that arise from `([m], [m + 1])` when one of the lists is
replaced by their concatenation, again and again. -/
inductive Neighbours : List ℤ → List ℤ → Prop
  | base (m : ℤ) : Neighbours [m] [m + 1]
  | left {v w : List ℤ} : Neighbours v w → Neighbours v (v ++ w)
  | right {v w : List ℤ} : Neighbours v w → Neighbours (v ++ w) w

theorem Neighbours.ne_nil {v w : List ℤ} (h : Neighbours v w) : v ≠ [] ∧ w ≠ [] := by
  induction h with
  | base m => simp
  | left _ ih => simp [ih]
  | right _ ih => simp [ih]

/-- The list `l ⋯ l u`. -/
def repeatList (l u : List ℤ) : ℕ → List ℤ
  | 0 => u
  | n + 1 => l ++ repeatList l u n

theorem repeatList_ne_nil (l : List ℤ) {u : List ℤ} (hu : u ≠ []) (n : ℕ) :
    repeatList l u n ≠ [] := by
  induction n with
  | zero => exact hu
  | succ n ih => simp [repeatList, ih]

/-- The relations between the words for the two boxes pass to concatenations. -/
private theorem relations_append {R : Type*} [Ring R] [Algebra K R] {t : K} (ht : t ≠ 0)
    {T P a b x y : R} (hT : T * P * P = P * P * T) (ha : P * a = b * P) (hx : P * x = y * P)
    (h : T * x * b * T = t • (a * y)) (h1 : T * a * b = a * b * T) (h2 : T * x * y = x * y * T) :
    T * (a * (t⁻¹ • (P * T)) * x) * b * T = t • (a * (b * (t⁻¹ • (T * P)) * y)) ∧
      T * x * (b * (t⁻¹ • (T * P)) * y) * T = t • (a * (t⁻¹ • (P * T)) * x * y) ∧
      T * (a * (t⁻¹ • (P * T)) * x) * (b * (t⁻¹ • (T * P)) * y) =
        a * (t⁻¹ • (P * T)) * x * (b * (t⁻¹ • (T * P)) * y) * T := by
  simp only [mul_smul_comm, smul_mul_assoc, smul_inv_smul₀ ht]
  refine ⟨?_, ?_, ?_⟩
  · rw [inv_smul_eq_iff₀ ht]
    calc T * (a * (P * T) * x) * b * T = T * a * P * (T * x * b * T) := by simp only [mul_assoc]
      _ = t • (T * a * (P * a) * y) := by rw [h]; simp only [mul_smul_comm, mul_assoc]
      _ = t • (T * a * b * P * y) := by rw [ha]; simp only [mul_assoc]
      _ = _ := by rw [h1]; simp only [mul_assoc]
  · rw [inv_smul_eq_iff₀ ht]
    calc T * x * (b * (T * P) * y) * T = T * x * b * T * P * y * T := by simp only [mul_assoc]
      _ = t • (a * (y * P) * y * T) := by rw [h]; simp only [smul_mul_assoc, mul_assoc]
      _ = t • (a * P * (x * y * T)) := by rw [← hx]; simp only [mul_assoc]
      _ = _ := by rw [← h2]; simp only [mul_assoc]
  · congr 2
    have h3 : a * (P * T) * x * (b * (T * P) * y) = t • (a * b * (P * P) * (x * y)) := by
      calc a * (P * T) * x * (b * (T * P) * y) = a * P * (T * x * b * T) * P * y := by
            simp only [mul_assoc]
        _ = t • (a * (P * a) * (y * P) * y) := by
            rw [h]; simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
        _ = t • (a * b * P * (P * x) * y) := by rw [ha, ← hx]; simp only [mul_assoc]
        _ = _ := by simp only [mul_assoc]
    calc T * (a * (P * T) * x) * (b * (T * P) * y) = T * (a * (P * T) * x * (b * (T * P) * y)) := by
          simp only [mul_assoc]
      _ = t • (T * a * b * (P * P) * (x * y)) := by rw [h3]; simp only [mul_smul_comm, mul_assoc]
      _ = t • (a * b * (T * P * P) * (x * y)) := by rw [h1]; simp only [mul_assoc]
      _ = t • (a * b * (P * P) * (T * x * y)) := by rw [hT]; simp only [mul_assoc]
      _ = t • (a * b * (P * P) * (x * y)) * T := by rw [h2]; simp only [smul_mul_assoc, mul_assoc]
      _ = _ := by rw [h3]

namespace FlagSystem

variable {q t : K} {V₀ V₁ V₂ : Type*} [AddCommGroup V₀] [Module K V₀] [AddCommGroup V₁]
  [Module K V₁] [AddCommGroup V₂] [Module K V₂] (S : FlagSystem q t V₀ V₁ V₂)

/-! ### The operators for a list of exponents -/

/-- The conjugate of `φ` by the weight. -/
def ψ : Module.End K V₁ :=
  ↑S.z⁻¹ * S.φ * S.z

/-- The operator `φ` for the later of two marked boxes. -/
def ρ₁ : Module.End K V₂ :=
  t⁻¹ • (S.φ₂ * S.T)

/-- The operator `φ` for the earlier of two marked boxes. -/
def ρ₂ : Module.End K V₂ :=
  t⁻¹ • (S.T * S.φ₂)

/-- The word in the operators on the states with one marked box. -/
def W (l : List ℤ) : Module.End K V₁ :=
  word S.z S.φ l

/-- The word in the operators for the later of two marked boxes. -/
def W₁ (l : List ℤ) : Module.End K V₂ :=
  word S.z₁ S.ρ₁ l

/-- The word in the operators for the earlier of two marked boxes. -/
def W₂ (l : List ℤ) : Module.End K V₂ :=
  word S.z₂ S.ρ₂ l

/-- The operator on the states without marks that adds a box, applies `M` and forgets the mark. -/
def close : Module.End K V₁ →ₗ[K] Module.End K V₀ where
  toFun M := S.d ∘ₗ M ∘ₗ S.e
  map_add' M N := by ext; simp
  map_smul' c M := by ext; simp

/-- The operator on the states with one mark that adds a box, applies `M` and forgets a mark. -/
def close' : Module.End K V₂ →ₗ[K] Module.End K V₁ where
  toFun M := S.d' ∘ₗ M ∘ₗ S.e'
  map_add' M N := by ext; simp
  map_smul' c M := by ext; simp

/-- The operator that adds boxes one after the other, with the given exponents of their weights;
the first exponent belongs to the last box. -/
def D (l : List ℤ) : Module.End K V₀ :=
  S.close (S.W l)

theorem W_append {l l' : List ℤ} (hl : l ≠ []) (hl' : l' ≠ []) :
    S.W (l ++ l') = S.W l * S.φ * S.W l' :=
  word_append _ _ hl hl'

theorem W₁_append {l l' : List ℤ} (hl : l ≠ []) (hl' : l' ≠ []) :
    S.W₁ (l ++ l') = S.W₁ l * S.ρ₁ * S.W₁ l' :=
  word_append _ _ hl hl'

theorem W₂_append {l l' : List ℤ} (hl : l ≠ []) (hl' : l' ≠ []) :
    S.W₂ (l ++ l') = S.W₂ l * S.ρ₂ * S.W₂ l' :=
  word_append _ _ hl hl'

theorem close_mul_close (M N : Module.End K V₁) :
    S.close M * S.close N = S.close (M * S.φ * N) - (q * t) • S.close (M * S.ψ * N) := by
  have h : S.close M * S.close N = S.close (M * (S.e ∘ₗ S.d) * N) := rfl
  rw [h, e_d, mul_sub, sub_mul, map_sub, mul_smul_comm, smul_mul_assoc, map_smul]
  rfl

theorem close_close'_T_mul (M : Module.End K V₂) :
    S.close (S.close' (S.T * M)) = S.close (S.close' M) :=
  congrArg (· ∘ₗ M ∘ₗ S.e' ∘ₗ S.e) S.d_d'_T

theorem close_close'_mul_T (M : Module.End K V₂) :
    S.close (S.close' (M * S.T)) = S.close (S.close' M) :=
  congrArg (S.d ∘ₗ S.d' ∘ₗ M ∘ₗ ·) S.T_e'_e

theorem W_mul_close' (ht : t ≠ 0) (l : List ℤ) (M : Module.End K V₂) :
    S.W l * S.close' M = S.close' (S.W₁ l * M) := by
  ext x
  refine (map_word (fun x => (LinearMap.congr_fun S.z_d' x).symm) (fun x => ?_) l _).symm
  have h := LinearMap.congr_fun S.φ_d' x
  simp only [LinearMap.smul_apply, LinearMap.comp_apply] at h
  simp only [ρ₁, LinearMap.smul_apply, map_smul, Module.End.mul_apply, ← h, inv_smul_smul₀ ht]

theorem close'_mul_W (ht : t ≠ 0) (l : List ℤ) (M : Module.End K V₂) :
    S.close' M * S.W l = S.close' (M * S.W₂ l) := by
  ext x
  refine congrArg (fun y => S.d' (M y))
    (map_word (fun x => LinearMap.congr_fun S.e'_z x) (fun x => ?_) l x)
  have h := LinearMap.congr_fun S.e'_φ x
  simp only [LinearMap.smul_apply, LinearMap.comp_apply] at h
  simp only [ρ₂, LinearMap.smul_apply, Module.End.mul_apply, ← h, inv_smul_smul₀ ht]

theorem close'_W₁_mul_W₂ (ht : t ≠ 0) (v w : List ℤ) : S.close' (S.W₁ v * S.W₂ w) =
    t • (S.W v * S.φ * S.W w) - (q * t) • (S.W v * S.ψ * S.W w) := by
  have h : S.close' 1 = t • S.φ - (q * t) • S.ψ := S.d'_e'
  rw [← S.close'_mul_W ht, ← mul_one (S.W₁ v), ← S.W_mul_close' ht, h]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]

theorem φ₂_mul_W₁ (l : List ℤ) : S.φ₂ * S.W₁ l = S.W₂ l * S.φ₂ := by
  ext x
  refine map_word (fun x => LinearMap.congr_fun S.φ₂_z₁ x) (fun x => ?_) l x
  simp only [ρ₁, ρ₂, LinearMap.smul_apply, map_smul, Module.End.mul_apply]
  exact congrArg (t⁻¹ • ·) (LinearMap.congr_fun S.T_φ₂_φ₂ x).symm

/-! ### Neighbouring lists -/

/-- The exchange commutes with the product of the two weights. -/
theorem T_mul_z₁_mul_z₂ (ht : t ≠ 0) (m : ℤ) :
    S.T * ↑(S.z₁ ^ m) * ↑(S.z₂ ^ m) = (↑(S.z₁ ^ m) * ↑(S.z₂ ^ m) * S.T : Module.End K V₂) := by
  have h : Commute S.T ↑(S.z₁ * S.z₂) := by
    have h : S.T * S.z₁ * (t • (S.z₂ : Module.End K V₂)) =
        t • (S.z₂ : Module.End K V₂) * S.z₁ * S.T := by
      simp only [← S.T_z₁_T, mul_assoc]
    rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, (IsUnit.mk0 t ht).smul_left_cancel] at h
    rw [commute_iff_eq, S.z₁_z₂, Units.val_mul, ← h, ← Units.val_mul, ← S.z₁_z₂, Units.val_mul,
      mul_assoc]
  have h := h.units_zpow_right m
  rwa [Commute.mul_zpow S.z₁_z₂, Units.val_mul, commute_iff_eq, ← mul_assoc] at h

theorem T_mul_W₁_mul_W₂ (ht : t ≠ 0) {v w : List ℤ} (h : Neighbours v w) :
    S.T * S.W₁ w * S.W₂ v * S.T = t • (S.W₁ v * S.W₂ w) ∧
      S.T * S.W₁ v * S.W₂ v = S.W₁ v * S.W₂ v * S.T ∧
      S.T * S.W₁ w * S.W₂ w = S.W₁ w * S.W₂ w * S.T := by
  have hT : S.T * S.φ₂ * S.φ₂ = S.φ₂ * S.φ₂ * S.T := S.T_φ₂_φ₂
  induction h with
  | base m =>
    refine ⟨?_, S.T_mul_z₁_mul_z₂ ht m, S.T_mul_z₁_mul_z₂ ht (m + 1)⟩
    calc S.T * ↑(S.z₁ ^ (m + 1)) * ↑(S.z₂ ^ m) * S.T =
          S.T * S.z₁ * (↑(S.z₁ ^ m) * ↑(S.z₂ ^ m) * S.T) := by
          rw [add_comm, zpow_one_add, Units.val_mul]
          simp only [mul_assoc]
      _ = t • (↑(S.z₂ * S.z₁ ^ m * S.z₂ ^ m) : Module.End K V₂) := by
          rw [← S.T_mul_z₁_mul_z₂ ht, ← mul_assoc, ← mul_assoc, S.T_z₁_T]
          simp only [smul_mul_assoc, Units.val_mul]
      _ = t • (↑(S.z₁ ^ m * S.z₂ ^ (m + 1)) : Module.End K V₂) := by
          rw [(Commute.zpow_right (show Commute S.z₂ S.z₁ from S.z₁_z₂.symm) m).eq, mul_assoc,
            ← zpow_one_add, add_comm]
      _ = _ := by rw [Units.val_mul]; rfl
  | @left v w h ih =>
    obtain ⟨h1, h2, h3⟩ :=
      relations_append ht hT (S.φ₂_mul_W₁ v) (S.φ₂_mul_W₁ w) ih.1 ih.2.1 ih.2.2
    rw [S.W₁_append h.ne_nil.1 h.ne_nil.2, S.W₂_append h.ne_nil.1 h.ne_nil.2]
    exact ⟨h1, ih.2.1, h3⟩
  | @right v w h ih =>
    obtain ⟨h1, h2, h3⟩ :=
      relations_append ht hT (S.φ₂_mul_W₁ v) (S.φ₂_mul_W₁ w) ih.1 ih.2.1 ih.2.2
    rw [S.W₁_append h.ne_nil.1 h.ne_nil.2, S.W₂_append h.ne_nil.1 h.ne_nil.2]
    exact ⟨h2, h3, ih.2.2⟩

theorem W_mul_ψ_mul_W {v w : List ℤ} (h : Neighbours v w) :
    S.W w * S.ψ * S.W v = S.W v * S.φ * S.W w := by
  induction h with
  | base m =>
    calc ↑(S.z ^ (m + 1)) * S.ψ * ↑(S.z ^ m) =
          ↑(S.z ^ (m + 1) * S.z⁻¹) * S.φ * ↑(S.z * S.z ^ m) := by
          simp only [ψ, Units.val_mul, mul_assoc]
      _ = _ := by
          rw [← zpow_sub_one, ← zpow_one_add, add_sub_cancel_right, add_comm]
          rfl
  | @left v w h ih =>
    rw [S.W_append h.ne_nil.1 h.ne_nil.2, mul_assoc (S.W v * S.φ), mul_assoc (S.W v * S.φ), ih]
  | @right v w h ih =>
    rw [S.W_append h.ne_nil.1 h.ne_nil.2, ← mul_assoc, ← mul_assoc, ih]

theorem D_mul_D (ht : t ≠ 0) (v w : List ℤ) :
    S.D v * S.D w = S.close (S.close' (S.W₁ v * S.W₂ w)) +
      (1 - t) • S.close (S.W v * S.φ * S.W w) := by
  rw [D, D, close_mul_close, S.close'_W₁_mul_W₂ ht, map_sub, map_smul, map_smul]
  module

/-- The commutator of the operators for two neighbouring lists. -/
theorem commutator (ht : t ≠ 0) {v w : List ℤ} (h : Neighbours v w) :
    S.D w * S.D v - S.D v * S.D w = -((1 - q) * (1 - t)) • S.D (v ++ w) := by
  have h1 : S.close (S.close' (S.W₁ w * S.W₂ v)) = t • S.close (S.close' (S.W₁ v * S.W₂ w)) := by
    rw [← map_smul, ← map_smul, ← (S.T_mul_W₁_mul_W₂ ht h).1, close_close'_mul_T, mul_assoc,
      close_close'_T_mul]
  have h2 := S.D_mul_D ht w v
  have h3 := S.D_mul_D ht v w
  have h4 : S.D w * S.D v = S.close (S.W w * S.φ * S.W v) - (q * t) • S.D (v ++ w) := by
    rw [D, D, close_mul_close, S.W_mul_ψ_mul_W h, D, S.W_append h.ne_nil.1 h.ne_nil.2]
  rw [← S.W_append h.ne_nil.1 h.ne_nil.2, ← D] at h3
  rw [h1] at h2
  rw [← (IsUnit.mk0 t ht).smul_left_cancel]
  linear_combination (norm := module) h2 - t • h3 - (1 - t) • h4

/-! ### Multiples of a list -/

/-- The operator that adds the boxes of the list `l` again and again, `i + j + 1` times, where
`φ` is replaced by `ψ` in the first `j` of the `i + j` places between them. -/
def term (l : List ℤ) (i j : ℕ) : Module.End K V₀ :=
  S.close (S.W l * (S.φ * S.W l) ^ i * (S.ψ * S.W l) ^ j)

/-- The sum of the operators `S.term l i j` over `i + j = n`, with the factors `c ^ j`. -/
def diagonal (c : K) (l : List ℤ) (n : ℕ) : Module.End K V₀ :=
  ∑ p ∈ antidiagonal n, c ^ p.2 • S.term l p.1 p.2

section Repeat

variable {v l u : List ℤ}

theorem W_repeatList (hl : l ≠ []) (hu : u ≠ []) (n : ℕ) :
    S.W (repeatList l u n) = (S.W l * S.φ) ^ n * S.W u := by
  induction n with
  | zero => simp [repeatList]
  | succ n ih =>
    rw [repeatList, S.W_append hl (repeatList_ne_nil l hu n), ih, pow_succ', ← mul_assoc]

theorem W₁_repeatList (hl : l ≠ []) (hu : u ≠ []) (n : ℕ) :
    S.W₁ (repeatList l u n) = (S.W₁ l * S.ρ₁) ^ n * S.W₁ u := by
  induction n with
  | zero => simp [repeatList]
  | succ n ih =>
    rw [repeatList, S.W₁_append hl (repeatList_ne_nil l hu n), ih, pow_succ', ← mul_assoc]

/-- The inverse of the exchange of the two marked boxes. -/
def T' : Module.End K V₂ :=
  t⁻¹ • (S.T - (1 - t) • 1)

theorem T_mul_T' (ht : t ≠ 0) : S.T * S.T' = 1 := by
  rw [T', mul_smul_comm, mul_sub, S.T_mul_T, mul_smul_comm, mul_one, add_sub_cancel_left,
    inv_smul_smul₀ ht]

theorem T'_mul_T (ht : t ≠ 0) : S.T' * S.T = 1 := by
  rw [T', smul_mul_assoc, sub_mul, S.T_mul_T, smul_mul_assoc, one_mul, add_sub_cancel_left,
    inv_smul_smul₀ ht]

theorem T'_mul_W₁_mul_W₂ (ht : t ≠ 0) (h : Neighbours v l) :
    S.T' * S.W₁ v * S.W₂ l = t⁻¹ • (S.W₁ l * S.W₂ v * S.T) := by
  rw [eq_inv_smul_iff₀ ht, mul_assoc, ← mul_smul_comm, ← (S.T_mul_W₁_mul_W₂ ht h).1]
  simp only [← mul_assoc, S.T'_mul_T ht, one_mul]

/-- A word for the later box is moved past a word for the earlier one. -/
theorem T'_mul_W₁_mul_W₂_mul_ρ₂ (ht : t ≠ 0) (h : Neighbours v l) :
    S.T' * S.W₁ v * (S.W₂ l * S.ρ₂) =
      (t⁻¹ - 1) • (S.W₁ l * (S.W₂ v * S.ρ₂)) + S.W₁ l * S.ρ₁ * (S.T' * S.W₁ v) := by
  have h2 : S.T * (S.T * S.φ₂) = (1 - t) • (S.T * S.φ₂) + t • S.φ₂ := by
    rw [← mul_assoc, S.T_mul_T, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have h3 : S.W₁ l * S.ρ₁ * (S.T' * S.W₁ v) = t⁻¹ • (S.W₁ l * S.W₂ v * S.φ₂) := by
    rw [ρ₁, mul_assoc (S.W₁ l) (S.W₂ v), ← S.φ₂_mul_W₁, mul_smul_comm, smul_mul_assoc]
    congr 1
    calc S.W₁ l * (S.φ₂ * S.T) * (S.T' * S.W₁ v) = S.W₁ l * (S.φ₂ * (S.T * S.T') * S.W₁ v) := by
          simp only [mul_assoc]
      _ = _ := by rw [S.T_mul_T' ht, mul_one]
  rw [h3, ← mul_assoc, S.T'_mul_W₁_mul_W₂ ht h, ρ₂, smul_mul_assoc, mul_smul_comm,
    mul_assoc _ S.T, h2, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
    ← mul_assoc (S.W₁ l)]
  match_scalars <;> field_simp

theorem W_mul_φ_mul_W_repeatList (h : Neighbours v l) (hu : u ≠ []) {k : ℕ}
    (h1 : S.W v * S.φ * S.W u = S.W l * (S.ψ * S.W l) ^ k) (n : ℕ) :
    S.W v * S.φ * S.W (repeatList l u n) = S.W l * (S.ψ * S.W l) ^ (n + k) := by
  induction n with
  | zero => rw [repeatList, h1, zero_add]
  | succ n ih =>
    rw [repeatList, S.W_append h.ne_nil.2 (repeatList_ne_nil l hu n)]
    calc S.W v * S.φ * (S.W l * S.φ * S.W (repeatList l u n)) =
          S.W v * S.φ * S.W l * S.φ * S.W (repeatList l u n) := by simp only [mul_assoc]
      _ = S.W l * S.ψ * (S.W v * S.φ * S.W (repeatList l u n)) := by
          rw [← S.W_mul_ψ_mul_W h]
          simp only [mul_assoc]
      _ = _ := by
          rw [ih, add_right_comm, pow_succ']
          simp only [mul_assoc]

theorem close_close'_repeatList (ht : t ≠ 0) (hl : l ≠ []) {w : List ℤ} {n : ℕ}
    (hw : S.W w = S.W l * (S.ψ * S.W l) ^ n) (i : ℕ) :
    S.close (S.close' ((S.W₁ l * S.ρ₁) ^ i * (S.W₁ l * S.W₂ w))) =
      t • S.term l (i + 1) n - (q * t) • S.term l i (n + 1) := by
  rw [← mul_assoc, ← S.W₁_repeatList hl hl, S.close'_W₁_mul_W₂ ht, map_sub, map_smul, map_smul, hw,
    S.W_repeatList hl hl, mul_pow_mul, term, term, pow_succ, pow_succ' _ n]
  simp only [mul_assoc]

/-- The sum of the operators `S.term l (m + i) j` over `i + j = n`. -/
private def diag (l : List ℤ) (m n : ℕ) : Module.End K V₀ :=
  ∑ p ∈ antidiagonal n, S.term l (m + p.1) p.2

private theorem diag_succ (l : List ℤ) (m n : ℕ) :
    S.diag l m (n + 1) = S.term l m (n + 1) + S.diag l (m + 1) n := by
  simp only [diag, Nat.sum_antidiagonal_succ, add_zero, add_comm, add_left_comm]

/-- The words for a repeated list, with the earlier box before the later one. -/
private theorem close_close'_T' (ht : t ≠ 0) (h : Neighbours v l) (hu : u ≠ []) {k : ℕ}
    (h1 : S.W v * S.φ * S.W u = S.W l * (S.ψ * S.W l) ^ k)
    (h2 : ∀ m, S.close (S.close' ((S.W₁ l * S.ρ₁) ^ m * (S.T' * S.W₁ v * S.W₂ u))) =
      t⁻¹ • S.close (S.close' ((S.W₁ l * S.ρ₁) ^ m * (S.W₁ u * S.W₂ v))) +
        (t⁻¹ - 1) • (t • (S.diag l m k - S.term l m k) -
          (q * t) • (S.diag l m k - S.term l (m + k) 0))) (n m : ℕ) :
    S.close (S.close' ((S.W₁ l * S.ρ₁) ^ m * (S.T' * S.W₁ v * S.W₂ (repeatList l u n)))) =
      t⁻¹ • S.close (S.close' ((S.W₁ l * S.ρ₁) ^ m * (S.W₁ (repeatList l u n) * S.W₂ v))) +
        (t⁻¹ - 1) • (t • (S.diag l m (n + k) - S.term l m (n + k)) -
          (q * t) • (S.diag l m (n + k) - S.term l (m + (n + k)) 0)) := by
  induction n generalizing m with
  | zero => simpa only [repeatList, zero_add] using h2 m
  | succ n ih =>
    have h3 := S.W_mul_φ_mul_W_repeatList h hu h1 n
    rw [← S.W_append h.ne_nil.1 (repeatList_ne_nil l hu n)] at h3
    have h4 : (S.W₁ l * S.ρ₁) ^ m * (S.T' * S.W₁ v * S.W₂ (repeatList l u (n + 1))) =
        (t⁻¹ - 1) • ((S.W₁ l * S.ρ₁) ^ m * (S.W₁ l * S.W₂ (v ++ repeatList l u n))) +
        (S.W₁ l * S.ρ₁) ^ (m + 1) * (S.T' * S.W₁ v * S.W₂ (repeatList l u n)) := by
      rw [repeatList, S.W₂_append h.ne_nil.2 (repeatList_ne_nil l hu n),
        S.W₂_append h.ne_nil.1 (repeatList_ne_nil l hu n), ← mul_assoc (S.T' * _),
        S.T'_mul_W₁_mul_W₂_mul_ρ₂ ht h, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, pow_succ]
      simp only [mul_assoc]
    have h5 : (S.W₁ l * S.ρ₁) ^ (m + 1) * (S.W₁ (repeatList l u n) * S.W₂ v) =
        (S.W₁ l * S.ρ₁) ^ m * (S.W₁ (repeatList l u (n + 1)) * S.W₂ v) := by
      rw [repeatList, S.W₁_append h.ne_nil.2 (repeatList_ne_nil l hu n), pow_succ]
      simp only [mul_assoc]
    rw [h4, map_add, map_add, map_smul, map_smul, S.close_close'_repeatList ht h.ne_nil.2 h3 m,
      ih (m + 1), add_right_comm n 1 k, S.diag_succ l m, h5, add_right_comm m 1, add_assoc m _ 1]
    module

private theorem commutator_repeatList_aux (ht : t ≠ 0) (h : Neighbours v l) (hu : u ≠ []) {k : ℕ}
    (h1 : S.W v * S.φ * S.W u = S.W l * (S.ψ * S.W l) ^ k)
    (h2 : ∀ m, S.close (S.close' ((S.W₁ l * S.ρ₁) ^ m * (S.T' * S.W₁ v * S.W₂ u))) =
      t⁻¹ • S.close (S.close' ((S.W₁ l * S.ρ₁) ^ m * (S.W₁ u * S.W₂ v))) +
        (t⁻¹ - 1) • (t • (S.diag l m k - S.term l m k) -
          (q * t) • (S.diag l m k - S.term l (m + k) 0)))
    (h3 : S.W u * S.ψ * S.W v = S.W l * (S.φ * S.W l) ^ k) (n : ℕ) :
    S.D (repeatList l u n) * S.D v - S.D v * S.D (repeatList l u n) =
      -((1 - q) * (1 - t)) • S.diagonal 1 l (n + k) := by
  have h4 := S.close_close'_T' ht h hu h1 h2 n 0
  have h5 (M : Module.End K V₂) : S.close (S.close' (S.T' * M)) = S.close (S.close' M) := by
    rw [← S.close_close'_T_mul, ← mul_assoc, S.T_mul_T' ht, one_mul]
  rw [pow_zero, one_mul, one_mul, mul_assoc, h5, zero_add] at h4
  have h6 := S.D_mul_D ht v (repeatList l u n)
  have h7 := S.D_mul_D ht (repeatList l u n) v
  have h8 : S.D (repeatList l u n) * S.D v = _ := S.close_mul_close _ _
  have h9 : S.W (repeatList l u n) * S.ψ * S.W v = S.W l * (S.φ * S.W l) ^ (n + k) := by
    rw [S.W_repeatList h.ne_nil.2 hu, mul_assoc, mul_assoc, ← mul_assoc (S.W u), h3, pow_add,
      ← mul_assoc, mul_pow_mul, mul_assoc]
  have h10 : S.diagonal 1 l (n + k) = S.diag l 0 (n + k) := by simp [diagonal, diag]
  have h11 (m : ℕ) : S.close (S.W l * (S.ψ * S.W l) ^ m) = S.term l 0 m := by
    rw [term, pow_zero, mul_one]
  have h12 (m : ℕ) : S.close (S.W l * (S.φ * S.W l) ^ m) = S.term l m 0 := by
    rw [term, pow_zero, mul_one]
  rw [S.W_mul_φ_mul_W_repeatList h hu h1, h4, h11] at h6
  rw [h9, h12] at h8
  rw [h10]
  linear_combination (norm := skip) -h6 + t⁻¹ • h7 - (t⁻¹ * (1 - t)) • h8
  match_scalars <;> field_simp <;> ring

end Repeat

/-- The commutator of the operators for the lists `v` and `vw ⋯ vw w`, for neighbours `v`, `w`. -/
theorem commutator_repeatList (ht : t ≠ 0) {v w : List ℤ} (h : Neighbours v w) (n : ℕ) :
    S.D (repeatList (v ++ w) w n) * S.D v - S.D v * S.D (repeatList (v ++ w) w n) =
      -((1 - q) * (1 - t)) • S.diagonal 1 (v ++ w) n := by
  refine S.commutator_repeatList_aux ht h.left h.ne_nil.2 (k := 0) ?_ (fun m => ?_) ?_ n
  · rw [pow_zero, mul_one, S.W_append h.ne_nil.1 h.ne_nil.2]
  · rw [S.T'_mul_W₁_mul_W₂ ht h, mul_smul_comm, map_smul, map_smul, ← mul_assoc,
      close_close'_mul_T]
    simp [diag]
  · rw [pow_zero, mul_one, S.W_mul_ψ_mul_W h, S.W_append h.ne_nil.1 h.ne_nil.2]

theorem T_mul_z₂ (ht : t ≠ 0) : S.T * S.z₂ = (1 - t) • (S.z₂ : Module.End K V₂) + S.z₁ * S.T := by
  rw [← (IsUnit.mk0 t ht).smul_left_cancel, ← mul_smul_comm, ← S.T_z₁_T, ← mul_assoc, ← mul_assoc,
    S.T_mul_T, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, S.T_z₁_T]
  simp only [smul_mul_assoc, one_mul]
  module

/-- The commutator of the operators for the lists `(m - 1)` and `(m, …, m, m + 1)`. -/
theorem commutator_repeatList_singleton (ht : t ≠ 0) (m : ℤ) (n : ℕ) :
    S.D (repeatList [m] [m + 1] n) * S.D [m - 1] - S.D [m - 1] * S.D (repeatList [m] [m + 1] n) =
      -((1 - q) * (1 - t)) • S.diagonal 1 [m] (n + 1) := by
  have h : Neighbours [m - 1] [m] := by simpa using Neighbours.base (m - 1)
  refine S.commutator_repeatList_aux ht h (by simp) (k := 1) ?_ (fun i => ?_) ?_ n
  · simp only [W, ψ, word_singleton, pow_one]
    rw [zpow_sub_one, add_comm, zpow_one_add, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]
  · have h1 : S.T' * S.W₁ [m - 1] * S.W₂ [m + 1] = t⁻¹ • (S.W₁ [m + 1] * S.W₂ [m - 1] * S.T) +
        (t⁻¹ - 1) • (S.W₁ [m] * S.W₂ [m]) := by
      have h2 : S.W₂ [m + 1] = S.W₂ [m] * S.z₂ := by
        simp only [W₂, word_singleton, zpow_add_one, Units.val_mul]
      have h3 : S.W₁ [m + 1] = S.W₁ [m] * S.z₁ := by
        simp only [W₁, word_singleton, zpow_add_one, Units.val_mul]
      have h4 : S.W₂ [m] = S.W₂ [m - 1] * S.z₂ := by
        simp only [W₂, word_singleton, zpow_sub_one, Units.val_mul, mul_assoc, Units.inv_mul,
          mul_one]
      have h5 : S.W₂ [m - 1] * S.z₁ = S.z₁ * S.W₂ [m - 1] :=
        congrArg Units.val (Commute.zpow_left (show Commute S.z₂ S.z₁ from S.z₁_z₂.symm) _).eq
      rw [h2, ← mul_assoc, S.T'_mul_W₁_mul_W₂ ht h, smul_mul_assoc, mul_assoc _ S.T, S.T_mul_z₂ ht,
        mul_add, mul_smul_comm, mul_assoc _ (S.W₂ _) S.z₂.val, ← h4, ← mul_assoc _ S.z₁.val,
        mul_assoc _ (S.W₂ _), h5, h3, ← mul_assoc]
      match_scalars <;> field_simp
    have h2 := S.close_close'_repeatList ht h.ne_nil.2 (n := 0) (w := [m]) (by simp) i
    rw [h1, mul_add, mul_smul_comm, mul_smul_comm, map_add, map_add, map_smul, map_smul, map_smul,
      map_smul, h2, ← mul_assoc, close_close'_mul_T, diag_succ]
    simp only [diag, Nat.antidiagonal_zero, sum_singleton, zero_add, add_zero]
    module
  · calc ↑(S.z ^ (m + 1)) * S.ψ * ↑(S.z ^ (m - 1)) =
          ↑(S.z ^ (m + 1) * S.z⁻¹) * S.φ * ↑(S.z * S.z ^ (m - 1)) := by
          simp only [ψ, Units.val_mul, mul_assoc]
      _ = _ := by
          rw [← zpow_sub_one, ← zpow_one_add, add_sub_cancel_right, add_sub_cancel, pow_one,
            ← mul_assoc]
          rfl

/-! ### Recursions for the multiples -/

/-- The operator that adds the boxes of the list `l` again and again, `n` times. -/
def H (l : List ℤ) : ℕ → Module.End K V₀
  | 0 => 1
  | n + 1 => S.term l n 0

theorem H_succ {l : List ℤ} (hl : l ≠ []) (n : ℕ) : S.H l (n + 1) = S.D (repeatList l l n) := by
  rw [H, term, pow_zero, mul_one, D, S.W_repeatList hl hl, mul_pow_mul]

/-- The sum `S.diagonal c l n`, after `m` more times the boxes of the list. -/
private def diagonalMul (c : K) (l : List ℤ) (n m : ℕ) : Module.End K V₀ :=
  ∑ p ∈ antidiagonal n, c ^ p.2 •
    S.close (S.W l * (S.φ * S.W l) ^ p.1 * (S.ψ * S.W l) ^ p.2 * (S.φ * S.W l) ^ m)

private theorem diagonal_mul_term {c w : K} (h : c * w = q * t) (l : List ℤ) (n m : ℕ) :
    S.diagonal c l n * S.term l m 0 = S.diagonalMul c l n (m + 1) -
      w • S.diagonalMul c l (n + 1) m + w • S.term l (n + m + 1) 0 := by
  have h1 (i j : ℕ) : S.term l i j * S.term l m 0 =
      S.close (S.W l * (S.φ * S.W l) ^ i * (S.ψ * S.W l) ^ j * (S.φ * S.W l) ^ (m + 1)) -
        (c * w) • S.close (S.W l * (S.φ * S.W l) ^ i * (S.ψ * S.W l) ^ (j + 1) *
          (S.φ * S.W l) ^ m) := by
    rw [term, term, close_mul_close, h, pow_zero, mul_one, pow_succ' _ m, pow_succ _ j]
    simp only [mul_assoc]
  have h2 : S.diagonalMul c l (n + 1) m = S.term l (n + m + 1) 0 +
      ∑ p ∈ antidiagonal n, c ^ (p.2 + 1) • S.close (S.W l * (S.φ * S.W l) ^ p.1 *
        (S.ψ * S.W l) ^ (p.2 + 1) * (S.φ * S.W l) ^ m) := by
    rw [diagonalMul, Nat.sum_antidiagonal_succ', pow_zero, one_smul, pow_zero, mul_one, term,
      pow_zero, mul_one, mul_assoc, ← pow_add, add_right_comm]
  rw [h2, diagonal, sum_mul, diagonalMul, smul_add, smul_sum]
  simp only [smul_mul_assoc, h1, smul_sub, sum_sub_distrib, smul_smul]
  have h3 (j : ℕ) : c ^ j * (c * w) = w * c ^ (j + 1) := by ring
  simp only [h3]
  abel

/-- The recursions for the multiples of a list: for `c = 1` the sums `S.diagonal c l` come from the
commutators, for `w = 1` they are the operators for the multiples. -/
theorem sum_diagonal_mul_H {c w : K} (h : c * w = q * t) (l : List ℤ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, w ^ p.1 • (S.diagonal c l p.1 * S.H l p.2) =
      (∑ i ∈ range (n + 1), w ^ i) • S.H l (n + 1) := by
  have h0 (n : ℕ) : S.diagonalMul c l n 0 = S.diagonal c l n := by
    simp only [diagonalMul, diagonal, term, pow_zero, mul_one]
  have h1 (n m : ℕ) : ∑ p ∈ antidiagonal n, w ^ p.1 • (S.diagonal c l p.1 * S.term l (p.2 + m) 0) =
      (∑ i ∈ range (n + 2), w ^ i) • S.term l (n + m + 1) 0 -
        w ^ (n + 1) • S.diagonalMul c l (n + 1) m := by
    induction n generalizing m with
    | zero =>
      have h2 : S.diagonalMul c l 0 (m + 1) = S.term l (m + 1) 0 := by
        simp [diagonalMul, term]
      simp only [Nat.antidiagonal_zero, sum_singleton, S.diagonal_mul_term h, zero_add, h2,
        sum_range_succ, sum_range_zero]
      module
    | succ n ih =>
      rw [Nat.sum_antidiagonal_succ', S.diagonal_mul_term h, sum_range_succ _ (n + 2)]
      have h3 := ih (m + 1)
      simp only [add_assoc, add_comm 1 m, zero_add] at h3 ⊢
      rw [h3]
      module
  cases n with
  | zero => simp [diagonal, H]
  | succ n =>
    rw [Nat.sum_antidiagonal_succ']
    simp only [H]
    rw [← h0, mul_one]
    have := h1 n 0
    simp only [add_zero] at this
    rw [this, add_sub_cancel]

end FlagSystem

end FurtherNotions.HilbertAction

end
