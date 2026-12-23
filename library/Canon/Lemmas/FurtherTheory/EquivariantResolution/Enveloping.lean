import Canon.MatrixFactorization.Equivariant.Commutator
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.Basis.Bilinear

/-!
# The enveloping algebra of the unipotent radicals

The Lie algebra `𝔫^ℓ` of tuples of strictly upper triangular matrices has the root vectors as a
basis.  A family of elements of an algebra with the commutation relations of the root vectors
extends to the enveloping algebra.

## Main definitions

* `FurtherTheory.EquivariantResolution.nilradical`: the Lie algebra `𝔫^ℓ`.
* `FurtherTheory.EquivariantResolution.IsRootFamily`: the commutation relations.
* `FurtherTheory.EquivariantResolution.liftRoots`: the extension to the enveloping algebra.
-/

noncomputable section

open MatrixFactorization

namespace FurtherTheory.EquivariantResolution

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n ℓ : ℕ}

/-- The Lie algebra `𝔫^ℓ`: tuples of `ℓ` strictly upper triangular matrices. -/
def nilradical (n ℓ : ℕ) : LieSubalgebra ℂ (Fin ℓ → Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | ∀ k i j, j ≤ i → A k i j = 0}
  add_mem' hA hB k i j h := by simp [hA k i j h, hB k i j h]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c A hA k i j h := by simp [hA k i j h]
  lie_mem' {A B} hA hB k i j h := by
    have h0 : ∀ {A B : Fin ℓ → Matrix (Fin n) (Fin n) ℂ}, (∀ k i j, j ≤ i → A k i j = 0) →
        (∀ k i j, j ≤ i → B k i j = 0) → (A k * B k) i j = 0 := fun hA hB => by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      rcases le_or_gt p i with hp | hp
      · rw [hA k i p hp, zero_mul]
      · rw [hB k p j (h.trans hp.le), mul_zero]
    rw [Ring.lie_def]
    simp [h0 hA hB, h0 hB hA]

/-- The root vector `E_{ij}` in one of the copies. -/
def rootVector (a : Root n ℓ) : nilradical n ℓ :=
  ⟨Pi.single a.copy (Matrix.single a.row a.col 1), fun k i j h => by
    by_cases hk : k = a.copy
    · subst hk
      have hne : ¬(a.row = i ∧ a.col = j) := fun e => not_lt.2 h (e.1 ▸ e.2 ▸ a.row_lt_col)
      simp [hne]
    · simp [hk]⟩

/-- The root vectors are a basis. -/
def rootBasis (n ℓ : ℕ) : Module.Basis (Root n ℓ) ℂ (nilradical n ℓ) :=
  Module.Basis.ofEquivFun
    { toFun := fun A a => A.1 a.copy a.row a.col
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun c => ⟨fun k i j => if h : i < j then c ⟨k, i, j, h⟩ else 0,
        fun k i j h => dif_neg (not_lt.2 h)⟩
      left_inv := fun A => Subtype.ext (funext fun k => by
        ext i j
        by_cases h : i < j
        · simp [h]
        · simp [h, A.2 k i j (not_lt.1 h)])
      right_inv := fun c => funext fun a => by simp [a.row_lt_col] }

theorem rootBasis_apply (a : Root n ℓ) : rootBasis n ℓ a = rootVector a := by
  refine (rootBasis n ℓ).repr.injective ?_
  rw [Module.Basis.repr_self]
  ext b
  show Finsupp.single a 1 b = (rootVector a).1 b.copy b.row b.col
  by_cases h : a = b
  · subst h
    simp [rootVector]
  · rw [Finsupp.single_eq_of_ne' h]
    by_cases hc : b.copy = a.copy
    · have hne : ¬(a.row = b.row ∧ a.col = b.col) := fun e => h (Root.ext' hc.symm e.1 e.2)
      simp [rootVector, hc, hne]
    · simp [rootVector, hc]

/-- The commutation relations of the root vectors, for a family of elements of an algebra. -/
def IsRootFamily {A : Type*} [Ring A] (x : Root n ℓ → A) : Prop :=
  ∀ a b, x a * x b - x b * x a =
    (if h : a.Composes b then x (a.comp b h) else 0) -
      (if h : b.Composes a then x (b.comp a h) else 0)

theorem rootVector_mul (a b : Root n ℓ) :
    (rootVector a).1 * (rootVector b).1 =
      if h : a.Composes b then (rootVector (a.comp b h)).1 else 0 := by
  funext k
  by_cases hk : k = a.copy
  · subst hk
    by_cases hc : a.copy = b.copy
    · by_cases hr : a.col = b.row
      · rw [dif_pos ⟨hc, hr⟩]
        simp [rootVector, hc, hr]
      · rw [dif_neg fun h => hr h.2]
        simp [rootVector, hc, Matrix.single_mul_single_of_ne _ _ _ _ hr]
    · rw [dif_neg fun h => hc h.1]
      simp [rootVector, hc]
  · split_ifs with h <;> simp [rootVector, hk]

theorem isRootFamily_rootVector : ∀ a b : Root n ℓ, ⁅rootVector a, rootVector b⁆ =
    (if h : a.Composes b then rootVector (a.comp b h) else 0) -
      (if h : b.Composes a then rootVector (b.comp a h) else 0) := by
  intro a b
  refine Subtype.ext ?_
  rw [LieSubalgebra.coe_bracket, Ring.lie_def, rootVector_mul, rootVector_mul]
  split_ifs <;> rfl

variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem constr_lie {x : Root n ℓ → A} (hx : IsRootFamily x) (u v : nilradical n ℓ) :
    (rootBasis n ℓ).constr ℂ x ⁅u, v⁆ =
      (rootBasis n ℓ).constr ℂ x u * (rootBasis n ℓ).constr ℂ x v -
        (rootBasis n ℓ).constr ℂ x v * (rootBasis n ℓ).constr ℂ x u := by
  have hb : ∀ a, (rootBasis n ℓ).constr ℂ x (rootVector a) = x a := fun a => by
    rw [← rootBasis_apply, Module.Basis.constr_basis]
  set f := (rootBasis n ℓ).constr ℂ x with hf
  suffices h : (LinearMap.mk₂ ℂ (fun u v : nilradical n ℓ => f ⁅u, v⁆) (by simp) (by simp)
      (by simp) (by simp)) = LinearMap.mk₂ ℂ (fun u v => f u * f v - f v * f u)
      (fun _ _ _ => by simp [add_mul, mul_add]; abel) (fun _ _ _ => by simp [smul_sub])
      (fun _ _ _ => by simp [add_mul, mul_add]; abel) (fun _ _ _ => by simp [smul_sub]) from
    LinearMap.congr_fun (LinearMap.congr_fun h u) v
  refine LinearMap.ext_basis (rootBasis n ℓ) (rootBasis n ℓ) fun a b => ?_
  simp only [LinearMap.mk₂_apply, rootBasis_apply, hb, isRootFamily_rootVector, map_sub]
  rw [hx a b]
  congr 1 <;> split_ifs <;> simp [hb]

/-- A family with the commutation relations of the root vectors, on the enveloping algebra. -/
def liftRoots (x : Root n ℓ → A) (hx : IsRootFamily x) :
    UniversalEnvelopingAlgebra ℂ (nilradical n ℓ) →ₐ[ℂ] A :=
  UniversalEnvelopingAlgebra.lift ℂ
    { (rootBasis n ℓ).constr ℂ x with map_lie' := fun {u v} => constr_lie hx u v }

/-- The enveloping algebra `U(𝔫^ℓ)`. -/
abbrev Env (n ℓ : ℕ) : Type :=
  UniversalEnvelopingAlgebra ℂ (nilradical n ℓ)

/-- A root vector in the enveloping algebra. -/
def envRoot (a : Root n ℓ) : Env n ℓ :=
  UniversalEnvelopingAlgebra.ι ℂ (rootVector a)

theorem isRootFamily_envRoot : IsRootFamily (envRoot (n := n) (ℓ := ℓ)) := by
  intro a b
  have h := (UniversalEnvelopingAlgebra.ι ℂ).map_lie (rootVector a) (rootVector b)
  rw [Ring.lie_def, isRootFamily_rootVector, map_sub] at h
  rw [envRoot, envRoot, ← h]
  congr 1 <;> split_ifs <;> simp [envRoot]

@[simp] theorem liftRoots_envRoot {x : Root n ℓ → A} (hx : IsRootFamily x) (a : Root n ℓ) :
    liftRoots x hx (envRoot a) = x a := by
  rw [envRoot, liftRoots, UniversalEnvelopingAlgebra.lift_ι_apply]
  show (rootBasis n ℓ).constr ℂ x (rootVector a) = x a
  rw [← rootBasis_apply, Module.Basis.constr_basis]

theorem envHom_ext {f g : Env n ℓ →ₐ[ℂ] A} (h : ∀ a, f (envRoot a) = g (envRoot a)) : f = g := by
  refine UniversalEnvelopingAlgebra.hom_ext ℂ (LieHom.ext fun v => ?_)
  show f (UniversalEnvelopingAlgebra.ι ℂ v) = g (UniversalEnvelopingAlgebra.ι ℂ v)
  have : f.toLinearMap ∘ₗ (UniversalEnvelopingAlgebra.ι ℂ).toLinearMap =
      g.toLinearMap ∘ₗ (UniversalEnvelopingAlgebra.ι ℂ).toLinearMap :=
    (rootBasis n ℓ).ext fun a => by
      rw [rootBasis_apply]
      exact h a
  exact LinearMap.congr_fun this v

theorem adjoin_range_envRoot : Algebra.adjoin ℂ (Set.range (envRoot (n := n) (ℓ := ℓ))) = ⊤ := by
  set B := Algebra.adjoin ℂ (Set.range (envRoot (n := n) (ℓ := ℓ))) with hB
  let x : Root n ℓ → B := fun a => ⟨envRoot a, Algebra.subset_adjoin ⟨a, rfl⟩⟩
  have hx : IsRootFamily x := fun a b => Subtype.ext (by
    have := isRootFamily_envRoot a b
    show envRoot a * envRoot b - envRoot b * envRoot a = _
    rw [this]
    rw [Subalgebra.coe_sub]
    congr 1 <;> split_ifs <;> rfl)
  have h : B.val.comp (liftRoots x hx) = AlgHom.id ℂ (Env n ℓ) := envHom_ext fun a => by
    simp [x]
  refine Algebra.eq_top_iff.2 fun u => ?_
  have : (liftRoots x hx u : Env n ℓ) = u := AlgHom.congr_fun h u
  exact this ▸ (liftRoots x hx u).2

/-- Induction on the enveloping algebra by multiplications with root vectors from the left. -/
theorem env_induction_left {P : Env n ℓ → Prop} (u : Env n ℓ) (one : P 1)
    (add : ∀ u v, P u → P v → P (u + v)) (smul : ∀ (c : ℂ) u, P u → P (c • u))
    (mul : ∀ a u, P u → P (envRoot a * u)) : P u := by
  suffices h : ∀ u : Env n ℓ, ∀ v, P v → P (u * v) by simpa using h u 1 one
  intro u
  have hu : u ∈ Algebra.adjoin ℂ (Set.range (envRoot (n := n) (ℓ := ℓ))) :=
    adjoin_range_envRoot (n := n) (ℓ := ℓ) ▸ Algebra.mem_top
  induction hu using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact mul a
  | algebraMap c => exact fun v hv => by rw [← Algebra.smul_def]; exact smul c v hv
  | add x y _ _ hx hy => exact fun v hv => by rw [add_mul]; exact add _ _ (hx v hv) (hy v hv)
  | mul x y _ _ hx hy => exact fun v hv => by rw [mul_assoc]; exact hx _ (hy v hv)

/-- Induction on the enveloping algebra by multiplications with root vectors from the right. -/
theorem env_induction_right {P : Env n ℓ → Prop} (u : Env n ℓ) (one : P 1)
    (add : ∀ u v, P u → P v → P (u + v)) (smul : ∀ (c : ℂ) u, P u → P (c • u))
    (mul : ∀ a u, P u → P (u * envRoot a)) : P u := by
  suffices h : ∀ u : Env n ℓ, ∀ v, P v → P (v * u) by simpa using h u 1 one
  intro u
  have hu : u ∈ Algebra.adjoin ℂ (Set.range (envRoot (n := n) (ℓ := ℓ))) :=
    adjoin_range_envRoot (n := n) (ℓ := ℓ) ▸ Algebra.mem_top
  induction hu using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact mul a
  | algebraMap c =>
    exact fun v hv => by rw [← Algebra.commutes, ← Algebra.smul_def]; exact smul c v hv
  | add x y _ _ hx hy => exact fun v hv => by rw [mul_add]; exact add _ _ (hx v hv) (hy v hv)
  | mul x y _ _ hx hy => exact fun v hv => by rw [← mul_assoc]; exact hy _ (hx v hv)

end FurtherTheory.EquivariantResolution
