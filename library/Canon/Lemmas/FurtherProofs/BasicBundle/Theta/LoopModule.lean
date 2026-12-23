/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.Commutator
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.CrossSum
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.LevelModule

/-!
# Loops of matrices on the forms on frames

A representation of a Lie algebra by traceless matrices lets the loops of the Lie algebra act on the
forms on frames.  The dual space is a module of the affine Lie algebra, whose level is the trace
form of the representation.

## Main definitions

* `LaszloTheta.matrixLoop`: the loop `f ⊗ A` on the vectors of Laurent series.
* `LaszloTheta.matrixAction`: its action on the forms on frames.

## Main results

* `LaszloTheta.matrixAction_commutator`: the commutator of two loops.
* `LaszloTheta.exists_traceModule`: the module of the affine Lie algebra.
-/

noncomputable section

open Function
open scoped TensorProduct
open CFT LieAlgebra LieAlgebra.AffineLaurent

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloTheta

variable {b : Type*} [Fintype b]

/-- The loop `f ⊗ A` on the vectors of Laurent series. -/
def matrixLoop (f : LaurentSeries ℂ) (A : Matrix b b ℂ) : Module.End ℂ (b → LaurentSeries ℂ) where
  toFun v i := ∑ j, HahnSeries.C (A i j) * f * v j
  map_add' v w := funext fun i => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := funext fun i => by
    rw [RingHom.id_apply, Pi.smul_apply, ← HahnSeries.C_mul_eq_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, ← HahnSeries.C_mul_eq_smul, mul_left_comm]

theorem matrixLoop_apply (f : LaurentSeries ℂ) (A : Matrix b b ℂ) (v : b → LaurentSeries ℂ)
    (i : b) : matrixLoop f A v i = ∑ j, HahnSeries.C (A i j) * f * v j :=
  rfl

/-- The product of two loops. -/
theorem matrixLoop_comp (f h : LaurentSeries ℂ) (A B : Matrix b b ℂ) :
    matrixLoop f A ∘ₗ matrixLoop h B = matrixLoop (f * h) (A * B) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [LinearMap.comp_apply, matrixLoop_apply, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul, map_sum, map_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem matrixLoop_sub (f : LaurentSeries ℂ) (A B : Matrix b b ℂ) :
    matrixLoop f (A - B) = matrixLoop f A - matrixLoop f B := by
  refine LinearMap.ext fun v => funext fun i => ?_
  rw [LinearMap.sub_apply, Pi.sub_apply]
  simp only [matrixLoop_apply, Matrix.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

variable [DecidableEq b]

/-- The entries of a loop on the standard vectors. -/
theorem coordinate_matrixLoop (f : LaurentSeries ℂ) (A : Matrix b b ℂ) (k l : ℕ × b) :
    coordinate k (matrixLoop f A (standardFrame l)) = A k.2 l.2 * f.coeff (k.1 - l.1) := by
  change (∑ j, HahnSeries.C (A k.2 j) * f * standardFrame l j).coeff k.1 = _
  rw [Finset.sum_eq_single l.2]
  · rw [standardFrame, Pi.single_eq_same, HahnSeries.C_mul_eq_smul]
    conv_lhs => rw [← sub_add_cancel (k.1 : ℤ) l.1]
    rw [HahnSeries.coeff_mul_single_add, mul_one]
    rfl
  · intro j _ hj
    rw [standardFrame, Pi.single_eq_of_ne hj, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **Loops of traceless matrices act on the forms on frames.** -/
theorem isLoopMap_matrixLoop {f : LaurentSeries ℂ} {q : ℕ} (hf : ∀ k < -(q : ℤ), f.coeff k = 0)
    {A : Matrix b b ℂ} (hA : A.trace = 0) : IsLoopMap q (matrixLoop f A) where
  map_mem n v hv i m hm := by
    rw [matrixLoop_apply, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [mul_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      Propagation.VanishesBelow.mul hf (hv j) m (by omega), smul_zero]
  sum_eq_zero j := by
    simp only [coordinate_matrixLoop, sub_self, ← Finset.sum_mul]
    exact mul_eq_zero_of_left hA _

/-- The scalar of two loops from the places on the two sides of a power. -/
theorem windowCocycle_matrixLoop (f h : LaurentSeries ℂ) (A B : Matrix b b ℂ) (m q : ℕ) :
    windowCocycle (matrixLoop f A) (matrixLoop h B) m (m + q) =
      (A * B).trace * crossSum f h m q := by
  have hsdiff : window b (m + q) \ window _ m = Finset.Ico m (m + q) ×ˢ Finset.univ := by
    ext l
    simp only [Finset.mem_sdiff, mem_window, Finset.mem_product, Finset.mem_Ico, Finset.mem_univ,
      and_true]
    omega
  rw [windowCocycle, hsdiff, window, Finset.sum_product]
  simp only [Finset.sum_product, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    coordinate_matrixLoop]
  rw [crossSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring

/-- The central charge: the scalar of two loops is the residue times the trace of the product. -/
theorem windowCocycle_sub_matrixLoop {f h : LaurentSeries ℂ} {m q : ℕ} (hm : q ≤ m)
    (hf : ∀ k < -(q : ℤ), f.coeff k = 0) (hh : ∀ k < -(q : ℤ), h.coeff k = 0)
    (A B : Matrix b b ℂ) :
    windowCocycle (matrixLoop h B) (matrixLoop f A) m (m + q) -
      windowCocycle (matrixLoop f A) (matrixLoop h B) m (m + q) =
        (A * B).trace * LaurentSeries.residuePairing ℂ f h := by
  rw [windowCocycle_matrixLoop, windowCocycle_matrixLoop, Matrix.trace_mul_comm B A, ← mul_sub,
    crossSum_sub hm hf hh]

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {τ : g →ₗ⁅ℂ⁆ Matrix b b ℂ}
  (hτ : ∀ x, (τ x).trace = 0)

/-- The action of the loop `f ⊗ x` on the forms on frames. -/
def matrixAction (f : LaurentSeries ℂ) (x : g) : Module.End ℂ (frameForms b) :=
  frameAction (isLoopMap_matrixLoop (fun _ => coeff_eq_zero_of_lt_neg f) (hτ x))

theorem matrixAction_apply {f : LaurentSeries ℂ} {q : ℕ} (hf : ∀ k < -(q : ℤ), f.coeff k = 0)
    (x : g) (α : frameForms b) {u : ℕ × b → b → LaurentSeries ℂ} {n m : ℕ}
    (hu : IsStandardFrom n u) (hm : n + q ≤ m) : (matrixAction hτ f x α).1 u =
      ∑ k ∈ window _ m, α.1 (update u k (matrixLoop f (τ x) (u k))) :=
  frameAction_apply (isLoopMap_matrixLoop hf (hτ x)) α hu hm

/-- **The commutator of two loops on the forms on frames.** -/
theorem matrixAction_commutator (f h : LaurentSeries ℂ) (x y : g) :
    matrixAction hτ h y * matrixAction hτ f x - matrixAction hτ f x * matrixAction hτ h y =
      matrixAction hτ (f * h) ⁅x, y⁆ +
        (LaurentSeries.residuePairing ℂ f h * (τ x * τ y).trace) • 1 := by
  refine LinearMap.ext fun α => frameForms_ext fun n u hu => ?_
  set q := max (-f.order).toNat (-h.order).toNat
  have hf : ∀ k < -(q : ℤ), f.coeff k = 0 := fun k hk => coeff_eq_zero_of_lt_neg f (by omega)
  have hh : ∀ k < -(q : ℤ), h.coeff k = 0 := fun k hk => coeff_eq_zero_of_lt_neg h (by omega)
  have hfh : ∀ k < -((2 * q : ℕ) : ℤ), (f * h).coeff k = 0 := fun k hk =>
    Propagation.VanishesBelow.mul hf hh k (by push_cast at hk; omega)
  have hZ : matrixLoop f (τ x) ∘ₗ matrixLoop h (τ y) - matrixLoop h (τ y) ∘ₗ matrixLoop f (τ x) =
      matrixLoop (f * h) (τ ⁅x, y⁆) := by
    rw [matrixLoop_comp, matrixLoop_comp, mul_comm h f, ← matrixLoop_sub, LieHom.map_lie,
      Ring.lie_def]
  have hZ' := isLoopMap_matrixLoop hfh (hτ ⁅x, y⁆)
  have hZ'' : IsLoopMap (2 * q) (matrixLoop f (τ x) ∘ₗ matrixLoop h (τ y) -
      matrixLoop h (τ y) ∘ₗ matrixLoop f (τ x)) := by rwa [hZ]
  have key := frameAction_commutator (isLoopMap_matrixLoop hf (hτ x))
    (isLoopMap_matrixLoop hh (hτ y)) hZ'' α hu le_rfl (le_refl (n + 2 * q))
  rw [frameAction_congr hZ _ hZ', windowCocycle_sub_matrixLoop (by omega) hf hh,
    mul_comm (τ x * τ y).trace] at key
  exact key

/-- The action of the loops on the forms on frames, linear in both factors. -/
def matrixActionHom : LaurentSeries ℂ →ₗ[ℂ] g →ₗ[ℂ] Module.End ℂ (frameForms b) :=
  LinearMap.mk₂ ℂ (matrixAction hτ)
    (fun f f' x => frameAction_add (by
      refine LinearMap.ext fun v => funext fun i => ?_
      simp only [LinearMap.add_apply, Pi.add_apply, matrixLoop_apply, mul_add, add_mul,
        Finset.sum_add_distrib]) _ _ _)
    (fun c f x => frameAction_smul (by
      refine LinearMap.ext fun v => funext fun i => ?_
      simp only [LinearMap.smul_apply, Pi.smul_apply, matrixLoop_apply, ← HahnSeries.C_mul_eq_smul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring) _ _)
    (fun f x y => frameAction_add (by
      refine LinearMap.ext fun v => funext fun i => ?_
      simp only [LinearMap.add_apply, Pi.add_apply, matrixLoop_apply, map_add, Matrix.add_apply,
        add_mul, Finset.sum_add_distrib]) _ _ _)
    (fun c f x => frameAction_smul (by
      refine LinearMap.ext fun v => funext fun i => ?_
      simp only [LinearMap.smul_apply, Pi.smul_apply, matrixLoop_apply, map_smul,
        Matrix.smul_apply, smul_eq_mul, map_mul, ← HahnSeries.C_mul_eq_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring) _ _)

/-- **The dual of the forms on frames** is a module of the affine Lie algebra, of the level at which
the trace form of the representation is the multiple of the form. -/
theorem exists_traceModule {κ : LinearMap.BilinForm ℂ g} (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)
    {ℓ : ℂ} (h : ∀ x y, (τ x * τ y).trace = κ x y * ℓ) :
    ∃ ρ : LevelModule hκ hκs ℓ (Module.Dual ℂ (frameForms b)), ∀ f x ξ α,
      ρ.toLieHom (loop _ _ (f ⊗ₜ x)) ξ α = ξ (matrixAction hτ f x α) := by
  obtain ⟨ρ, hρ⟩ := exists_levelModule hκ hκs
    ((matrixActionHom hτ).compr₂ (Module.Dual.transpose (R := ℂ))) (ℓ := ℓ) fun f h' x y => by
      have key := matrixAction_commutator hτ f h' x y
      refine LinearMap.ext fun ξ => LinearMap.ext fun α => ?_
      have h1 := congrArg ξ (LinearMap.congr_fun key α)
      rw [LinearMap.sub_apply, map_sub, LinearMap.add_apply, map_add, LinearMap.smul_apply,
        map_smul, h, ← mul_assoc] at h1
      exact h1
  exact ⟨ρ, fun f x ξ α => by rw [hρ]; rfl⟩

end LaszloTheta

end
