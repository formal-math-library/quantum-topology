/-
The module of free fermions over affine sl(N).
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.LevelModule
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.Loops

/-!
# Free fermions as a module of affine `sl(N)`

The loops of traceless matrices act on the forms on the frames of `r × N` matrices of Laurent
series, and the dual space is a module of level `r` of the affine Lie algebra.

## Main definitions

* `LaszloTheta.loopAction`: the action of a loop.

## Main results

* `LaszloTheta.loopAction_commutator`: the commutator of two loops.
* `LaszloTheta.exists_fermionModule`: the module of level `r`.
-/

noncomputable section

open Function
open scoped TensorProduct
open CFT LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloTheta

variable {N r : ℕ}

/-- The loop `f ⊗ x` as a matrix of Laurent series. -/
def tensorMatrix (f : LaurentSeries ℂ) (x : sl (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) (LaurentSeries ℂ) :=
  x.1.map fun a => a • f

theorem tensorMatrix_apply (f : LaurentSeries ℂ) (x : sl (Fin N) ℂ) (i j : Fin N) :
    tensorMatrix f x i j = HahnSeries.C (x.1 i j) * f :=
  HahnSeries.C_mul_eq_smul.symm

theorem coeff_tensorMatrix_eq_zero {f : LaurentSeries ℂ} {q : ℤ} (hf : ∀ k < q, f.coeff k = 0)
    (x : sl (Fin N) ℂ) (i j : Fin N) (k : ℤ) (hk : k < q) : (tensorMatrix f x i j).coeff k = 0 := by
  change x.1 i j • f.coeff k = 0
  rw [hf k hk, smul_zero]

theorem isLoopMap_tensorMatrix {f : LaurentSeries ℂ} {q : ℕ} (hf : ∀ k < -(q : ℤ), f.coeff k = 0)
    (x : sl (Fin N) ℂ) : IsLoopMap q (rowsMul r (tensorMatrix f x)) := by
  refine isLoopMap_rowsMul (coeff_tensorMatrix_eq_zero hf x) ?_
  have h : ∑ i, x.1 i i = 0 := x.2
  rw [Matrix.trace, HahnSeries.coeff_sum]
  exact (Finset.sum_mul _ _ (f.coeff 0)).symm.trans (by rw [h, zero_mul])

/-- The action of the loop `f ⊗ x` on the forms on frames. -/
def loopAction (f : LaurentSeries ℂ) (x : sl (Fin N) ℂ) :
    Module.End ℂ (frameForms (Fin r × Fin N)) :=
  frameAction (isLoopMap_tensorMatrix (fun _ => coeff_eq_zero_of_lt_neg f) x)

theorem loopAction_apply {f : LaurentSeries ℂ} {q : ℕ} (hf : ∀ k < -(q : ℤ), f.coeff k = 0)
    (x : sl (Fin N) ℂ) (α : frameForms (Fin r × Fin N))
    {u : ℕ × (Fin r × Fin N) → Fin r × Fin N → LaurentSeries ℂ} {n m : ℕ} (hu : IsStandardFrom n u)
    (hm : n + q ≤ m) : (loopAction f x α).1 u =
      ∑ k ∈ window _ m, α.1 (update u k (rowsMul r (tensorMatrix f x) (u k))) :=
  frameAction_apply (isLoopMap_tensorMatrix hf x) α hu hm

/-- The commutator of two loops of matrices. -/
theorem tensorMatrix_commutator (f h : LaurentSeries ℂ) (x y : sl (Fin N) ℂ) :
    tensorMatrix f x * tensorMatrix h y - tensorMatrix h y * tensorMatrix f x =
      tensorMatrix (f * h) ⁅x, y⁆ := by
  ext1 i j
  simp only [tensorMatrix, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, sl_bracket,
    ← HahnSeries.C_mul_eq_smul, map_sub, map_sum, map_mul, sub_mul, Finset.sum_mul]
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun l _ => by ring)
    (Finset.sum_congr rfl fun l _ => by ring)

/-- **The commutator of two loops on the forms on frames.** -/
theorem loopAction_commutator (f h : LaurentSeries ℂ) (x y : sl (Fin N) ℂ) :
    loopAction (r := r) h y * loopAction f x - loopAction f x * loopAction h y =
      loopAction (f * h) ⁅x, y⁆ +
        (LaurentSeries.residuePairing ℂ f h * slTraceForm N x y * (r : ℂ)) • 1 := by
  refine LinearMap.ext fun α => frameForms_ext fun n u hu => ?_
  set q := max (-f.order).toNat (-h.order).toNat
  have hf : ∀ k < -(q : ℤ), f.coeff k = 0 := fun k hk => coeff_eq_zero_of_lt_neg f (by omega)
  have hh : ∀ k < -(q : ℤ), h.coeff k = 0 := fun k hk => coeff_eq_zero_of_lt_neg h (by omega)
  have hfh : ∀ k < -((2 * q : ℕ) : ℤ), (f * h).coeff k = 0 := fun k hk =>
    Propagation.VanishesBelow.mul hf hh k (by push_cast at hk; omega)
  have hZ : rowsMul r (tensorMatrix f x) ∘ₗ rowsMul r (tensorMatrix h y) -
      rowsMul r (tensorMatrix h y) ∘ₗ rowsMul r (tensorMatrix f x) =
        rowsMul r (tensorMatrix (f * h) ⁅x, y⁆) := by
    rw [← rowsMul_mul, ← rowsMul_mul, ← rowsMul_sub, tensorMatrix_commutator]
  have hZ' := isLoopMap_tensorMatrix (r := r) hfh ⁅x, y⁆
  have key := frameAction_commutator (isLoopMap_tensorMatrix hf x) (isLoopMap_tensorMatrix hh y)
    (hZ ▸ hZ') α hu le_rfl (le_refl (n + 2 * q))
  have hsum : ∑ c, ∑ d, LaurentSeries.residuePairing ℂ (tensorMatrix f x c d)
      (tensorMatrix h y d c) = LaurentSeries.residuePairing ℂ f h * slTraceForm N x y := by
    rw [show slTraceForm N x y = (x.1 * y.1).trace from LieSubalgebra.matrixTraceForm_apply _ _ _]
    simp only [tensorMatrix, Matrix.map_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [frameAction_congr hZ _ hZ', windowCocycle_sub (by omega) (coeff_tensorMatrix_eq_zero hf x)
    (coeff_tensorMatrix_eq_zero hh y), hsum, mul_comm (r : ℂ)] at key
  exact key

variable (N r) in
/-- The action of the loops on the forms on frames, linear in both factors. -/
def loopActionHom : LaurentSeries ℂ →ₗ[ℂ] sl (Fin N) ℂ →ₗ[ℂ]
    Module.End ℂ (frameForms (Fin r × Fin N)) :=
  LinearMap.mk₂ ℂ loopAction
    (fun f f' x => frameAction_add (by
      refine LinearMap.ext fun v => funext fun k => ?_
      simp only [LinearMap.add_apply, Pi.add_apply, rowsMul_apply, tensorMatrix_apply, mul_add,
        add_mul, Finset.sum_add_distrib]) _ _ _)
    (fun c f x => frameAction_smul (by
      refine LinearMap.ext fun v => funext fun k => ?_
      simp only [LinearMap.smul_apply, Pi.smul_apply, rowsMul_apply, tensorMatrix_apply,
        ← HahnSeries.C_mul_eq_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring) _ _)
    (fun f x y => frameAction_add (by
      refine LinearMap.ext fun v => funext fun k => ?_
      simp only [LinearMap.add_apply, Pi.add_apply, rowsMul_apply, tensorMatrix_apply,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← add_mul, ← add_mul, ← map_add]; rfl) _ _ _)
    (fun c f x => frameAction_smul (by
      refine LinearMap.ext fun v => funext fun k => ?_
      simp only [LinearMap.smul_apply, Pi.smul_apply, rowsMul_apply, tensorMatrix_apply,
        ← HahnSeries.C_mul_eq_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← mul_assoc, ← mul_assoc, ← map_mul]; rfl) _ _)

variable (N r) in
/-- **The module of free fermions**: the dual space of the forms on frames is a module of level
`r` of the affine Lie algebra. -/
theorem exists_fermionModule : ∃ ρ : LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N)
    (r : ℂ) (Module.Dual ℂ (frameForms (Fin r × Fin N))), ∀ f x ξ α,
      ρ.toLieHom (loop _ _ (f ⊗ₜ x)) ξ α = ξ (loopAction f x α) := by
  obtain ⟨ρ, hρ⟩ := exists_levelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N)
    ((loopActionHom N r).compr₂ (Module.Dual.transpose (R := ℂ))) (ℓ := (r : ℂ)) fun f h x y => by
      have key := loopAction_commutator (r := r) f h x y
      refine LinearMap.ext fun ξ => LinearMap.ext fun α => ?_
      have h' := congrArg ξ (LinearMap.congr_fun key α)
      rw [LinearMap.sub_apply, map_sub, LinearMap.add_apply, map_add, LinearMap.smul_apply,
        map_smul] at h'
      exact h'
  exact ⟨ρ, fun f x ξ α => by rw [hρ]; rfl⟩

end LaszloTheta

end
