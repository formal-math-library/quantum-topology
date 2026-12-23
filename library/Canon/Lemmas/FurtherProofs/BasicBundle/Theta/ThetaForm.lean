/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.WordFrames
import Canon.Lemmas.FurtherProofs.VerlindeLoops.Basic

/-!
# The theta function of a representation

A representation of a Lie algebra by traceless matrices, whose trace form is the multiple `ℓ` of the
form, gives a vacuum of level `ℓ`: a linear form on the vacuum module, which is killed by the loops
with values in an algebra `A` of series that preserves the complement of the power series.  At the
products of exponentials of root loops it is the determinant of the word of these loops in the
representation.

## Main results

* `BasicBundle.Theta.trace_eq_zero_of_isSimple`: representations of simple algebras are traceless.
* `BasicBundle.Theta.exists_thetaForm`: the vacuum.
-/

noncomputable section

open Function PowerSeries LaszloTheta Module.End
open scoped TensorProduct
open LieAlgebra LieAlgebra.AffineLaurent

attribute [local instance 100] LieRing.ofAssociativeRing

namespace BasicBundle.Theta

section Loops

variable {b : Type*} [Fintype b] {wt : b → ℕ} {A : Matrix b b ℂ}

/-- A matrix that raises weights is traceless. -/
theorem trace_eq_zero_of_raises (hA : ∀ i j, A i j ≠ 0 → wt j < wt i) : A.trace = 0 :=
  Finset.sum_eq_zero fun i _ => by
    by_contra h
    exact lt_irrefl _ (hA i i h)

variable [DecidableEq b]

/-- The loops of a matrix that raises weights raise weights. -/
theorem isRaisingLoop_matrixLoop (hA : ∀ i j, A i j ≠ 0 → wt j < wt i) {f : LaurentSeries ℂ}
    {r : ℕ} (hf : ∀ k < -(r : ℤ), f.coeff k = 0) : IsRaisingLoop wt r (matrixLoop f A) where
  map_mem := (isLoopMap_matrixLoop hf (trace_eq_zero_of_raises hA)).map_mem
  raises a v hv i hi := by
    rw [matrixLoop_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : A i j = 0
    · rw [h, map_zero, zero_mul, zero_mul]
    · rw [hv j (by have := hA i j h; omega), mul_zero]

/-- The powers of a loop. -/
theorem matrixLoop_pow (f : LaurentSeries ℂ) (A : Matrix b b ℂ) (k : ℕ) :
    matrixLoop f A ^ k = matrixLoop (f ^ k) (A ^ k) := by
  induction k with
  | zero =>
    refine LinearMap.ext fun v => funext fun i => ?_
    rw [pow_zero, pow_zero, pow_zero, Module.End.one_apply, matrixLoop_apply,
      Finset.sum_eq_single i (fun j _ hj => by
        rw [Matrix.one_apply_ne' hj, map_zero, zero_mul, zero_mul])
        fun h => absurd (Finset.mem_univ i) h, Matrix.one_apply_eq, map_one, one_mul, one_mul]
  | succ k ih => rw [pow_succ, ih, pow_succ, pow_succ, ← matrixLoop_comp]; rfl

/-- The exponential of a matrix times a series on vectors. -/
theorem expMatrix_mulVec {d : ℕ} (hA : A ^ d = 0) (f : LaurentSeries ℂ) (v : b → LaurentSeries ℂ) :
    (expMatrix A f).mulVec v = truncExp (matrixLoop f A) d v := by
  rw [expMatrix_eq_sum hA, truncExp_apply, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [matrixLoop_pow]
  funext i
  change ∑ j, f ^ k * HahnSeries.C ((k.factorial : ℂ)⁻¹ * (A ^ k) i j) * v j =
    (k.factorial : ℂ)⁻¹ • ∑ j, HahnSeries.C ((A ^ k) i j) * f ^ k * v j
  rw [← HahnSeries.C_mul_eq_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]
  ring

end Loops

/-- The representations of a simple Lie algebra are traceless. -/
theorem trace_eq_zero_of_isSimple {g b : Type*} [LieRing g] [LieAlgebra ℂ g]
    [LieAlgebra.IsSimple ℂ g] [Fintype b] [DecidableEq b] (τ : g →ₗ⁅ℂ⁆ Matrix b b ℂ) (x : g) :
    (τ x).trace = 0 := by
  have h (x y : g) : (τ ⁅x, y⁆).trace = 0 := by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, Matrix.trace_sub,
      Matrix.trace_mul_comm, sub_self]
  let I : LieIdeal ℂ g :=
    { LinearMap.ker (Matrix.traceLinearMap b ℂ ℂ ∘ₗ τ.toLinearMap) with
      lie_mem := fun {x y} _ => h x y }
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with hI | hI
  · refine absurd ⟨fun x y => ?_⟩ (LieAlgebra.IsSimple.non_abelian ℂ (L := g))
    have hxy : ⁅x, y⁆ ∈ I := h x y
    rwa [hI, LieSubmodule.mem_bot] at hxy
  · have hx : x ∈ I := by rw [hI]; exact LieSubmodule.mem_top x
    exact hx

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {b : Type} [Fintype b] [DecidableEq b]

/-- **The vacuum of a representation.** -/
theorem exists_thetaForm {M : Type} [AddCommGroup M] [Module ℂ M]
    (ρ : LevelModule hκ hκs ℓ M) (v₀ : M) {J : Type*} (E : J → g)
    (huniv : ∀ {N : Type} [AddCommGroup N] [Module ℂ N] (π : LevelModule hκ hκs ℓ N) (w : N),
      (∀ (f : LaurentSeries ℂ) (x : g), (∀ k < 0, f.coeff k = 0) →
        π.toLieHom (loop hκ hκs (f ⊗ₜ x)) w = 0) →
      (∀ j, ∃ k, (π.toLieHom (loop hκ hκs (HahnSeries.single (-1) 1 ⊗ₜ E j)) ^ k) w = 0) →
      ∃ G : M →ₗ[ℂ] N, G v₀ = w ∧ ∀ u y, G (ρ.toLieHom u y) = π.toLieHom u (G y))
    (τ : g →ₗ⁅ℂ⁆ Matrix b b ℂ) (hτ : ∀ x, (τ x).trace = 0)
    (htr : ∀ x y, (τ x * τ y).trace = κ x y * ℓ)
    (hE : ∀ j, ∃ wt : b → ℕ, ∀ a c, τ (E j) a c ≠ 0 → wt c < wt a) (q : ℕ → ℂ⟦X⟧)
    (A : Subalgebra ℂ (LaurentSeries ℂ))
    (hA : ∀ f ∈ A, ∀ n : ℕ, regularPart q (f * (HahnSeries.single (-(n : ℤ) - 1) 1 -
      (q n : LaurentSeries ℂ))) = 0) :
    ∃ ψ ∈ vacua ρ A, ∀ (d r p : ℕ), 2 * (d * r) ≤ p → ∀ (w : List (LaurentSeries ℂ × g))
      (w' : List (Matrix b b (LaurentSeries ℂ))ˣ),
      (∀ x ∈ w, (∃ wt : b → ℕ, (∀ i, wt i < d) ∧ ∀ i j, τ x.2 i j ≠ 0 → wt j < wt i) ∧
        (∀ k < -(r : ℤ), x.1.coeff k = 0) ∧
        ∀ y, ∃ k, (ρ.toLieHom (loop hκ hκs (x.1 ⊗ₜ x.2)) ^ k) y = 0) →
      w'.map Units.val = w.map (fun x => expMatrix (τ x.2) x.1) →
      HasDet (twistedCorner q p w') (ψ (w.foldr (fun x v =>
        expSum (k := ℂ) (ρ.toLieHom (loop hκ hκs (x.1 ⊗ₜ x.2))) v) v₀)) := by
  obtain ⟨π, hπ⟩ := exists_traceModule (b := b) hτ hκ hκs htr
  have h0 : IsStandardFrom 0 (standardFrame : ℕ × b → b → LaurentSeries ℂ) := fun _ _ => rfl
  let ev : Module.Dual ℂ (frameForms b) :=
    { toFun := fun α => α.1 standardFrame
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπpow (f : LaurentSeries ℂ) (x : g) (k : ℕ) (ξ : Module.Dual ℂ (frameForms b))
      (α : frameForms b) : (π.toLieHom (loop hκ hκs (f ⊗ₜ x)) ^ k) ξ α =
        ξ ((matrixAction hτ f x ^ k) α) := by
    induction k generalizing α with
    | zero => rfl
    | succ k ih => rw [pow_succ', Module.End.mul_apply, hπ, ih, pow_succ, Module.End.mul_apply]
  obtain ⟨G, hG, hGρ⟩ := huniv π ev
    (fun f x hf => LinearMap.ext fun α => by
      rw [hπ]
      exact matrixAction_apply hτ (q := 0) (by simpa using hf) x α h0 le_rfl)
    (fun j => by
      obtain ⟨wt, hwt⟩ := hE j
      have hX := isRaisingLoop_matrixLoop hwt (f := HahnSeries.single (-1) 1) (r := 1)
        fun k hk => HahnSeries.coeff_single_of_ne (by omega)
      obtain ⟨N, hN⟩ := hX.exists_frameAction_pow_eq_zero (d := Finset.univ.sup wt + 1)
        (fun i => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))) h0
      refine ⟨N, LinearMap.ext fun α => ?_⟩
      rw [hπpow, matrixAction, frameAction_congr rfl _ hX.isLoopMap]
      exact hN N le_rfl α)
  refine ⟨G.flip (projectionForm b q), fun f hf x y => ?_, ?_⟩
  · rw [LinearMap.flip_apply, hGρ, hπ, matrixAction_projectionForm hτ (hA f hf), map_zero]
  intro d r p hp w w' hw hw'
  have hinv : ∀ a ∈ w', ∀ i j, ((-p : ℤ) : WithTop ℤ) ≤
      (((a⁻¹ : (Matrix b b (LaurentSeries ℂ))ˣ) : Matrix b b (LaurentSeries ℂ)) i j).orderTop := by
    intro a ha i j
    obtain ⟨x, hx, hxa⟩ := List.mem_map.1 (hw' ▸ List.mem_map_of_mem (f := Units.val) ha)
    obtain ⟨⟨wt, hd, hwt⟩, hr, -⟩ := hw x hx
    have hpow := pow_eq_zero_of_raises hwt hd
    rw [Units.inv_eq_of_mul_eq_one_right (a := expMatrix (τ x.2) (-x.1)) (by
      rw [← hxa, expMatrix_mul_expMatrix_neg ⟨d, hpow⟩])]
    refine le_trans ?_ (le_orderTop_expMatrix hpow (p := r)
      (HahnSeries.le_orderTop_iff_forall.2 fun k hk => ?_) i j)
    · rw [WithTop.coe_le_coe, neg_le_neg_iff]
      exact_mod_cast (Nat.le_mul_of_pos_left _ two_pos).trans hp
    · rw [HahnSeries.coeff_neg, hr k (by exact_mod_cast hk), neg_zero]
  suffices key : ∀ α, G (w.foldr (fun x v =>
      expSum (k := ℂ) (ρ.toLieHom (loop hκ hκs (x.1 ⊗ₜ x.2))) v) v₀) α =
        α.1 (wordFrame q p w') by
    rw [LinearMap.flip_apply, key]
    exact hasDet_projectionForm hinv
  induction w generalizing w' with
  | nil =>
    obtain rfl := List.map_eq_nil_iff.1 hw'
    intro α
    rw [List.foldr_nil, hG]
    refine congrArg α.1 (funext fun k => ?_)
    exact (laurentVector_single k).symm.trans (Matrix.one_mulVec _).symm
  | cons x w ih =>
    obtain ⟨a, w', rfl, ha, hw'⟩ := List.map_eq_cons_iff.1 hw'
    obtain ⟨⟨⟨wt, hd, hwt⟩, hr, hnil⟩, hw⟩ := List.forall_mem_cons.1 hw
    obtain ⟨hinva, hinv⟩ := List.forall_mem_cons.1 hinv
    have hX := isRaisingLoop_matrixLoop hwt hr
    have ih := ih w' hw hw' hinv
    intro α
    rw [List.foldr_cons]
    set y := w.foldr (fun x v => expSum (k := ℂ) (ρ.toLieHom (loop hκ hκs (x.1 ⊗ₜ x.2))) v) v₀
    obtain ⟨N, hN⟩ := hnil y
    have hval (k : ℕ) (α) : G ((ρ.toLieHom (loop hκ hκs (x.1 ⊗ₜ x.2)) ^ k) y) α =
        ((frameAction hX.isLoopMap ^ k) α).1 (wordFrame q p w') := by
      have h : G ((ρ.toLieHom (loop hκ hκs (x.1 ⊗ₜ x.2)) ^ k) y) =
          (π.toLieHom (loop hκ hκs (x.1 ⊗ₜ x.2)) ^ k) (G y) := by
        clear hN
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', Module.End.mul_apply, hGρ, ih, pow_succ', Module.End.mul_apply]
      rw [h, hπpow, ih, matrixAction, frameAction_congr rfl _ hX.isLoopMap]
    rw [expSum_eq_sum hN, map_sum, LinearMap.sum_apply,
      wordFrame_cons hinv (fun v => by
        rw [ha]
        exact expMatrix_mulVec (pow_eq_zero_of_raises hwt hd) x.1 v) hinva,
      ← hX.sum_frameAction_pow hd α (isStandardFrom_wordFrame hinv) (N := N) (by
        rw [add_one_mul]
        omega) fun k hk => ?_]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, LinearMap.smul_apply, hval, smul_eq_mul]
    · rw [← hval, pow_apply_eq_zero_of_le hN hk, map_zero, LinearMap.zero_apply]

end BasicBundle.Theta
