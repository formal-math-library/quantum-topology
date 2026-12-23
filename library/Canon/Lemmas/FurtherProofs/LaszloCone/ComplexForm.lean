/-
The cup product of complex velocities at a tuple in SU(n).
-/
import Canon.Lemmas.FurtherProofs.LaszloCone.Complex

/-!
# The cup product of complex velocities

## Main results

* `LaszloCone.cup_sandwich`: matrices that commute with the tuple move through the cup product.
* `LaszloCone.cup_star`: the cup product of adjoint velocities.
* `LaszloCone.cup_swap`: the cup product of cocycles is antisymmetric.
* `LaszloCone.cup_coboundary`: an infinitesimal conjugation pairs to zero with the cocycles.
* `LaszloCone.exists_coboundary_of_cup`: only infinitesimal conjugations do.
-/

open Matrix FlatConnection FurtherTheory.Faithful Goldman
open scoped ComplexOrder

noncomputable section

namespace LaszloCone

variable {g n : ℕ} {a : Tuple g n} {A B : Matrix (Fin n) (Fin n) ℂ}
  {u v : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ}

/-- A matrix that commutes with a tuple commutes with its values at the words. -/
theorem commute_lift (hA : A ∈ Subalgebra.centralizer ℂ (letters a))
    (w : FreeGroup (Fin g × Fin 2)) : Commute (FreeGroup.lift a w).1 A := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of x =>
    rw [FreeGroup.lift_apply_of]
    exact hA _ ⟨x, Or.inl rfl⟩
  | inv_of x _ =>
    rw [map_inv, FreeGroup.lift_apply_of]
    exact hA _ ⟨x, Or.inr rfl⟩
  | mul x y hx hy =>
    rw [map_mul, Submonoid.coe_mul]
    exact hx.mul_left hy

/-- The adjoints of the values commute too. -/
theorem commute_star_lift (hA : A ∈ Subalgebra.centralizer ℂ (letters a))
    (w : FreeGroup (Fin g × Fin 2)) : Commute (star (FreeGroup.lift a w).1) A := by
  have h := commute_lift hA w⁻¹
  rw [map_inv] at h
  exact h

/-- Conjugations commute with the multiplications by matrices that commute with the tuple. -/
theorem wordAd_sandwich (hA : A ∈ Subalgebra.centralizer ℂ (letters a))
    (hB : B ∈ Subalgebra.centralizer ℂ (letters a)) (w : FreeGroup (Fin g × Fin 2))
    (X : Matrix (Fin n) (Fin n) ℂ) : wordAd a w (A * X * B) = A * wordAd a w X * B := by
  rw [wordAd_apply, wordAd_apply]
  have h1 := (commute_lift hA w).eq
  have h2 := (commute_star_lift hB w).eq
  calc (FreeGroup.lift a w).1 * (A * X * B) * star (FreeGroup.lift a w).1
      = (FreeGroup.lift a w).1 * A * X * (B * star (FreeGroup.lift a w).1) := by
        simp only [mul_assoc]
    _ = A * ((FreeGroup.lift a w).1 * X * star (FreeGroup.lift a w).1) * B := by
        rw [h1, ← h2]
        simp only [mul_assoc]

/-- The cocycle of a velocity multiplied by matrices that commute with the tuple. -/
theorem freeCocycle_sandwich (hA : A ∈ Subalgebra.centralizer ℂ (letters a))
    (hB : B ∈ Subalgebra.centralizer ℂ (letters a)) (w : FreeGroup (Fin g × Fin 2)) :
    freeCocycle a (sandwich A B u) w = A * freeCocycle a u w * B := by
  have h := eq_freeCocycle (a := a) (u := fun w => A * freeCocycle a u w * B) fun x y => by
    rw [freeCocycle_mul, mul_add, add_mul, wordAd_sandwich hA hB]
  exact ((congrFun h w).trans (congrArg (fun f => freeCocycle a f w) (funext fun s => by
    rw [freeCocycle_of, sandwich_apply]))).symm

/-- The product of a cocycle with matrices that commute with the tuple is a cocycle. -/
theorem sandwich_mem_cocycles (hA : A ∈ Subalgebra.centralizer ℂ (letters a))
    (hB : B ∈ Subalgebra.centralizer ℂ (letters a)) (hu : u ∈ cocycles a) :
    sandwich A B u ∈ cocycles a := by
  rw [mem_cocycles] at hu ⊢
  rw [freeCocycle_sandwich hA hB, hu, mul_zero, zero_mul]

/-- **Matrices that commute with the tuple move through the cup product.** -/
theorem cup_sandwich (hA : A ∈ Subalgebra.centralizer ℂ (letters a))
    (hB : B ∈ Subalgebra.centralizer ℂ (letters a)) :
    cup a (sandwich A B u) v = cup a u (sandwich B A v) := by
  rw [cup_apply, cup_apply]
  congr 1
  funext x y
  rw [freeCocycle_sandwich hA hB, freeCocycle_sandwich hB hA, wordAd_sandwich hB hA,
    traceForm_apply, traceForm_apply, mul_assoc, mul_assoc, trace_mul_comm]
  simp only [mul_assoc]

/-- The conjugation of an adjoint matrix. -/
theorem wordAd_star (w : FreeGroup (Fin g × Fin 2)) (X : Matrix (Fin n) (Fin n) ℂ) :
    wordAd a w (star X) = star (wordAd a w X) := by
  rw [wordAd_apply, wordAd_apply, star_mul, star_mul, star_star, mul_assoc]

/-- The cocycle of the adjoint velocity. -/
theorem freeCocycle_star (w : FreeGroup (Fin g × Fin 2)) :
    freeCocycle a (fun x => star (u x)) w = star (freeCocycle a u w) := by
  have h := eq_freeCocycle (a := a) (u := fun w => star (freeCocycle a u w)) fun x y => by
    rw [freeCocycle_mul, star_add, wordAd_star]
  exact ((congrFun h w).trans (congrArg (fun f => freeCocycle a f w) (funext fun s => by
    rw [freeCocycle_of]))).symm

/-- The adjoint of a cocycle is a cocycle. -/
theorem star_mem_cocycles (hu : u ∈ cocycles a) : (fun x => star (u x)) ∈ cocycles a := by
  rw [mem_cocycles] at hu ⊢
  rw [freeCocycle_star, hu, star_zero]

/-- **The cup product of adjoint velocities** is the conjugate number. -/
theorem cup_star : cup a (fun x => star (u x)) (fun x => star (v x)) = star (cup a u v) := by
  have h : ∀ x y, traceForm n (freeCocycle a (fun x => star (u x)) x)
      (wordAd a x (freeCocycle a (fun x => star (v x)) y)) =
        star (traceForm n (freeCocycle a u x) (wordAd a x (freeCocycle a v y))) := fun x y => by
    rw [freeCocycle_star, freeCocycle_star, wordAd_star, traceForm_apply, traceForm_apply,
      ← star_mul, star_eq_conjTranspose, trace_conjTranspose, trace_mul_comm]
  rw [cup_apply, cup_apply]
  simp only [h, handleSum, star_sum, star_add, star_sub]

/-- The sum over the handles of a function of the product minus its values at the factors. -/
theorem handleSum_coboundary {Γ M : Type*} [Group Γ] [AddCommGroup M] (b c : Fin g → Γ) {t : Γ → M}
    (h1 : t 1 = 0) :
    handleSum b c (fun x y => t (x * y) - t x - t y) = t (commutatorPrefix b c g) := by
  have key : ∀ i : Fin g,
      (t (commutatorPrefix b c i * b i) - t (commutatorPrefix b c i) - t (b i) +
        (t (commutatorPrefix b c i * b i * c i) - t (commutatorPrefix b c i * b i) - t (c i)) +
        (t (commutatorPrefix b c i * b i * c i * (b i)⁻¹) - t (commutatorPrefix b c i * b i * c i) -
          t (b i)⁻¹) +
        (t (commutatorPrefix b c i * b i * c i * (b i)⁻¹ * (c i)⁻¹) -
          t (commutatorPrefix b c i * b i * c i * (b i)⁻¹) - t (c i)⁻¹) -
        (t (b i * (b i)⁻¹) - t (b i) - t (b i)⁻¹) - (t (c i * (c i)⁻¹) - t (c i) - t (c i)⁻¹)) =
      t (commutatorPrefix b c ((i : ℕ) + 1)) - t (commutatorPrefix b c (i : ℕ)) := fun i => by
    rw [commutatorPrefix_succ, commutatorElement_def, mul_inv_cancel, mul_inv_cancel, h1]
    simp only [← mul_assoc]
    abel
  rw [handleSum, Finset.sum_congr rfl fun i _ => key i,
    ← Finset.sum_range
      (f := fun i => t (commutatorPrefix b c (i + 1)) - t (commutatorPrefix b c i)),
    Finset.sum_range_sub (fun i => t (commutatorPrefix b c i)), commutatorPrefix_zero, h1, sub_zero]

/-- The trace form is invariant under the conjugations. -/
theorem traceForm_wordAd (w : FreeGroup (Fin g × Fin 2)) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    traceForm n (wordAd a w X) (wordAd a w Y) = traceForm n X Y := by
  have h := su_star_mul (FreeGroup.lift a w)
  rw [wordAd_apply, wordAd_apply, traceForm_apply, traceForm_apply]
  calc Matrix.trace ((FreeGroup.lift a w).1 * X * star (FreeGroup.lift a w).1 *
        ((FreeGroup.lift a w).1 * Y * star (FreeGroup.lift a w).1))
      = Matrix.trace ((FreeGroup.lift a w).1 * (X * Y) * star (FreeGroup.lift a w).1) := by
        congr 1
        simp only [mul_assoc]
        rw [← mul_assoc (star _) (FreeGroup.lift a w).1, h, one_mul]
    _ = Matrix.trace (X * Y) := by rw [trace_mul_comm, ← mul_assoc, h, one_mul]

/-- The trace form is symmetric. -/
theorem traceForm_comm (X Y : Matrix (Fin n) (Fin n) ℂ) : traceForm n X Y = traceForm n Y X :=
  trace_mul_comm X Y

/-- A cocycle vanishes at the product of the commutators of the generators. -/
theorem freeCocycle_commutatorPrefix (hu : u ∈ cocycles a) :
    freeCocycle a u (commutatorPrefix handleA handleB g) = 0 := by
  rw [← mk_handleWord le_rfl, handleWord_self]
  exact hu

/-- **The cup product of cocycles is antisymmetric.** -/
theorem cup_swap (hu : u ∈ cocycles a) : cup a v u = -cup a u v := by
  rw [eq_neg_iff_add_eq_zero, cup_apply, cup_apply]
  have h0 := handleSum_coboundary (g := g) handleA handleB
    (t := fun x => traceForm n (freeCocycle a u x) (freeCocycle a v x)) (by
      rw [cocycle_one (freeCocycle_mul u), map_zero, LinearMap.zero_apply])
  rw [freeCocycle_commutatorPrefix hu, map_zero, LinearMap.zero_apply] at h0
  rw [← h0, handleSum, handleSum, handleSum, ← Finset.sum_add_distrib]
  have h : ∀ x y, traceForm n (freeCocycle a u (x * y)) (freeCocycle a v (x * y)) -
      traceForm n (freeCocycle a u x) (freeCocycle a v x) -
        traceForm n (freeCocycle a u y) (freeCocycle a v y) =
      traceForm n (freeCocycle a v x) (wordAd a x (freeCocycle a u y)) +
        traceForm n (freeCocycle a u x) (wordAd a x (freeCocycle a v y)) := fun x y => by
    rw [freeCocycle_mul, freeCocycle_mul]
    simp only [map_add, LinearMap.add_apply, traceForm_wordAd]
    rw [traceForm_comm (wordAd a x (freeCocycle a u y))]
    ring
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [h]
  ring

/-- The cocycle of an infinitesimal conjugation. -/
theorem freeCocycle_coboundary (Z : Matrix (Fin n) (Fin n) ℂ) (w : FreeGroup (Fin g × Fin 2)) :
    freeCocycle a (fun x => Z - wordAd a (FreeGroup.of x) Z) w = Z - wordAd a w Z := by
  have h := eq_freeCocycle (a := a) (u := fun w => Z - wordAd a w Z) fun x y => by
    rw [map_mul, Module.End.mul_apply, map_sub]
    abel
  exact (congrFun h w).symm

/-- **An infinitesimal conjugation pairs to zero with the cocycles.** -/
theorem cup_coboundary (Z : Matrix (Fin n) (Fin n) ℂ) (hv : v ∈ cocycles a) :
    cup a (fun x => Z - wordAd a (FreeGroup.of x) Z) v = 0 := by
  have h0 := handleSum_coboundary (g := g) handleA handleB
    (t := fun x => traceForm n Z (freeCocycle a v x)) (by
      rw [cocycle_one (freeCocycle_mul v), map_zero])
  rw [freeCocycle_commutatorPrefix hv, map_zero] at h0
  rw [cup_apply, ← h0]
  congr 1
  funext x y
  rw [freeCocycle_coboundary, freeCocycle_mul, map_sub, LinearMap.sub_apply, traceForm_wordAd,
    map_add]
  ring

/-- **Only infinitesimal conjugations pair to zero with all cocycles.** -/
theorem exists_coboundary_of_cup (h : ∀ v ∈ cocycles a, cup a u v = 0) :
    ∃ Z, u = fun x => Z - wordAd a (FreeGroup.of x) Z := by
  have hn' : ∀ X : Matrix (Fin n) (Fin n) ℂ, (∀ Y, traceForm n X Y = 0) → X = 0 := fun X hX =>
    trace_mul_conjTranspose_self_eq_zero_iff.1 (hX Xᴴ)
  have hn : (traceForm n).Nondegenerate :=
    ⟨hn', fun X hX => hn' X fun Y => (traceForm_comm X Y).trans (hX Y)⟩
  obtain ⟨z, hz⟩ := exists_coboundary_of_handleSum_cup_eq_zero (ρ := wordAd a)
    (B := traceForm n) traceForm_wordAd hn traceForm_comm (freeCocycle_mul u) (a := handleA)
    (b := handleB) fun ξ hξ => by
      let v : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ := fun x =>
        if x.2 = 0 then ξ.1 x.1 else ξ.2 x.1
      have hA : ∀ i, freeCocycle a v (handleA i) = ξ.1 i := fun i => freeCocycle_of v (i, 0)
      have hB : ∀ i, freeCocycle a v (handleB i) = ξ.2 i := fun i => freeCocycle_of v (i, 1)
      have hv : v ∈ cocycles a := by
        have hR := relatorDifferential_apply_cocycle (freeCocycle_mul (a := a) v) (a := handleA)
          (b := handleB)
        rw [show (freeCocycle a v ∘ handleA, freeCocycle a v ∘ handleB) = ξ from
          Prod.ext (funext hA) (funext hB), hξ, ← mk_handleWord le_rfl, handleWord_self] at hR
        exact hR
      have h1 := h v hv
      rw [cup_apply, handleSum_cup traceForm_wordAd (freeCocycle_mul u) (freeCocycle_mul v)] at h1
      simpa only [hA, hB] using h1
  refine ⟨-z, funext fun x => ?_⟩
  rw [map_neg, sub_neg_eq_add, neg_add_eq_sub, ← freeCocycle_of (a := a) u]
  obtain ⟨i, k⟩ := x
  fin_cases k
  · exact (hz i).1
  · exact (hz i).2

end LaszloCone

end
