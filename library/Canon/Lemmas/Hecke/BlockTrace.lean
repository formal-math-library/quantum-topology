/-
Traces that multiply when a cycle is added beside an element multiply on juxtapositions.
-/
import Canon.Lemmas.Hecke.CocentreSpan
import Canon.Lemmas.Hecke.Seminormal.Shift

/-!
# Traces and juxtaposition

Let `τ n` be linear maps with the trace property on the Hecke algebras with values in a module
with an associative product `μ` with unit `e`, and let them multiply by `A j` when a cycle of
`j + 1` strands is added after an element.  Then they take the juxtaposition of any two elements
to the product of their values: for a fixed first element the two sides are traces in the second,
and they agree on a spanning set of the cocentre, by induction on the number of strands.

## Main results

* `HeckeAlgebraB.Induced.map_incl_mul_shift_of_blocks`: values multiply on juxtapositions.
-/

namespace HeckeAlgebraB

namespace Induced

variable {R : Type*} [CommRing R] {a b : R}

/-- Adding strands before moves a word in the generators along. -/
theorem shift_cw (k m p : ℕ) :
    shift a b k (cw m p : HeckeAlgebraB R a b (m + 1)) = cw (k + m) (k + p) := by
  simp only [cw, map_list_prod, List.map_map, show k + m - (k + p) = m - p by omega]
  rw [List.range'_eq_map_range (s := k + p), List.range'_eq_map_range (s := p), List.map_map,
    List.map_map]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  simp only [Function.comp_apply, gen_of_lt (show p + i < m by omega),
    gen_of_lt (show k + p + i < k + m by omega), shift_T]
  congr 1
  exact Fin.ext (by simp only [shiftIdx_val]; omega)

variable {C : Type*} [AddCommGroup C] [Module R C] {μ : C →ₗ[R] C →ₗ[R] C} {e : C} {A : ℕ → C}
  {τ : ∀ n, HeckeAlgebraB R a b n →ₗ[R] C}

/-- **Values multiply on juxtapositions** when they multiply on added cycles. -/
theorem map_incl_mul_shift_of_blocks (hassoc : ∀ p q r, μ (μ p q) r = μ p (μ q r))
    (hone : ∀ p, μ p e = p) (hτ0 : τ 0 1 = e) (htr : ∀ n x y, τ n (x * y) = τ n (y * x))
    (hblock : ∀ (p m : ℕ) (hp : p ≤ m) (y : HeckeAlgebraB R a b p),
      τ (m + 1) (incl a b (hp.trans (Nat.le_succ m)) y * cw m p) = μ (τ p y) (A (m - p)))
    (k l : ℕ) (x : HeckeAlgebraB R a b k) (y : HeckeAlgebraB R a b l) :
    τ (k + l) (incl a b (Nat.le_add_right k l) x * shift a b k y) = μ (τ k x) (τ l y) := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    cases l with
    | zero =>
      obtain ⟨r, rfl⟩ := eq_algebraMap_of_zero_strands y
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        mul_smul_comm, mul_one, map_smul, map_smul, map_smul, hτ0, hone]
      exact congrArg (r • ·) (congrArg (τ k) (incl_refl_apply a b k x))
    | succ m =>
      refine sub_eq_zero.1 ((Submodule.mem_bot R).1 (traceMap_mem_of_cw
        ((τ (k + (m + 1))).comp ((LinearMap.mulLeft R
          (incl a b (Nat.le_add_right k (m + 1)) x)).comp (shift a b k).toLinearMap) -
            (μ (τ k x)).comp (τ (m + 1))) (fun u w => ?_) ⊥ (fun p hp h => ?_) y))
      · simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          LinearMap.mulLeft_apply, map_mul (shift a b k), htr (m + 1) u w]
        congr 1
        rw [← mul_assoc, htr, ← mul_assoc, ← (commute_incl_shift a b x w).eq, mul_assoc]
      · rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero]
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
        have hpm : p ≤ m + 1 := hp.trans (Nat.le_succ m)
        have hkp : k + p ≤ k + m := Nat.add_le_add_left hp k
        have e1 : shift a b k (incl a b hpm h) =
            incl a b (hkp.trans (Nat.le_succ _)) (shift a b k h) := by
          have e : (shift a b k).comp (incl a b hpm) =
              (incl a b (hkp.trans (Nat.le_succ _))).comp (shift a b k) :=
            algHom_ext a b fun i => by
              simp only [AlgHom.comp_apply, incl_T, shift_T]
              rfl
          exact DFunLike.congr_fun e h
        have e2 : incl a b (hkp.trans (Nat.le_succ _)) (incl a b (Nat.le_add_right k p) x) =
            incl a b (Nat.le_add_right k (m + 1)) x := incl_incl a b _ _ x
        rw [map_mul (shift a b k), e1, shift_cw, ← mul_assoc, ← e2,
          ← map_mul (incl a b (hkp.trans (Nat.le_succ _)))]
        refine (hblock (k + p) (k + m) hkp _).trans ?_
        rw [ih p (by omega), show k + m - (k + p) = m - p by omega, hblock p m hp, hassoc]

end Induced

end HeckeAlgebraB
