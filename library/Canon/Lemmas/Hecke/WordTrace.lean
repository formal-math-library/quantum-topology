/-
The weighted trace of the tensor-space representation of the Hecke algebra on words in finitely
many letters.
-/
import Canon.Lemmas.Hecke.TensorRep

/-!
# The weighted trace on words in finitely many letters

Let `R` be a commutative ring, `I` a finite set of letters and `d : I → R` a weight on the
letters. A word gets the product of the weights of its letters, and an operator on the free
module on the words of length `m` gets its weighted trace
`HeckeAlgebraB.TensorRep.wordTrace d m`: the sum over all words of the weight of the word times
the diagonal coefficient of the operator. For the weights `q ^ (n - 1 - 2 i)` on `n` letters
this is the quantum trace of the `m`-th tensor power of the vector representation of quantum
`GL_n`.

On the image of the tensor-space representation `HeckeAlgebraB.TensorRep.rep` of the Hecke
algebra the weighted trace

* is a trace (`wordTrace_rep_mul_comm`);
* is multiplied by the total weight `∑ i, d i` along the tower (`wordTrace_rep_incl`);
* has the Markov property (`wordTrace_rep_markov`) as soon as `∑ i, d i * alpha a i` does not
  depend on the letter `a`.

No assumption is made on the ring or on the weights: the proofs are rearrangements of finite
sums.
-/

namespace HeckeAlgebraB

namespace TensorRep

section Def

variable {R : Type*} [CommRing R] {I : Type*} [Fintype I]

/-- The weighted trace of an operator on the free module on the words of length `m` in finitely
many letters: the sum over all words of the product of the weights of the letters of the word
times the diagonal coefficient of the operator at the word. -/
noncomputable def wordTrace (d : I → R) (m : ℕ) : Module.End R ((Fin m → I) →₀ R) →ₗ[R] R where
  toFun A := ∑ f : Fin m → I, (∏ u, d (f u)) * A (bas f) f
  map_add' A B := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => by
      rw [LinearMap.add_apply, Finsupp.add_apply, mul_add]
  map_smul' r A := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by
      rw [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul, mul_left_comm]

/-- The weighted trace as a sum over the words. -/
theorem wordTrace_apply (d : I → R) (m : ℕ) (A : Module.End R ((Fin m → I) →₀ R)) :
    wordTrace d m A = ∑ f : Fin m → I, (∏ u, d (f u)) * A (bas f) f :=
  rfl

/-- The weighted trace of the identity on the words of length `m` is the `m`-th power of the
total weight of the letters. -/
theorem wordTrace_one (d : I → R) (m : ℕ) :
    wordTrace d m (1 : Module.End R ((Fin m → I) →₀ R)) = (∑ i, d i) ^ m := by
  classical
  rw [wordTrace_apply, Fintype.sum_pow]
  exact Finset.sum_congr rfl fun f _ => by
    rw [Module.End.one_apply, bas_apply, if_pos rfl, mul_one]

/-- The weighted trace on the words of length `m + 1`, computed by summing first over the last
letter. -/
theorem wordTrace_succ (d : I → R) (m : ℕ) (A : Module.End R ((Fin (m + 1) → I) →₀ R)) :
    wordTrace d (m + 1) A = ∑ f : Fin m → I, ∑ i : I, (∏ u, d (f u)) * d i *
      A (bas (Fin.snoc f i : Fin (m + 1) → I)) (Fin.snoc f i) := by
  rw [wordTrace_apply, ← (Fin.snocEquiv fun _ : Fin (m + 1) => I).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun i _ => ?_
  have h : (Fin.snocEquiv fun _ : Fin (m + 1) => I) (i, f) = (Fin.snoc f i : Fin (m + 1) → I) :=
    rfl
  rw [h, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

end Def

section Trace

variable {R : Type*} [CommRing R] {I : Type*} [Fintype I] [LinearOrder I]

/-- The weighted trace does not see the order in a product of an exchange operator with any
operator. -/
theorem wordTrace_op_mul_comm (d : I → R) (q s : R) (c : I → R) {m : ℕ}
    (A : Module.End R ((Fin m → I) →₀ R)) (u v : Fin m) :
    wordTrace d m (op q s c u v * A) = wordTrace d m (A * op q s c u v) := by
  have h1 : wordTrace d m (op q s c u v * A) =
      ∑ f : Fin m → I, (∏ w, d (f w)) * (alpha q c (f u) (f v) * A (bas f) f) +
        ∑ f : Fin m → I, (∏ w, d (f w)) * (beta s (f u) (f v) *
          A (bas f) (f ∘ Equiv.swap u v)) := by
    rw [wordTrace_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [Module.End.mul_apply, op_apply, mul_add]
  have h2 : wordTrace d m (A * op q s c u v) =
      ∑ f : Fin m → I, (∏ w, d (f w)) * (alpha q c (f u) (f v) * A (bas f) f) +
        ∑ f : Fin m → I, (∏ w, d (f w)) * (beta s (f u) (f v) *
          A (bas (f ∘ Equiv.swap u v)) f) := by
    rw [wordTrace_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => by
      rw [Module.End.mul_apply, op_bas, map_add, map_smul, map_smul, Finsupp.add_apply,
        Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_add]
  rw [h1, h2]
  congr 1
  refine (Equiv.sum_comp (Function.Involutive.toPerm (fun f : Fin m → I => f ∘ Equiv.swap u v)
    (fun f => comp_swap_swap f u v)) (fun f : Fin m → I => (∏ w, d (f w)) *
      (beta s (f u) (f v) * A (bas f) (f ∘ Equiv.swap u v)))).symm.trans ?_
  refine Finset.sum_congr rfl fun f _ => ?_
  change (∏ w, d ((f ∘ Equiv.swap u v) w)) * (beta s ((f ∘ Equiv.swap u v) u)
    ((f ∘ Equiv.swap u v) v) * A (bas (f ∘ Equiv.swap u v))
      ((f ∘ Equiv.swap u v) ∘ Equiv.swap u v)) = _
  have hw : ∏ w, d ((f ∘ Equiv.swap u v) w) = ∏ w, d (f w) :=
    Equiv.prod_comp (Equiv.swap u v) fun w => d (f w)
  rw [comp_swap_swap, hw]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [beta_comm s (f v) (f u)]

/-- The weighted trace of the tensor-space representation is a trace. -/
theorem wordTrace_rep_mul_comm (d : I → R) (q s : R) (c : I → R) (hs : s * s = q)
    (hc : ∀ i, c i = q ∨ c i = -1) {m : ℕ} (x y : HeckeAlgebraB R (q - 1) q m) :
    wordTrace d m (rep q s c hs hc m (x * y)) = wordTrace d m (rep q s c hs hc m (y * x)) := by
  induction x using Induced.induction_left generalizing y with
  | h1 => rw [one_mul, mul_one]
  | hadd x x' hx hx' => rw [add_mul, mul_add, map_add, map_add, map_add, map_add, hx, hx']
  | hsmul r x hx =>
    rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, map_smul, map_smul, hx]
  | hmul i x hx =>
    rw [mul_assoc, map_mul, rep_T, wordTrace_op_mul_comm, ← rep_T q s c hs hc, ← map_mul,
      mul_assoc, hx, mul_assoc]

/-- **The weighted trace along the tower.** The weighted trace of an element of the Hecke
algebra on `m` strands acting on the words of length `m + 1` is the total weight of the letters
times its weighted trace on the words of length `m`. -/
theorem wordTrace_rep_incl (d : I → R) (q s : R) (c : I → R) (hs : s * s = q)
    (hc : ∀ i, c i = q ∨ c i = -1) {m : ℕ} (x : HeckeAlgebraB R (q - 1) q m) :
    wordTrace d (m + 1) (rep q s c hs hc (m + 1) (incl (q - 1) q (Nat.le_succ m) x)) =
      (∑ i, d i) * wordTrace d m (rep q s c hs hc m x) := by
  rw [wordTrace_succ, wordTrace_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← app_bas, rep_incl_app, app_apply_snoc]
  ring

/-- **The Markov property of the weighted trace.** If the weights `d` and the diagonal
coefficients of the exchange operators satisfy `∑ i, d i * alpha a i = z` for every letter `a`,
then multiplying an element of the Hecke algebra on `m + 1` strands by the last generator of
the algebra on `m + 2` strands multiplies its weighted trace by `z`. -/
theorem wordTrace_rep_markov (d : I → R) (q s : R) (c : I → R) (hs : s * s = q)
    (hc : ∀ i, c i = q ∨ c i = -1) (z : R) (hz : ∀ a, ∑ i, d i * alpha q c a i = z) {m : ℕ}
    (x : HeckeAlgebraB R (q - 1) q (m + 1)) :
    wordTrace d (m + 2) (rep q s c hs hc (m + 2)
      (incl (q - 1) q (Nat.le_succ (m + 1)) x * T (q - 1) q (n := m + 2) (Fin.last m))) =
      z * wordTrace d (m + 1) (rep q s c hs hc (m + 1) x) := by
  have key : ∀ (f : Fin (m + 1) → I) (i : I),
      rep q s c hs hc (m + 2)
          (incl (q - 1) q (Nat.le_succ (m + 1)) x * T (q - 1) q (n := m + 2) (Fin.last m))
          (bas (Fin.snoc f i : Fin (m + 2) → I)) (Fin.snoc f i) =
        alpha q c (f (Fin.last m)) i * rep q s c hs hc (m + 1) x (bas f) f := by
    intro f i
    have hL : (posL (Fin.last m : Fin (m + 2 - 1)) : Fin (m + 2)) = (Fin.last m).castSucc := rfl
    have hR : (posR (Fin.last m : Fin (m + 2 - 1)) : Fin (m + 2)) = Fin.last (m + 1) := rfl
    rw [map_mul, rep_T, Module.End.mul_apply, op_bas, hL, hR, Fin.snoc_castSucc, Fin.snoc_last,
      map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, ← app_bas, rep_incl_app, app_apply_snoc]
    have h0 : beta s (f (Fin.last m)) i *
        rep q s c hs hc (m + 2) (incl (q - 1) q (Nat.le_succ (m + 1)) x)
          (bas ((Fin.snoc f i : Fin (m + 2) → I) ∘
            Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)))) (Fin.snoc f i) = 0 := by
      by_cases hai : f (Fin.last m) = i
      · rw [hai, beta_self, zero_mul]
      · set g : Fin (m + 2) → I := (Fin.snoc f i : Fin (m + 2) → I) ∘
          Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) with hg
        have hg1 : g = Fin.snoc (Fin.init g) (g (Fin.last (m + 1))) := (Fin.snoc_init_self g).symm
        have hg2 : g (Fin.last (m + 1)) = f (Fin.last m) := by
          rw [hg]
          simp
        rw [hg1, ← app_bas, rep_incl_app, app_apply_of_ne, mul_zero]
        rw [Fin.snoc_last, hg2]
        exact fun h => hai h.symm
    rw [h0, add_zero]
  rw [wordTrace_succ, wordTrace_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← hz (f (Fin.last m)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [key]
  ring

end Trace

end TensorRep

end HeckeAlgebraB
