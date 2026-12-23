import Canon.Lemmas.Hecke.TensorRep
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Sum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The weighted trace of the tensor-space representation

Fix nonnegative weights `d` on the letters with total mass one.  A word gets the product of the
weights of its letters, and an operator on the free module on words of length `n` with bounded
coefficients gets the weighted trace `HeckeAlgebraB.TensorRep.wtr`: the sum of its diagonal
coefficients against the weights of the words.

On the image of the tensor-space representation of the complex Hecke algebra the weighted trace
is normalised, is a trace (`wtr_rep_mul_comm`), is compatible with the tower maps
(`wtr_rep_incl`), and satisfies the Markov property (`wtr_rep_markov`) as soon as
`∑ i, d i * alpha a i` does not depend on the letter `a`.

## Geometric weights on the letters `ℕ ⊕ₗ ℕᵒᵈ`

The last section takes as letters the lexicographic sum of `ℕ` and its order dual: a lower block
of order type `ω` followed by an upper block of the reversed order type.  The weights
`HeckeAlgebraB.TensorRep.geomWeight` give the lower block total mass `m` and the upper block total
mass `1 - m`, geometrically distributed with ratio `r`; the eigenvalue function
`HeckeAlgebraB.TensorRep.geomEigen` is constant on each block.  These weights sum to one and
satisfy the Markov condition with constant `(q - 1) * m` (`hasSum_geomWeight_mul_alpha`).
-/

namespace HeckeAlgebraB
namespace TensorRep

open scoped ComplexConjugate

section Weights

variable {I : Type*}

/-- The weight of a word: the product of the weights of its letters. -/
def wt (d : I → ℝ) {n : ℕ} (f : Fin n → I) : ℝ := ∏ u, d (f u)

/-- Weights of words are nonnegative when weights of letters are. -/
theorem wt_nonneg {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) {n : ℕ} (f : Fin n → I) : 0 ≤ wt d f :=
  Finset.prod_nonneg fun u _ => hd (f u)

/-- A word whose letters have positive weight has positive weight. -/
theorem wt_pos {d : I → ℝ} {n : ℕ} {f : Fin n → I} (h : ∀ u, 0 < d (f u)) : 0 < wt d f :=
  Finset.prod_pos fun u _ => h u

/-- The weight of a word with a letter appended. -/
theorem wt_snoc (d : I → ℝ) {n : ℕ} (f : Fin n → I) (i : I) :
    wt d (Fin.snoc f i : Fin (n + 1) → I) = wt d f * d i := by
  simp [wt, Fin.prod_univ_castSucc]

/-- Permuting the positions of a word does not change its weight. -/
theorem wt_comp (d : I → ℝ) {n : ℕ} (f : Fin n → I) (σ : Equiv.Perm (Fin n)) :
    wt d (f ∘ σ) = wt d f :=
  Equiv.prod_comp σ fun u => d (f u)

/-- Words of length `n + 1` are words of length `n` with a letter appended. -/
def snocE (I : Type*) (n : ℕ) : (Fin n → I) × I ≃ (Fin (n + 1) → I) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => I)

/-- The value of the equivalence between pairs and longer words. -/
theorem snocE_apply (n : ℕ) (p : (Fin n → I) × I) : snocE I n p = Fin.snoc p.1 p.2 := rfl

/-- If the weights of the letters are nonnegative and sum to one, so do the weights of the
words of any given length. -/
theorem hasSum_wt {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) (h1 : HasSum d 1) (n : ℕ) :
    HasSum (wt d (n := n)) 1 := by
  induction n with
  | zero =>
    have := hasSum_unique (wt d (n := 0))
    simpa [wt] using this
  | succ n ih =>
    have h := ih.mul h1 (ih.summable.mul_of_nonneg h1.summable (fun f => wt_nonneg hd f) hd)
    rw [one_mul] at h
    have h' : wt d (n := n + 1) ∘ snocE I n = fun x => wt d x.1 * d x.2 := by
      funext p
      simp [snocE_apply, wt_snoc]
    refine ((snocE I n).hasSum_iff).mp ?_
    rw [h']
    exact h

end Weights

section EntryBdd

variable {I : Type*} {P : Type*}

/-- An operator on the free module on words has bounded coefficients when the coefficients of
the images of all basis vectors are bounded by one constant. -/
def EntryBdd (A : Module.End ℂ ((P → I) →₀ ℂ)) : Prop :=
  ∃ C : ℝ, ∀ f g, ‖A (bas f) g‖ ≤ C

/-- The identity has bounded coefficients. -/
theorem entryBdd_one : EntryBdd (1 : Module.End ℂ ((P → I) →₀ ℂ)) := by
  classical
  refine ⟨1, fun f g => ?_⟩
  rw [Module.End.one_apply, bas_apply]
  split_ifs <;> simp

/-- A sum of operators with bounded coefficients has bounded coefficients. -/
theorem EntryBdd.add {A B : Module.End ℂ ((P → I) →₀ ℂ)} (hA : EntryBdd A) (hB : EntryBdd B) :
    EntryBdd (A + B) := by
  obtain ⟨C, hC⟩ := hA
  obtain ⟨D, hD⟩ := hB
  exact ⟨C + D, fun f g => (norm_add_le _ _).trans (add_le_add (hC f g) (hD f g))⟩

/-- A scalar multiple of an operator with bounded coefficients has bounded coefficients. -/
theorem EntryBdd.smul {A : Module.End ℂ ((P → I) →₀ ℂ)} (r : ℂ) (hA : EntryBdd A) :
    EntryBdd (r • A) := by
  obtain ⟨C, hC⟩ := hA
  refine ⟨‖r‖ * C, fun f g => ?_⟩
  rw [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hC f g) (norm_nonneg r)

variable [LinearOrder I] [DecidableEq P]

/-- The diagonal coefficients of the exchange operators are bounded. -/
theorem norm_alpha_le (q : ℂ) (c : I → ℂ) (hc : ∀ i, c i = q ∨ c i = -1) (a b : I) :
    ‖alpha q c a b‖ ≤ ‖q‖ + 1 := by
  unfold alpha
  split_ifs
  · rcases hc a with h | h <;> rw [h] <;> simp
  · simp only [norm_zero]
    positivity
  · calc ‖q - 1‖ ≤ ‖q‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖q‖ + 1 := by simp

/-- The off-diagonal coefficients of the exchange operators are bounded. -/
theorem norm_beta_le (s : ℂ) (a b : I) : ‖beta s a b‖ ≤ ‖s‖ := by
  unfold beta
  split_ifs <;> simp

/-- Composing with an exchange operator on the left preserves bounded coefficients. -/
theorem EntryBdd.op_mul {A : Module.End ℂ ((P → I) →₀ ℂ)} (hA : EntryBdd A) (q s : ℂ)
    (c : I → ℂ) (hc : ∀ i, c i = q ∨ c i = -1) (u v : P) : EntryBdd (op q s c u v * A) := by
  obtain ⟨C, hC⟩ := hA
  refine ⟨(‖q‖ + 1) * C + ‖s‖ * C, fun f g => ?_⟩
  rw [Module.End.mul_apply, op_apply]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC f g)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (norm_alpha_le q c hc _ _) (hC f g) (norm_nonneg _) (by positivity)
  · rw [norm_mul]
    exact mul_le_mul (norm_beta_le s _ _) (hC f _) (norm_nonneg _) (norm_nonneg _)

/-- Composing with an exchange operator on the right preserves bounded coefficients. -/
theorem EntryBdd.mul_op {A : Module.End ℂ ((P → I) →₀ ℂ)} (hA : EntryBdd A) (q s : ℂ)
    (c : I → ℂ) (hc : ∀ i, c i = q ∨ c i = -1) (u v : P) : EntryBdd (A * op q s c u v) := by
  obtain ⟨C, hC⟩ := hA
  refine ⟨(‖q‖ + 1) * C + ‖s‖ * C, fun f g => ?_⟩
  rw [Module.End.mul_apply, op_bas, map_add, map_smul, map_smul, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC f g)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (norm_alpha_le q c hc _ _) (hC f g) (norm_nonneg _) (by positivity)
  · rw [norm_mul]
    exact mul_le_mul (norm_beta_le s _ _) (hC _ g) (norm_nonneg _) (norm_nonneg _)

/-- Every operator of the tensor-space representation has bounded coefficients. -/
theorem entryBdd_rep (q s : ℂ) (c : I → ℂ) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1)
    {n : ℕ} (x : HeckeAlgebraB ℂ (q - 1) q n) : EntryBdd (rep q s c hs hc n x) := by
  induction x using Induced.induction_left with
  | h1 =>
    rw [map_one]
    exact entryBdd_one
  | hadd x y hx hy =>
    rw [map_add]
    exact hx.add hy
  | hsmul r x hx =>
    rw [map_smul]
    exact hx.smul r
  | hmul i x hx =>
    rw [map_mul, rep_T]
    exact hx.op_mul q s c hc _ _

end EntryBdd

section Trace

variable {I : Type*}

/-- The weighted trace of an operator on the free module on words of length `n`: the sum over
all words of the weight of the word times the diagonal coefficient of the operator. -/
noncomputable def wtr (d : I → ℝ) {n : ℕ} (A : Module.End ℂ ((Fin n → I) →₀ ℂ)) : ℂ :=
  ∑' f, (wt d f : ℂ) * A (bas f) f

variable {d : I → ℝ}

/-- A bounded family of numbers is summable against the weights of the words. -/
theorem summable_wt_mul (hd : ∀ i, 0 ≤ d i) (h1 : HasSum d 1) {n : ℕ} {e : (Fin n → I) → ℂ}
    {C : ℝ} (he : ∀ f, ‖e f‖ ≤ C) : Summable fun f => (wt d f : ℂ) * e f := by
  refine Summable.of_norm_bounded ((hasSum_wt hd h1 n).summable.mul_right C) fun f => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg hd f)]
  exact mul_le_mul_of_nonneg_left (he f) (wt_nonneg hd f)

/-- The series defining the weighted trace of an operator with bounded coefficients
converges. -/
theorem summable_wtr (hd : ∀ i, 0 ≤ d i) (h1 : HasSum d 1) {n : ℕ}
    {A : Module.End ℂ ((Fin n → I) →₀ ℂ)} (hA : EntryBdd A) :
    Summable fun f => (wt d f : ℂ) * A (bas f) f := by
  obtain ⟨C, hC⟩ := hA
  exact summable_wt_mul hd h1 fun f => hC f f

/-- The weighted trace is additive on operators with bounded coefficients. -/
theorem wtr_add (hd : ∀ i, 0 ≤ d i) (h1 : HasSum d 1) {n : ℕ}
    {A B : Module.End ℂ ((Fin n → I) →₀ ℂ)} (hA : EntryBdd A) (hB : EntryBdd B) :
    wtr d (A + B) = wtr d A + wtr d B := by
  unfold wtr
  rw [← (summable_wtr hd h1 hA).tsum_add (summable_wtr hd h1 hB)]
  refine tsum_congr fun f => ?_
  rw [LinearMap.add_apply, Finsupp.add_apply, mul_add]

/-- The weighted trace is homogeneous. -/
theorem wtr_smul (d : I → ℝ) {n : ℕ} (r : ℂ) (A : Module.End ℂ ((Fin n → I) →₀ ℂ)) :
    wtr d (r • A) = r * wtr d A := by
  unfold wtr
  rw [← tsum_mul_left]
  refine tsum_congr fun f => ?_
  rw [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

/-- The weighted trace of the identity is one. -/
theorem wtr_one (hd : ∀ i, 0 ≤ d i) (h1 : HasSum d 1) (n : ℕ) :
    wtr d (1 : Module.End ℂ ((Fin n → I) →₀ ℂ)) = 1 := by
  classical
  unfold wtr
  have h : ∀ f : Fin n → I,
      (wt d f : ℂ) * (1 : Module.End ℂ ((Fin n → I) →₀ ℂ)) (bas f) f = ((wt d f : ℝ) : ℂ) := by
    intro f
    rw [Module.End.one_apply, bas_apply, if_pos rfl, mul_one]
  rw [tsum_congr h, ← Complex.ofReal_tsum, (hasSum_wt hd h1 n).tsum_eq, Complex.ofReal_one]

end Trace

section TraceProperty

variable {I : Type*} [LinearOrder I] {d : I → ℝ}

/-- The weighted trace does not see the order in a product of an exchange operator with an
operator with bounded coefficients. -/
theorem wtr_op_mul_comm (hd : ∀ i, 0 ≤ d i) (h1 : HasSum d 1) (q s : ℂ) (c : I → ℂ)
    (hc : ∀ i, c i = q ∨ c i = -1) {n : ℕ} {A : Module.End ℂ ((Fin n → I) →₀ ℂ)}
    (hA : EntryBdd A) (u v : Fin n) :
    wtr d (op q s c u v * A) = wtr d (A * op q s c u v) := by
  have hs1 := summable_wtr hd h1 (hA.op_mul q s c hc u v)
  have hs2 := summable_wtr hd h1 (hA.mul_op q s c hc u v)
  rw [← sub_eq_zero]
  unfold wtr
  rw [← hs1.tsum_sub hs2]
  set D : (Fin n → I) → ℂ := fun f =>
    (wt d f : ℂ) * (op q s c u v * A) (bas f) f - (wt d f : ℂ) * (A * op q s c u v) (bas f) f
    with hD
  have hD' : ∀ f, D f = (wt d f : ℂ) * beta s (f u) (f v) *
      (A (bas f) (f ∘ Equiv.swap u v) - A (bas (f ∘ Equiv.swap u v)) f) := by
    intro f
    rw [hD]
    simp only [Module.End.mul_apply, op_apply, op_bas, map_add, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul]
    ring
  have hneg : ∀ f, D (f ∘ Equiv.swap u v) = -D f := by
    intro f
    rw [hD', hD', comp_swap_swap, wt_comp]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [beta_comm s (f v) (f u)]
    ring
  have hsum : ∑' f, D f = -∑' f, D f := by
    rw [← tsum_neg]
    rw [← (Function.Involutive.toPerm (fun f : Fin n → I => f ∘ Equiv.swap u v)
      (fun f => comp_swap_swap f u v)).tsum_eq D]
    exact tsum_congr fun f => hneg f
  exact self_eq_neg.mp hsum

/-- The weighted trace of the tensor-space representation is a trace. -/
theorem wtr_rep_mul_comm (hd : ∀ i, 0 ≤ d i) (h1 : HasSum d 1) (q s : ℂ) (c : I → ℂ)
    (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1) {n : ℕ} (x y : HeckeAlgebraB ℂ (q - 1) q n) :
    wtr d (rep q s c hs hc n (x * y)) = wtr d (rep q s c hs hc n (y * x)) := by
  induction x using Induced.induction_left generalizing y with
  | h1 => rw [one_mul, mul_one]
  | hadd x x' hx hx' =>
    rw [add_mul, mul_add, map_add, map_add,
      wtr_add hd h1 (entryBdd_rep q s c hs hc _) (entryBdd_rep q s c hs hc _),
      wtr_add hd h1 (entryBdd_rep q s c hs hc _) (entryBdd_rep q s c hs hc _), hx, hx']
  | hsmul r x hx =>
    rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, wtr_smul, wtr_smul, hx]
  | hmul i x hx =>
    rw [mul_assoc, map_mul, rep_T,
      wtr_op_mul_comm hd h1 q s c hc (entryBdd_rep q s c hs hc _), ← rep_T q s c hs hc,
      ← map_mul, mul_assoc, hx, mul_assoc]

end TraceProperty

section Fiber

variable {I : Type*} {d : I → ℝ}

/-- The weighted trace on words of length `n + 1` can be computed by summing first over the
last letter. -/
theorem wtr_eq_tsum_of_fiber (hd : ∀ i, 0 ≤ d i) (h1 : HasSum d 1) {n : ℕ}
    {A : Module.End ℂ ((Fin (n + 1) → I) →₀ ℂ)} (hA : EntryBdd A) (φ : (Fin n → I) → I → ℂ)
    (ψ : (Fin n → I) → ℂ)
    (hφ : ∀ f i, A (bas (Fin.snoc f i : Fin (n + 1) → I)) (Fin.snoc f i) = φ f i)
    (hψ : ∀ f, HasSum (fun i => (d i : ℂ) * φ f i) (ψ f)) :
    wtr d A = ∑' f, (wt d f : ℂ) * ψ f := by
  have hs := summable_wtr hd h1 hA
  have hs' : Summable ((fun F => (wt d F : ℂ) * A (bas F) F) ∘ snocE I n) :=
    (snocE I n).summable_iff.mpr hs
  have hfib : ∀ f, HasSum (fun i => ((fun F => (wt d F : ℂ) * A (bas F) F) ∘ snocE I n) (f, i))
      ((wt d f : ℂ) * ψ f) := by
    intro f
    have h := (hψ f).mul_left (wt d f : ℂ)
    have he : (fun i => ((fun F => (wt d F : ℂ) * A (bas F) F) ∘ snocE I n) (f, i)) =
        fun i => (wt d f : ℂ) * ((d i : ℂ) * φ f i) := by
      funext i
      rw [Function.comp_apply, snocE_apply, wt_snoc, hφ]
      push_cast
      ring
    rw [he]
    exact h
  calc wtr d A = ∑' p, ((fun F => (wt d F : ℂ) * A (bas F) F) ∘ snocE I n) p :=
        ((snocE I n).tsum_eq fun F => (wt d F : ℂ) * A (bas F) F).symm
    _ = ∑' f, ∑' i, ((fun F => (wt d F : ℂ) * A (bas F) F) ∘ snocE I n) (f, i) :=
        hs'.tsum_prod' fun f => (hfib f).summable
    _ = ∑' f, (wt d f : ℂ) * ψ f := tsum_congr fun f => (hfib f).tsum_eq

variable [LinearOrder I]

/-- The weighted traces of the tensor-space representations are compatible with the tower
maps. -/
theorem wtr_rep_incl (hd : ∀ i, 0 ≤ d i) (h1 : HasSum d 1) (q s : ℂ) (c : I → ℂ)
    (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1) {n : ℕ} (x : HeckeAlgebraB ℂ (q - 1) q n) :
    wtr d (rep q s c hs hc (n + 1) (incl (q - 1) q (Nat.le_succ n) x)) =
      wtr d (rep q s c hs hc n x) := by
  rw [wtr_eq_tsum_of_fiber hd h1 (entryBdd_rep q s c hs hc _)
    (fun f _ => rep q s c hs hc n x (bas f) f) (fun f => rep q s c hs hc n x (bas f) f)]
  · rfl
  · intro f i
    rw [← app_bas, rep_incl_app, app_apply_snoc]
  · intro f
    have h := (Complex.hasSum_ofReal.mpr h1).mul_right (rep q s c hs hc n x (bas f) f)
    rw [Complex.ofReal_one, one_mul] at h
    exact h

/-- The Markov property of the weighted traces of the tensor-space representations: if the
weights `d` and the diagonal coefficients satisfy `∑ i, d i * alpha a i = z` for every
letter `a`, then multiplying an element of the Hecke algebra on `n + 1` strands by the last
generator of the algebra on `n + 2` strands multiplies the trace by `z`. -/
theorem wtr_rep_markov (hd : ∀ i, 0 ≤ d i) (h1 : HasSum d 1) (q s : ℂ) (c : I → ℂ)
    (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1) (z : ℂ)
    (hz : ∀ a, HasSum (fun i => (d i : ℂ) * alpha q c a i) z) {n : ℕ}
    (x : HeckeAlgebraB ℂ (q - 1) q (n + 1)) :
    wtr d (rep q s c hs hc (n + 2)
      (incl (q - 1) q (Nat.le_succ (n + 1)) x * T (q - 1) q (n := n + 2) (Fin.last n))) =
      z * wtr d (rep q s c hs hc (n + 1) x) := by
  rw [wtr_eq_tsum_of_fiber hd h1 (entryBdd_rep q s c hs hc _)
    (fun f i => alpha q c (f (Fin.last n)) i * rep q s c hs hc (n + 1) x (bas f) f)
    (fun f => z * rep q s c hs hc (n + 1) x (bas f) f)]
  · unfold wtr
    rw [← tsum_mul_left]
    exact tsum_congr fun f => by ring
  · intro f i
    have hL : (posL (Fin.last n : Fin (n + 2 - 1)) : Fin (n + 2)) = (Fin.last n).castSucc := rfl
    have hR : (posR (Fin.last n : Fin (n + 2 - 1)) : Fin (n + 2)) = Fin.last (n + 1) := rfl
    rw [map_mul, rep_T, Module.End.mul_apply, op_bas, hL, hR, Fin.snoc_castSucc, Fin.snoc_last,
      map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, ← app_bas, rep_incl_app, app_apply_snoc]
    have h0 : beta s (f (Fin.last n)) i *
        rep q s c hs hc (n + 2) (incl (q - 1) q (Nat.le_succ (n + 1)) x)
          (bas ((Fin.snoc f i : Fin (n + 2) → I) ∘
            Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))) (Fin.snoc f i) = 0 := by
      by_cases hai : f (Fin.last n) = i
      · rw [hai, beta_self, zero_mul]
      · set g : Fin (n + 2) → I := (Fin.snoc f i : Fin (n + 2) → I) ∘
          Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) with hg
        have hg1 : g = Fin.snoc (Fin.init g) (g (Fin.last (n + 1))) := (Fin.snoc_init_self g).symm
        have hg2 : g (Fin.last (n + 1)) = f (Fin.last n) := by
          rw [hg]
          simp
        rw [hg1, ← app_bas, rep_incl_app, app_apply_of_ne, mul_zero]
        rw [Fin.snoc_last, hg2]
        exact fun h => hai h.symm
    rw [h0, add_zero]
  · intro f
    have h := (hz (f (Fin.last n))).mul_right (rep q s c hs hc (n + 1) x (bas f) f)
    have he : (fun i => (d i : ℂ) * alpha q c (f (Fin.last n)) i *
        rep q s c hs hc (n + 1) x (bas f) f) = fun i => (d i : ℂ) *
        (alpha q c (f (Fin.last n)) i * rep q s c hs hc (n + 1) x (bas f) f) := by
      funext i
      ring
    rw [he] at h
    exact h

end Fiber

end TensorRep
end HeckeAlgebraB

namespace HeckeAlgebraB
namespace TensorRep

section Geometric

open OrderDual

/-- Geometric weights on the letters `ℕ ⊕ₗ ℕᵒᵈ`: the lower block carries the total mass `m`,
the upper block the total mass `1 - m`, and inside each block the weights decay with ratio
`r` away from the ends of the order. -/
noncomputable def geomWeight (r m : ℝ) (i : Lex (ℕ ⊕ ℕᵒᵈ)) : ℝ :=
  Sum.elim (fun k : ℕ => m * (1 - r) * r ^ k)
    (fun j : ℕᵒᵈ => (1 - m) * (1 - r) * r ^ ofDual j) (ofLex i)

/-- The eigenvalue function on the letters `ℕ ⊕ₗ ℕᵒᵈ` that is constant on each block. -/
def geomEigen (cl cu : ℝ) (i : Lex (ℕ ⊕ ℕᵒᵈ)) : ℝ :=
  Sum.elim (fun _ : ℕ => cl) (fun _ : ℕᵒᵈ => cu) (ofLex i)

variable (r m q cl cu : ℝ)

/-- The weight of a letter of the lower block. -/
theorem geomWeight_inl (k : ℕ) : geomWeight r m (toLex (Sum.inl k)) = m * (1 - r) * r ^ k := rfl

/-- The weight of a letter of the upper block. -/
theorem geomWeight_inr (j : ℕ) :
    geomWeight r m (toLex (Sum.inr (toDual j))) = (1 - m) * (1 - r) * r ^ j := rfl

/-- The eigenvalue of a letter of the lower block. -/
theorem geomEigen_inl (k : ℕ) : geomEigen cl cu (toLex (Sum.inl k)) = cl := rfl

/-- The eigenvalue of a letter of the upper block. -/
theorem geomEigen_inr (j : ℕᵒᵈ) : geomEigen cl cu (toLex (Sum.inr j)) = cu := rfl

/-- Every letter is in the lower or in the upper block. -/
theorem letter_cases (a : Lex (ℕ ⊕ ℕᵒᵈ)) :
    (∃ k : ℕ, a = toLex (Sum.inl k)) ∨ ∃ j : ℕ, a = toLex (Sum.inr (toDual j)) := by
  rcases h : ofLex a with k | j
  · exact Or.inl ⟨k, by rw [← h, toLex_ofLex]⟩
  · exact Or.inr ⟨ofDual j, by rw [toDual_ofDual, ← h, toLex_ofLex]⟩

variable {r m} in
/-- The geometric weights are nonnegative. -/
theorem geomWeight_nonneg (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (i : Lex (ℕ ⊕ ℕᵒᵈ)) : 0 ≤ geomWeight r m i := by
  have h1 : 0 ≤ 1 - r := by linarith
  have h2 : 0 ≤ 1 - m := by linarith
  rcases letter_cases i with ⟨k, rfl⟩ | ⟨j, rfl⟩
  · rw [geomWeight_inl]
    positivity
  · rw [geomWeight_inr]
    positivity

/-- A family on the letters `ℕ ⊕ₗ ℕᵒᵈ` is summed block by block. -/
theorem hasSum_lex {f : Lex (ℕ ⊕ ℕᵒᵈ) → ℝ} {a b : ℝ}
    (ha : HasSum (fun k : ℕ => f (toLex (Sum.inl k))) a)
    (hb : HasSum (fun j : ℕ => f (toLex (Sum.inr (toDual j)))) b) : HasSum f (a + b) := by
  have ha' : HasSum ((f ∘ toLex) ∘ Sum.inl) a := ha
  have hb' : HasSum ((f ∘ toLex) ∘ Sum.inr) b := (toDual.hasSum_iff).mp hb
  exact (toLex.hasSum_iff).mp (ha'.sum hb')

variable {r} in
/-- The geometric series with ratio `r`, scaled by `C * (1 - r)`, has sum `C`. -/
theorem hasSum_mul_geometric (hr0 : 0 ≤ r) (hr1 : r < 1) (C : ℝ) :
    HasSum (fun n : ℕ => C * (1 - r) * r ^ n) C := by
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (C * (1 - r))
  have h1r : 1 - r ≠ 0 := by linarith
  have e : C * (1 - r) * (1 - r)⁻¹ = C := by
    rw [mul_assoc, mul_inv_cancel₀ h1r, mul_one]
  rwa [e] at h

variable {r} in
/-- The geometric weights have total mass one. -/
theorem hasSum_geomWeight (hr0 : 0 ≤ r) (hr1 : r < 1) : HasSum (geomWeight r m) 1 := by
  have ha : HasSum (fun k : ℕ => geomWeight r m (toLex (Sum.inl k))) m :=
    hasSum_mul_geometric hr0 hr1 m
  have hb : HasSum (fun j : ℕ => geomWeight r m (toLex (Sum.inr (toDual j)))) (1 - m) :=
    hasSum_mul_geometric hr0 hr1 (1 - m)
  have h := hasSum_lex (f := geomWeight r m) ha hb
  rwa [add_sub_cancel] at h

/-- The diagonal coefficient of the exchange operator on two letters of the lower block. -/
theorem alpha_inl_inl (k k' : ℕ) :
    alpha q (geomEigen cl cu) (toLex (Sum.inl k)) (toLex (Sum.inl k')) =
      if k = k' then cl else if k < k' then 0 else q - 1 := by
  unfold alpha
  simp only [EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Sum.Lex.inl_lt_inl_iff, geomEigen_inl]

/-- The diagonal coefficient of the exchange operator on a lower and an upper letter. -/
theorem alpha_inl_inr (k : ℕ) (j : ℕᵒᵈ) :
    alpha q (geomEigen cl cu) (toLex (Sum.inl k)) (toLex (Sum.inr j)) = 0 := by
  have h : toLex (Sum.inl k : ℕ ⊕ ℕᵒᵈ) < toLex (Sum.inr j) := Sum.Lex.inl_lt_inr k j
  exact alpha_of_lt q _ h

/-- The diagonal coefficient of the exchange operator on an upper and a lower letter. -/
theorem alpha_inr_inl (j : ℕᵒᵈ) (k : ℕ) :
    alpha q (geomEigen cl cu) (toLex (Sum.inr j)) (toLex (Sum.inl k)) = q - 1 := by
  have h : toLex (Sum.inl k : ℕ ⊕ ℕᵒᵈ) < toLex (Sum.inr j) := Sum.Lex.inl_lt_inr k j
  exact alpha_of_gt q _ h

/-- The diagonal coefficient of the exchange operator on two letters of the upper block. -/
theorem alpha_inr_inr (j j' : ℕ) :
    alpha q (geomEigen cl cu) (toLex (Sum.inr (toDual j))) (toLex (Sum.inr (toDual j'))) =
      if j = j' then cu else if j' < j then 0 else q - 1 := by
  unfold alpha
  simp only [EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, Sum.Lex.inr_lt_inr_iff, geomEigen_inr,
    toDual_lt_toDual]

variable {r} in
/-- The Markov condition for the geometric weights: if `(1 - r) * cl = q - 1` and
`(1 - r) * cu = -((q - 1) * r)`, the sum of the weights against the diagonal coefficients of
the exchange operator is `(q - 1) * m`, whatever the first letter. -/
theorem hasSum_geomWeight_mul_alpha (hr0 : 0 ≤ r) (hr1 : r < 1) (h1 : (1 - r) * cl = q - 1)
    (h2 : (1 - r) * cu = -((q - 1) * r)) (a : Lex (ℕ ⊕ ℕᵒᵈ)) :
    HasSum (fun i => geomWeight r m i * alpha q (geomEigen cl cu) a i) ((q - 1) * m) := by
  rcases letter_cases a with ⟨k, rfl⟩ | ⟨j, rfl⟩
  · have ha : HasSum (fun k' : ℕ => geomWeight r m (toLex (Sum.inl k')) *
        alpha q (geomEigen cl cu) (toLex (Sum.inl k)) (toLex (Sum.inl k'))) ((q - 1) * m) := by
      have hfin : HasSum (fun k' : ℕ => geomWeight r m (toLex (Sum.inl k')) *
          alpha q (geomEigen cl cu) (toLex (Sum.inl k)) (toLex (Sum.inl k')))
          (∑ k' ∈ Finset.range (k + 1), geomWeight r m (toLex (Sum.inl k')) *
            alpha q (geomEigen cl cu) (toLex (Sum.inl k)) (toLex (Sum.inl k'))) := by
        refine hasSum_sum_of_ne_finset_zero ?_
        intro k' hk'
        rw [Finset.mem_range] at hk'
        rw [alpha_inl_inl, if_neg (by omega), if_pos (by omega), mul_zero]
      have hval : ∑ k' ∈ Finset.range (k + 1), geomWeight r m (toLex (Sum.inl k')) *
          alpha q (geomEigen cl cu) (toLex (Sum.inl k)) (toLex (Sum.inl k')) = (q - 1) * m := by
        have hlt : ∀ k' ∈ Finset.range k, geomWeight r m (toLex (Sum.inl k')) *
            alpha q (geomEigen cl cu) (toLex (Sum.inl k)) (toLex (Sum.inl k')) =
            (q - 1) * m * ((1 - r) * r ^ k') := by
          intro k' hk'
          rw [Finset.mem_range] at hk'
          rw [alpha_inl_inl, if_neg (by omega), if_neg (by omega), geomWeight_inl]
          ring
        rw [Finset.sum_range_succ, Finset.sum_congr rfl hlt, ← Finset.mul_sum, ← Finset.mul_sum,
          mul_neg_geom_sum, alpha_inl_inl, if_pos rfl, geomWeight_inl]
        linear_combination (m * r ^ k) * h1
      rw [hval] at hfin
      exact hfin
    have hb : HasSum (fun j : ℕ => geomWeight r m (toLex (Sum.inr (toDual j))) *
        alpha q (geomEigen cl cu) (toLex (Sum.inl k)) (toLex (Sum.inr (toDual j)))) 0 := by
      simp only [alpha_inl_inr, mul_zero]
      exact hasSum_zero
    have h := hasSum_lex (f := fun i => geomWeight r m i *
      alpha q (geomEigen cl cu) (toLex (Sum.inl k)) i) ha hb
    rwa [add_zero] at h
  · have ha : HasSum (fun k' : ℕ => geomWeight r m (toLex (Sum.inl k')) *
        alpha q (geomEigen cl cu) (toLex (Sum.inr (toDual j))) (toLex (Sum.inl k')))
        ((q - 1) * m) := by
      have h := hasSum_mul_geometric hr0 hr1 ((q - 1) * m)
      have he : (fun k' : ℕ => geomWeight r m (toLex (Sum.inl k')) *
          alpha q (geomEigen cl cu) (toLex (Sum.inr (toDual j))) (toLex (Sum.inl k'))) =
          fun k' : ℕ => (q - 1) * m * (1 - r) * r ^ k' := by
        funext k'
        rw [alpha_inr_inl, geomWeight_inl]
        ring
      rw [he]
      exact h
    have hb : HasSum (fun j' : ℕ => geomWeight r m (toLex (Sum.inr (toDual j'))) *
        alpha q (geomEigen cl cu) (toLex (Sum.inr (toDual j))) (toLex (Sum.inr (toDual j')))) 0 := by
      set F : ℕ → ℝ := fun j' : ℕ => geomWeight r m (toLex (Sum.inr (toDual j'))) *
        alpha q (geomEigen cl cu) (toLex (Sum.inr (toDual j))) (toLex (Sum.inr (toDual j')))
        with hF
      have hzero : ∀ x, x ∉ Set.range (fun n : ℕ => n + j) → F x = 0 := by
        intro x hx
        have hxj : x < j := by
          by_contra hcon
          exact hx ⟨x - j, by simp only; omega⟩
        rw [hF]
        simp only
        rw [alpha_inr_inr, if_neg (by omega), if_pos hxj, mul_zero]
      have htail : HasSum (fun n : ℕ => (F ∘ fun n => n + j) (n + 1))
          ((1 - m) * (q - 1) * r ^ (j + 1)) := by
        have h := hasSum_mul_geometric hr0 hr1 ((1 - m) * (q - 1) * r ^ (j + 1))
        have he : (fun n : ℕ => (F ∘ fun n => n + j) (n + 1)) =
            fun n : ℕ => (1 - m) * (q - 1) * r ^ (j + 1) * (1 - r) * r ^ n := by
          funext n
          rw [Function.comp_apply, hF]
          simp only
          rw [alpha_inr_inr, if_neg (by omega), if_neg (by omega), geomWeight_inr]
          ring
        rw [he]
        exact h
      have h := htail.zero_add
      have h0 : (F ∘ fun n => n + j) 0 + (1 - m) * (q - 1) * r ^ (j + 1) = 0 := by
        rw [Function.comp_apply, hF]
        simp only [zero_add]
        rw [alpha_inr_inr, if_pos rfl, geomWeight_inr]
        linear_combination ((1 - m) * r ^ j) * h2
      rw [h0] at h
      exact (Function.Injective.hasSum_iff (f := F) (g := fun n : ℕ => n + j)
        (add_left_injective j) hzero).mp h
    have h := hasSum_lex (f := fun i => geomWeight r m i *
      alpha q (geomEigen cl cu) (toLex (Sum.inr (toDual j))) i) ha hb
    rwa [add_zero] at h

end Geometric

end TensorRep
end HeckeAlgebraB
