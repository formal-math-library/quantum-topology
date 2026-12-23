/-
The total over the graphs with two vertices in dimension one.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.TwoVertices
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.CutEdges

/-!
# Two vertices in dimension one

In dimension one the fibre where two points meet consists of two points, with two values of the
propagator.  For a unimodular interaction the total over all graphs with two vertices and a number
of edges depends on the difference of these values alone, if it vanishes for all external words:
its derivative is the total with an edge less and a conjugate pair among the external fields.

## Main definitions

* `FurtherTheorems.BVBFVGluing.pairFace`: the total for two values on the edges.

## Main results

* `FurtherTheorems.BVBFVGluing.sum_pairTotal_append`: a conjugate pair is one more edge.
* `FurtherTheorems.BVBFVGluing.pairFace_add`: **only the difference of the values matters.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union StatementNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {P : PolarisedManifold 0} {ι : Type} {V : Interaction 0 P.M ι} {G : GaugeData 0 P.M P.N}

/-- A conjugate pair in a word with more letters. -/
theorem append_withPair {N : ℕ} (w : Fin N → ι ⊕ ι) (c c' : Fin N) (i : ι) (v : Fin 2 → ι ⊕ ι) :
    Fin.append (withPair w c c' i) v =
      withPair (Fin.append w v) (Fin.castAdd 2 c) (Fin.castAdd 2 c') i := by
  funext d
  refine Fin.addCases (fun d => ?_) (fun d => ?_) d
  · rw [Fin.append_left, withPair, withPair]
    simp only [update_apply, Fin.append_left, (Fin.castAdd_injective N 2).eq_iff]
  · have h : ∀ e : Fin N, Fin.natAdd N d ≠ Fin.castAdd 2 e := fun e h => by
      have := congrArg Fin.val h
      have := e.2
      simp at *
      omega
    rw [Fin.append_right, withPair, update_of_ne (h c'), update_of_ne (h c), Fin.append_right]

variable [Fintype ι] [DecidableEq ι]

/-- The product of the coefficients of two vertices. -/
def pairValue (V : Interaction 0 P.M ι) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) (τ : Fin (0 + 2) → V.Monomial) : ℝ :=
  wedgeValue [V.coeffAt (τ 0) x, V.coeffAt (τ 1) x] v

/-- A conjugate pair at one of two vertices contributes nothing. -/
theorem sum_graphSum_withPair_eq_zero (hV : V.IsUnimodular) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) :
    ∀ (a b : ℕ) {N : ℕ} (w : Fin N → ι ⊕ ι) (place : Fin N → Fin (0 + 2)) {c c' : Fin N},
      c ≠ c' → place c = place c' → ∑ i, graphSum V G (withPair w c c' i) place (edgesOf a b)
        (fun τ _ => pairValue V x v τ) = 0 := by
  have hcast : ∀ {N : ℕ} {place : Fin N → Fin (0 + 2)} {c c' : Fin N} (z : Fin 2 → Fin (0 + 2)),
      place c = place c' → Fin.append place z (Fin.castAdd 2 c) =
        Fin.append place z (Fin.castAdd 2 c') := fun z h => by
    rw [Fin.append_left, Fin.append_left, h]
  intro a
  induction a with
  | zero =>
    intro b
    induction b with
    | zero =>
      intro N w place c c' hne hp
      rw [edgesOf_zero]
      exact sum_graphSum_noEdges_eq_zero hV w place hne hp x v
    | succ b ih =>
      intro N w place c c' hne hp
      have h : ((b : ℝ) + 1) * ∑ i, graphSum V G (withPair w c c' i) place (edgesOf 0 (b + 1))
          (fun τ _ => pairValue V x v τ) = 0 := by
        rw [Finset.mul_sum]
        refine (Finset.sum_congr rfl fun i _ => graphSum_cut (withPair w c c' i) place
          (edgesOf 0 (b + 1)) Fin.zero_ne_one.symm rfl _).trans (Finset.sum_comm.trans
            (Finset.sum_eq_zero fun j _ => ?_))
        simp only [append_withPair, edgesOf_sub_right]
        exact ih _ _ ((Fin.castAdd_injective N 2).ne hne) (hcast _ hp)
      exact (mul_eq_zero.1 h).resolve_left (by positivity)
  | succ a ih =>
    intro b N w place c c' hne hp
    have h : ((a : ℝ) + 1) * ∑ i, graphSum V G (withPair w c c' i) place (edgesOf (a + 1) b)
        (fun τ _ => pairValue V x v τ) = 0 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun i _ => graphSum_cut (withPair w c c' i) place
        (edgesOf (a + 1) b) Fin.zero_ne_one rfl _).trans (Finset.sum_comm.trans
          (Finset.sum_eq_zero fun j _ => ?_))
      simp only [append_withPair, edgesOf_sub_left]
      exact ih _ _ _ ((Fin.castAdd_injective N 2).ne hne) (hcast _ hp)
    exact (mul_eq_zero.1 h).resolve_left (by positivity)

variable (V G) in
/-- The sum over the joinings of two vertices by `a` edges from the first to the second and `b` in
the other direction, with all places of the external fields. -/
def pairTotal (x : P.M) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) {N : ℕ}
    (w : Fin N → ι ⊕ ι) (a b : ℕ) : ℝ :=
  ∑ place : Fin N → Fin (0 + 2),
    graphSum V G w place (edgesOf a b) fun τ _ => pairValue V x v τ

/-- **A conjugate pair among the external fields** joins the vertices by one more edge. -/
theorem sum_pairTotal_append (hV : V.IsUnimodular) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) {N : ℕ} (w : Fin N → ι ⊕ ι) (a b : ℕ) :
    ∑ i, pairTotal V G x v (Fin.append w ![Sum.inl i, Sum.inr i]) a b =
      (a + 1) * pairTotal V G x v w (a + 1) b + (b + 1) * pairTotal V G x v w a (b + 1) := by
  have hword : ∀ j : ι, ∃ w' : Fin (N + 2) → ι ⊕ ι, ∀ i, Fin.append w ![Sum.inl i, Sum.inr i] =
      withPair w' (Fin.natAdd N 0) (Fin.natAdd N 1) i := fun j => by
    refine ⟨Fin.append w ![Sum.inl j, Sum.inr j], fun i => funext fun d => ?_⟩
    refine Fin.addCases (fun d => ?_) (fun d => ?_) d
    · have h : ∀ e : Fin 2, Fin.castAdd 2 d ≠ Fin.natAdd N e := fun e h => by
        have := congrArg Fin.val h
        have := d.2
        simp at *
        omega
      rw [Fin.append_left, withPair, update_of_ne (h 1), update_of_ne (h 0), Fin.append_left]
    · have h : (Fin.natAdd N (0 : Fin 2)) ≠ Fin.natAdd N 1 := by simp [Fin.ext_iff]
      rw [Fin.append_right, withPair]
      obtain rfl | rfl : d = 0 ∨ d = 1 := by fin_cases d <;> simp
      · rw [update_of_ne h, update_self]
        rfl
      · rw [update_self]
        rfl
  have hloop : ∀ (place : Fin N → Fin (0 + 2)) (u : Fin (0 + 2)),
      ∑ i, graphSum V G (Fin.append w ![Sum.inl i, Sum.inr i]) (Fin.append place ![u, u])
        (edgesOf a b) (fun τ _ => pairValue V x v τ) = 0 := fun place u => by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
    · exact Finset.sum_eq_zero fun i => hι.elim i
    obtain ⟨w', hw'⟩ := hword j
    simp only [hw']
    refine sum_graphSum_withPair_eq_zero hV x v a b _ _ (by simp [Fin.ext_iff]) ?_
    rw [Fin.append_right, Fin.append_right]
    rfl
  have h1 := fun place : Fin N → Fin (0 + 2) => graphSum_cut (V := V) (G := G) w place
    (edgesOf (a + 1) b) Fin.zero_ne_one rfl (fun τ => pairValue V x v τ)
  have h2 := fun place : Fin N → Fin (0 + 2) => graphSum_cut (V := V) (G := G) w place
    (edgesOf a (b + 1)) Fin.zero_ne_one.symm rfl (fun τ => pairValue V x v τ)
  simp only [edgesOf_sub_left, edgesOf_sub_right] at h1 h2
  simp only [pairTotal]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl fun place _ => h1 place,
    Finset.sum_congr rfl fun place _ => h2 place, ← Finset.sum_add_distrib]
  simp only [← (Fin.appendEquiv N 2).sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun place _ => ?_
  rw [Finset.sum_comm, ← (finTwoArrowEquiv (Fin (0 + 2))).symm.sum_comp, Fintype.sum_prod_type]
  have h00 := hloop place 0
  have h11 := hloop place 1
  refine (Fin.sum_univ_two _).trans ((congrArg₂ (· + ·) (Fin.sum_univ_two _)
    (Fin.sum_univ_two _)).trans ?_)
  refine (congrArg₂ (· + ·) (congrArg (· + _) h00) (congrArg (_ + ·) h11)).trans ?_
  rw [zero_add, add_zero]
  rfl

/-- The difference of the two ways of putting two values on the edges of two vertices. -/
def edgeValue (p m : ℝ) (a b : ℕ) : ℝ :=
  p ^ a * m ^ b - m ^ a * p ^ b

/-- The derivative when both values change alike. -/
theorem hasDerivAt_edgeValue (p m d : ℝ) (a b : ℕ) :
    HasDerivAt (fun d => edgeValue (p + d) (m + d) a b)
      (a * edgeValue (p + d) (m + d) (a - 1) b + b * edgeValue (p + d) (m + d) a (b - 1)) d := by
  have h : ∀ (c : ℝ) (k : ℕ), HasDerivAt (fun d => (c + d) ^ k) (k * (c + d) ^ (k - 1)) d :=
    fun c k => by simpa using ((hasDerivAt_id' d).const_add c).fun_pow k
  refine (((h p a).fun_mul (h m b)).fun_sub ((h m a).fun_mul (h p b))).congr_deriv ?_
  simp only [edgeValue]
  ring

variable (V G) in
/-- The total over all graphs with two vertices and `N` edges. -/
def pairFace (x : P.M) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) (p m : ℝ) {r : ℕ}
    (w : Fin r → ι ⊕ ι) (N : ℕ) : ℝ :=
  ∑ c ∈ Finset.antidiagonal N, edgeValue p m c.1 c.2 * pairTotal V G x v w c.1 c.2

/-- **The total depends on the difference of the two values only.** -/
theorem pairFace_add (hV : V.IsUnimodular) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) (p m : ℝ)
    (h : ∀ (N : ℕ) {r : ℕ} (w : Fin r → ι ⊕ ι), pairFace V G x v p m w N = 0) (d : ℝ) (N : ℕ) :
    ∀ {r : ℕ} (w : Fin r → ι ⊕ ι), pairFace V G x v (p + d) (m + d) w N = 0 := by
  induction N generalizing d with
  | zero =>
    intro r w
    simp [pairFace, edgeValue]
  | succ N ih =>
    intro r w
    have hderiv : ∀ d, HasDerivAt (fun d => pairFace V G x v (p + d) (m + d) w (N + 1))
        (∑ i, pairFace V G x v (p + d) (m + d) (Fin.append w ![Sum.inl i, Sum.inr i]) N) d := by
      intro d
      refine (HasDerivAt.fun_sum fun c _ =>
        (hasDerivAt_edgeValue p m d c.1 c.2).mul_const (pairTotal V G x v w c.1 c.2)).congr_deriv ?_
      simp only [add_mul, Finset.sum_add_distrib]
      rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
      simp only [pairFace]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, sum_pairTotal_append hV, mul_add, Finset.sum_add_distrib]
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => ?_)
        (Finset.sum_congr rfl fun c _ => ?_) <;> ring
    have hzero : ∀ d, deriv (fun d => pairFace V G x v (p + d) (m + d) w (N + 1)) d = 0 := fun d =>
      (hderiv d).deriv.trans (Finset.sum_eq_zero fun i _ => ih d _)
    have hconst := is_const_of_deriv_eq_zero (fun d => (hderiv d).differentiableAt) hzero d 0
    simp only [add_zero] at hconst
    exact hconst.trans (h _ w)

end FurtherTheorems.BVBFVGluing

end
