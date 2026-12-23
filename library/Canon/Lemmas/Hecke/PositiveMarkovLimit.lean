import Canon.Hecke.Star
import Canon.Lemmas.Hecke.ConjAnti
import Canon.Lemmas.Hecke.MarkovFamily
import Canon.Lemmas.Hecke.WeightedTrace
import Mathlib.Analysis.Real.Sqrt

/-!
# Positive definite Markov traces on the tower of Hecke algebras

For a real parameter `q > 0`, `q ≠ 1`, and every real `η` in the closed interval between
`1 / (1 + q)` and `q / (1 + q)`, the tower of complex Hecke algebras `HeckeAlgebraB ℂ (q - 1) q n`
carries a normalised family of traces, compatible with the tower maps, satisfying the Markov
property with constant `q - η * (1 + q)`, and positive definite with respect to the
conjugate-linear anti-automorphism `HeckeAlgebraB.conjAnti` (`exists_positive_markov_family`).

The traces are the weighted traces of the tensor-space representations on words in the letters
`ℕ ⊕ₗ ℕᵒᵈ`, for geometric weights with ratio `min q q⁻¹`; the lower block of letters has one
of the two eigenvalues `q`, `-1` and the upper block the other one, and the position of `η` in
the interval is the total mass of the lower block.

## Positivity

For real parameters the exchange operators have real symmetric coefficients, so the tensor-space
representation turns `HeckeAlgebraB.conjAnti` into the conjugate transpose of coefficients
(`rep_conjAnti`).  Hence the weighted trace of `conjAnti x * x` is a sum of nonnegative real
numbers, and it is positive as soon as `x` does not kill the basis vector of some word of
positive weight (`wtr_rep_conjAnti_mul_self`); positive definiteness then follows from the
faithfulness of the representation on words with distinct letters of positive weight.

## The limit

The maps `HeckeAlgebraB.conjAnti` on the stages of the tower are star structures in the sense of
`HeckeAlgebraB.IsStarStructure` and induce a map `HeckeAlgebraB.limitConjAnti` on the inductive
limit; the family of traces induces a Markov trace on the limit that is positive definite for
this map (`exists_positive_markovTrace_limit`).
-/

namespace HeckeAlgebraB
namespace TensorRep

open scoped ComplexConjugate

section Adjoint

variable {I : Type*} {P : Type*}

/-- If the coefficients of `A` are the conjugate-transposed coefficients of `B`, the diagonal
coefficients of `A * B` are the squared lengths of the columns of `B`. -/
theorem adj_mul_apply {A B : Module.End ℂ ((P → I) →₀ ℂ)}
    (h : ∀ f g, A (bas g) f = conj (B (bas f) g)) (f : P → I) :
    (A * B) (bas f) f = ((∑ g ∈ (B (bas f)).support, ‖B (bas f) g‖ ^ 2 : ℝ) : ℂ) := by
  rw [Module.End.mul_apply, apply_eq_sum, Finsupp.sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [h, Complex.mul_conj']
  push_cast
  rfl

variable {d : I → ℝ}

/-- If the coefficients of `A` are the conjugate-transposed coefficients of `B`, the weighted
trace of `A * B` is a real number, at least the weight of any word times the squared length of
the corresponding column of `B`. -/
theorem wtr_adj_mul (hd : ∀ i, 0 ≤ d i) (h1 : HasSum d 1) {n : ℕ}
    {A B : Module.End ℂ ((Fin n → I) →₀ ℂ)} (h : ∀ f g, A (bas g) f = conj (B (bas f) g))
    (hAB : EntryBdd (A * B)) (f₀ : Fin n → I) :
    (wtr d (A * B)).im = 0 ∧
      wt d f₀ * ∑ g ∈ (B (bas f₀)).support, ‖B (bas f₀) g‖ ^ 2 ≤ (wtr d (A * B)).re := by
  set r : (Fin n → I) → ℝ := fun f => wt d f * ∑ g ∈ (B (bas f)).support, ‖B (bas f) g‖ ^ 2
    with hr
  have hr' : ∀ f, (wt d f : ℂ) * (A * B) (bas f) f = ((r f : ℝ) : ℂ) := by
    intro f
    rw [adj_mul_apply h, hr]
    push_cast
    rfl
  have hsum : Summable r := by
    have := summable_wtr hd h1 hAB
    rw [funext hr'] at this
    exact Complex.summable_ofReal.mp this
  have hw : wtr d (A * B) = ((∑' f, r f : ℝ) : ℂ) := by
    unfold wtr
    rw [tsum_congr hr', Complex.ofReal_tsum]
  rw [hw]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact hsum.le_tsum f₀ fun f _ =>
    mul_nonneg (wt_nonneg hd f) (Finset.sum_nonneg fun g _ => by positivity)

variable [LinearOrder I]

/-- The diagonal coefficients of the exchange operators with real parameters are real. -/
theorem conj_alpha (q : ℝ) (c : I → ℝ) (a b : I) :
    conj (alpha (q : ℂ) (fun i => (c i : ℂ)) a b) = alpha (q : ℂ) (fun i => (c i : ℂ)) a b := by
  unfold alpha
  split_ifs <;> simp [Complex.conj_ofReal]

/-- The off-diagonal coefficients of the exchange operators with real parameters are real. -/
theorem conj_beta (s : ℝ) (a b : I) : conj (beta (s : ℂ) a b) = beta (s : ℂ) a b := by
  unfold beta
  split_ifs <;> simp [Complex.conj_ofReal]

/-- For real parameters, the tensor-space representation turns the conjugate-linear
anti-automorphism into the conjugate transpose of coefficients. -/
theorem rep_conjAnti (q s : ℝ) (c : I → ℝ) (hs : (s : ℂ) * (s : ℂ) = (q : ℂ))
    (hc : ∀ i, (c i : ℂ) = (q : ℂ) ∨ (c i : ℂ) = -1) {n : ℕ}
    (x : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n) (f g : Fin n → I) :
    rep (q : ℂ) (s : ℂ) (fun i => (c i : ℂ)) hs hc n (conjAnti q n x) (bas g) f =
      conj (rep (q : ℂ) (s : ℂ) (fun i => (c i : ℂ)) hs hc n x (bas f) g) := by
  classical
  induction x using Induced.induction_left generalizing f g with
  | h1 =>
    rw [conjAnti_one, map_one, Module.End.one_apply, Module.End.one_apply, bas_apply, bas_apply]
    by_cases hfg : f = g
    · rw [if_pos hfg, if_pos hfg.symm, map_one]
    · rw [if_neg hfg, if_neg fun h => hfg h.symm, map_zero]
  | hadd x y hx hy =>
    rw [conjAnti_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      Finsupp.add_apply, Finsupp.add_apply, hx, hy, map_add]
  | hsmul r x hx =>
    rw [conjAnti_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, hx, smul_eq_mul, smul_eq_mul, map_mul]
  | hmul i x hx =>
    rw [conjAnti_mul, conjAnti_T, map_mul, map_mul, rep_T, Module.End.mul_apply,
      Module.End.mul_apply, op_bas, op_apply, map_add, map_smul, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, hx, hx, smul_eq_mul, smul_eq_mul, map_add, map_mul,
      map_mul, conj_alpha, conj_beta]

/-- For real parameters, the weighted trace of `conjAnti x * x` in the tensor-space
representation is a positive real number as soon as `x` does not kill the basis vector of some
word of positive weight. -/
theorem wtr_rep_conjAnti_mul_self (hd : ∀ i, 0 ≤ d i) (h1 : HasSum d 1) (q s : ℝ) (c : I → ℝ)
    (hs : (s : ℂ) * (s : ℂ) = (q : ℂ)) (hc : ∀ i, (c i : ℂ) = (q : ℂ) ∨ (c i : ℂ) = -1) {n : ℕ}
    (x : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n) (f₀ : Fin n → I) (hf₀ : 0 < wt d f₀)
    (hx : rep (q : ℂ) (s : ℂ) (fun i => (c i : ℂ)) hs hc n x (bas f₀) ≠ 0) :
    (wtr d (rep (q : ℂ) (s : ℂ) (fun i => (c i : ℂ)) hs hc n (conjAnti q n x * x))).im = 0 ∧
      0 < (wtr d (rep (q : ℂ) (s : ℂ) (fun i => (c i : ℂ)) hs hc n (conjAnti q n x * x))).re := by
  have hb := entryBdd_rep (q : ℂ) (s : ℂ) (fun i => (c i : ℂ)) hs hc (conjAnti q n x * x)
  rw [map_mul] at hb ⊢
  obtain ⟨him, hre⟩ := wtr_adj_mul hd h1 (fun f g => rep_conjAnti q s c hs hc x f g) hb f₀
  refine ⟨him, lt_of_lt_of_le (mul_pos hf₀ ?_) hre⟩
  obtain ⟨g, hg⟩ := Finsupp.support_nonempty_iff.mpr hx
  refine Finset.sum_pos' (fun g _ => by positivity) ⟨g, hg, ?_⟩
  have : rep (q : ℂ) (s : ℂ) (fun i => (c i : ℂ)) hs hc n x (bas f₀) g ≠ 0 :=
    Finsupp.mem_support_iff.mp hg
  positivity

end Adjoint

end TensorRep
end HeckeAlgebraB

namespace HeckeAlgebraB

open TensorRep

/-- From letters with nonnegative weights of total mass one satisfying the Markov condition,
infinitely many of them of positive weight, the weighted traces of the tensor-space
representations form a normalised, compatible family of positive definite Markov traces on the
tower of complex Hecke algebras with real parameter. -/
theorem exists_positive_markov_family_of_weights {I : Type*} [LinearOrder I] (q s : ℝ)
    (hs : s * s = q) (hs0 : s ≠ 0) (c : I → ℝ) (hc : ∀ i, c i = q ∨ c i = -1) (d : I → ℝ)
    (hd : ∀ i, 0 ≤ d i) (h1 : HasSum d 1) (z : ℝ)
    (hz : ∀ a, HasSum (fun i => d i * alpha q c a i) z) (ι : ℕ → I)
    (hι : Function.Injective ι) (hpos : ∀ k, 0 < d (ι k)) :
    ∃ tr : ∀ n, HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n →ₗ[ℂ] ℂ,
      (∀ n, tr n 1 = 1) ∧
      (∀ n x, tr (n + 1) (incl ((q : ℂ) - 1) (q : ℂ) (Nat.le_succ n) x) = tr n x) ∧
      (∀ n x y, tr n (x * y) = tr n (y * x)) ∧
      (∀ n (x : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) (n + 1)),
        tr (n + 2) (incl ((q : ℂ) - 1) (q : ℂ) (Nat.le_succ (n + 1)) x *
          T ((q : ℂ) - 1) (q : ℂ) (n := n + 2) (Fin.last n)) = (z : ℂ) * tr (n + 1) x) ∧
      (∀ n x, x ≠ 0 →
        (tr n (conjAnti q n x * x)).im = 0 ∧ 0 < (tr n (conjAnti q n x * x)).re) := by
  have hs' : (s : ℂ) * (s : ℂ) = (q : ℂ) := by rw [← Complex.ofReal_mul, hs]
  have hc' : ∀ i, (c i : ℂ) = (q : ℂ) ∨ (c i : ℂ) = -1 := by
    intro i
    rcases hc i with h | h
    · left
      rw [h]
    · right
      rw [h]
      push_cast
      rfl
  have hs0' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have halpha : ∀ a b, alpha (q : ℂ) (fun i => (c i : ℂ)) a b = ((alpha q c a b : ℝ) : ℂ) := by
    intro a b
    unfold alpha
    split_ifs <;> push_cast <;> rfl
  have hz' : ∀ a, HasSum (fun i => (d i : ℂ) * alpha (q : ℂ) (fun i => (c i : ℂ)) a i)
      (z : ℂ) := by
    intro a
    have h := Complex.hasSum_ofReal.mpr (hz a)
    have he : (fun i => (d i : ℂ) * alpha (q : ℂ) (fun i => (c i : ℂ)) a i) =
        fun i => ((d i * alpha q c a i : ℝ) : ℂ) := by
      funext i
      rw [halpha, Complex.ofReal_mul]
    rw [he]
    exact h
  refine ⟨fun n =>
    { toFun := fun x => wtr d (rep (q : ℂ) (s : ℂ) (fun i => (c i : ℂ)) hs' hc' n x)
      map_add' := fun x y => by
        rw [map_add, wtr_add hd h1 (entryBdd_rep _ _ _ hs' hc' x) (entryBdd_rep _ _ _ hs' hc' y)]
      map_smul' := fun r x => by
        rw [map_smul, wtr_smul]
        rfl }, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    change wtr d (rep (q : ℂ) (s : ℂ) (fun i => (c i : ℂ)) hs' hc' n 1) = 1
    rw [map_one, wtr_one hd h1]
  · intro n x
    exact wtr_rep_incl hd h1 (q : ℂ) (s : ℂ) _ hs' hc' x
  · intro n x y
    exact wtr_rep_mul_comm hd h1 (q : ℂ) (s : ℂ) _ hs' hc' x y
  · intro n x
    exact wtr_rep_markov hd h1 (q : ℂ) (s : ℂ) _ hs' hc' (z : ℂ) hz' x
  · intro n x hx
    have hinj : Function.Injective fun u : Fin n => ι u := hι.comp Fin.val_injective
    refine wtr_rep_conjAnti_mul_self hd h1 q s c hs' hc' x (fun u : Fin n => ι u)
      (wt_pos fun u => hpos u) ?_
    intro h0
    apply hx
    apply orbit_injective (q : ℂ) (s : ℂ) (fun i => (c i : ℂ)) hs' hc' hs0' _ hinj
    rw [orbit_apply, h0, map_zero]

/-- The family of positive definite Markov traces attached to geometric weights on the letters
`ℕ ⊕ₗ ℕᵒᵈ`, with Markov constant `(q - 1) * m` for a lower block of total mass `m`. -/
theorem exists_positive_markov_family_of_geometric (q : ℝ) (hq : 0 < q) (r cl cu m : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (hcl : cl = q ∨ cl = -1) (hcu : cu = q ∨ cu = -1)
    (h1 : (1 - r) * cl = q - 1) (h2 : (1 - r) * cu = -((q - 1) * r)) (hm0 : 0 ≤ m)
    (hm1 : m ≤ 1) :
    ∃ tr : ∀ n, HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n →ₗ[ℂ] ℂ,
      (∀ n, tr n 1 = 1) ∧
      (∀ n x, tr (n + 1) (incl ((q : ℂ) - 1) (q : ℂ) (Nat.le_succ n) x) = tr n x) ∧
      (∀ n x y, tr n (x * y) = tr n (y * x)) ∧
      (∀ n (x : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) (n + 1)),
        tr (n + 2) (incl ((q : ℂ) - 1) (q : ℂ) (Nat.le_succ (n + 1)) x *
          T ((q : ℂ) - 1) (q : ℂ) (n := n + 2) (Fin.last n)) =
            (((q - 1) * m : ℝ) : ℂ) * tr (n + 1) x) ∧
      (∀ n x, x ≠ 0 →
        (tr n (conjAnti q n x * x)).im = 0 ∧ 0 < (tr n (conjAnti q n x * x)).re) := by
  have hc : ∀ i, geomEigen cl cu i = q ∨ geomEigen cl cu i = -1 := by
    intro i
    rcases letter_cases i with ⟨k, rfl⟩ | ⟨j, rfl⟩
    · exact hcl
    · exact hcu
  have h1r : 0 < 1 - r := by linarith
  obtain ⟨ι, hι, hpos⟩ : ∃ ι : ℕ → Lex (ℕ ⊕ ℕᵒᵈ), Function.Injective ι ∧
      ∀ k, 0 < geomWeight r m (ι k) := by
    by_cases hm : 0 < m
    · refine ⟨fun k => toLex (Sum.inl k), toLex.injective.comp Sum.inl_injective, fun k => ?_⟩
      rw [geomWeight_inl]
      positivity
    · have hm' : 0 < 1 - m := by linarith
      refine ⟨fun j => toLex (Sum.inr (OrderDual.toDual j)),
        toLex.injective.comp (Sum.inr_injective.comp OrderDual.toDual.injective), fun j => ?_⟩
      rw [geomWeight_inr]
      positivity
  exact exists_positive_markov_family_of_weights q (Real.sqrt q) (Real.mul_self_sqrt hq.le)
    (Real.sqrt_ne_zero'.mpr hq) (geomEigen cl cu) hc (geomWeight r m)
    (geomWeight_nonneg hr0.le hr1.le hm0 hm1) (hasSum_geomWeight m hr0.le hr1) ((q - 1) * m)
    (hasSum_geomWeight_mul_alpha m q cl cu hr0.le hr1 h1 h2) ι hι hpos

/-- **Positive definite Markov traces on the tower of Hecke algebras.**  For a real parameter
`q > 0`, `q ≠ 1`, and every real `η` between `1 / (1 + q)` and `q / (1 + q)`, there is a
normalised family of traces on the complex Hecke algebras `HeckeAlgebraB ℂ (q - 1) q n`,
compatible with the tower maps, with the Markov property
`tr (x * T n) = (q - η * (1 + q)) * tr x`, and positive definite for the conjugate-linear
anti-automorphism fixing the generators. -/
theorem exists_positive_markov_family (q : ℝ) (hq : 0 < q) (hq1 : q ≠ 1) (η : ℝ)
    (h : η ∈ Set.uIcc (1 / (1 + q)) (q / (1 + q))) :
    ∃ tr : ∀ n, HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n →ₗ[ℂ] ℂ,
      (∀ n, tr n 1 = 1) ∧
      (∀ n x, tr (n + 1) (incl ((q : ℂ) - 1) (q : ℂ) (Nat.le_succ n) x) = tr n x) ∧
      (∀ n x y, tr n (x * y) = tr n (y * x)) ∧
      (∀ n (x : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) (n + 1)),
        tr (n + 2) (incl ((q : ℂ) - 1) (q : ℂ) (Nat.le_succ (n + 1)) x *
          T ((q : ℂ) - 1) (q : ℂ) (n := n + 2) (Fin.last n)) =
            ((q : ℂ) - η * (1 + q)) * tr (n + 1) x) ∧
      (∀ n x, x ≠ 0 →
        (tr n (conjAnti q n x * x)).im = 0 ∧ 0 < (tr n (conjAnti q n x * x)).re) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have h1q : 0 < 1 + q := by linarith
  set m : ℝ := (q - η * (1 + q)) / (q - 1) with hm
  have hz : (((q - 1) * m : ℝ) : ℂ) = (q : ℂ) - η * (1 + q) := by
    rw [hm, mul_div_cancel₀ _ hq1']
    push_cast
    ring
  rw [Set.mem_uIcc] at h
  rcases h with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · -- the case `q > 1`
    have h1 : 1 ≤ η * (1 + q) := (div_le_iff₀ h1q).mp hlo
    have h2 : η * (1 + q) ≤ q := (le_div_iff₀ h1q).mp hhi
    have hq' : 1 < q := lt_of_le_of_ne (h1.trans h2) (Ne.symm hq1)
    have hm0 : 0 ≤ m := div_nonneg (by linarith) (by linarith)
    have hm1 : m ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hr1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq'
    have hqne : q ≠ 0 := hq.ne'
    obtain ⟨tr, ht⟩ := exists_positive_markov_family_of_geometric q hq q⁻¹ q (-1) m
      (inv_pos.mpr hq) hr1 (Or.inl rfl) (Or.inr rfl) (by field_simp) (by field_simp)
      hm0 hm1
    rw [hz] at ht
    exact ⟨tr, ht⟩
  · -- the case `q < 1`
    have h1 : q ≤ η * (1 + q) := (div_le_iff₀ h1q).mp hlo
    have h2 : η * (1 + q) ≤ 1 := (le_div_iff₀ h1q).mp hhi
    have hq' : q < 1 := lt_of_le_of_ne (h1.trans h2) hq1
    have hm0 : 0 ≤ m := div_nonneg_of_nonpos (by linarith) (by linarith)
    have hm1 : m ≤ 1 := (div_le_one_of_neg (by linarith)).mpr (by linarith)
    obtain ⟨tr, ht⟩ := exists_positive_markov_family_of_geometric q hq q (-1) q m hq hq'
      (Or.inr rfl) (Or.inl rfl) (by ring) (by ring) hm0 hm1
    rw [hz] at ht
    exact ⟨tr, ht⟩

end HeckeAlgebraB

namespace HeckeAlgebraB

variable {k : Type*} [Field k]

/-- The linear functional on the limit induced by a normalised compatible family of traces with
the Markov property for the generators, with parameter `q - η * (1 + q)`, is a Markov trace for
the idempotent generators, with the value `η` on the first of them. -/
theorem isMarkovTrace_liftLinear (q η : k) (hq : 1 + q ≠ 0)
    (tr : ∀ n, HeckeAlgebraB k (q - 1) q n →ₗ[k] k) (h1 : ∀ n, tr n 1 = 1)
    (hincl : ∀ n x, tr (n + 1) (incl (q - 1) q (Nat.le_succ n) x) = tr n x)
    (htr : ∀ n x y, tr n (x * y) = tr n (y * x))
    (hM : ∀ (n : ℕ) (x : HeckeAlgebraB k (q - 1) q (n + 1)),
      tr (n + 2) (incl (q - 1) q (Nat.le_succ (n + 1)) x * T (q - 1) q (Fin.last n)) =
        (q - η * (1 + q)) * tr (n + 1) x) :
    IsMarkovTrace q (Limit.liftLinear (q - 1) q tr hincl) ∧
      Limit.liftLinear (q - 1) q tr hincl (toLimit (q - 1) q 2 (idem q 0)) = η := by
  have key : ∀ (n : ℕ) (x : HeckeAlgebraB k (q - 1) q (n + 1)),
      tr (n + 2) (incl (q - 1) q (Nat.le_succ (n + 1)) x * idem q (Fin.last n)) =
        η * tr (n + 1) x := by
    intro n x
    have h := hM n x
    have h' := hincl (n + 1) x
    rw [idem, mul_smul_comm, mul_sub, mul_smul_comm, mul_one, map_smul, map_sub, map_smul, h, h',
      smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  refine isMarkovTrace_and_apply_idem_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [← map_one (toLimit (q - 1) q 0), Limit.liftLinear_toLimit, h1]
  · intro x y
    obtain ⟨n, x', y', rfl, rfl⟩ := exists_toLimit_eq₂ (q - 1) q x y
    rw [← map_mul, ← map_mul, Limit.liftLinear_toLimit, Limit.liftLinear_toLimit, htr]
  · intro n x
    rw [← toLimit_incl (q - 1) q (Nat.le_succ (n + 1)) x, ← map_mul, Limit.liftLinear_toLimit,
      Limit.liftLinear_toLimit, key, hincl]

variable (q : ℝ)

/-- The conjugate-linear anti-automorphism fixing the generators is a star structure in the sense
of `HeckeAlgebraB.IsStarStructure` on every stage of the tower. -/
theorem isStarStructure_conjAnti (n : ℕ) : IsStarStructure (q : ℂ) (conjAnti q n) :=
  ⟨conjAnti_add q, conjAnti_smul q, conjAnti_mul q, conjAnti_conjAnti q, conjAnti_idem q⟩

/-- **Positive definite Markov traces on the limit of the tower of Hecke algebras.**  For a real
parameter `q > 0`, `q ≠ 1`, and every real `η` between `1 / (1 + q)` and `q / (1 + q)`, the
inductive limit of the complex Hecke algebras carries a Markov trace with parameter `η`, its
value on the first idempotent generator, that is positive definite for the map
`HeckeAlgebraB.limitConjAnti` induced by the star structures. -/
theorem exists_positive_markovTrace_limit (hq : 0 < q) (hq1 : q ≠ 1) (η : ℝ)
    (h : η ∈ Set.uIcc (1 / (1 + q)) (q / (1 + q))) :
    ∃ Tr : Limit ℂ ((q : ℂ) - 1) (q : ℂ) →ₗ[ℂ] ℂ,
      (IsMarkovTrace (q : ℂ) Tr ∧
        Tr (toLimit ((q : ℂ) - 1) (q : ℂ) 2 (idem (q : ℂ) 0)) = (η : ℂ)) ∧
      ∀ a : Limit ℂ ((q : ℂ) - 1) (q : ℂ), a ≠ 0 →
        0 < (Tr (limitConjAnti q a * a)).re ∧ (Tr (limitConjAnti q a * a)).im = 0 := by
  obtain ⟨tr, h1, hincl, htr, hM, hpos⟩ := exists_positive_markov_family q hq hq1 η h
  have hq' : (1 : ℂ) + (q : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 1 + q := by linarith
    exact_mod_cast this.ne'
  refine ⟨Limit.liftLinear ((q : ℂ) - 1) (q : ℂ) tr hincl,
    isMarkovTrace_liftLinear (q : ℂ) (η : ℂ) hq' tr h1 hincl htr hM, ?_⟩
  intro a ha
  obtain ⟨n, x, rfl⟩ := exists_toLimit_eq ((q : ℂ) - 1) (q : ℂ) a
  have hx : x ≠ 0 := by
    rintro rfl
    exact ha (map_zero _)
  rw [limitConjAnti_toLimit, ← map_mul, Limit.liftLinear_toLimit]
  exact ⟨(hpos n x hx).2, (hpos n x hx).1⟩

end HeckeAlgebraB
