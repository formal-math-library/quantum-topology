/-
The derivatives of a frame along two parameters commute.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.PoissonCubic
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Germ
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Frames whose derivatives along the parameters are given by tensors

Let the derivatives of a vector function `Z` along the parameters be `q_i(Z) b`, up to multiples of
`Z`, with matrices `q_i` of homogeneous polynomials whose coefficients depend on the parameters.
The derivatives along two parameters commute; this is an identity between `q_i`, `q_j`, their
exterior derivative `r`, and the derivatives of `b`.

## Main results

* `FurtherTheory.Faithful.SecondOrder.exists_fderiv_eval`: the derivative of the values of a
  homogeneous polynomial with smooth coefficients.
* `FurtherTheory.Faithful.SecondOrder.exists_commutator`
-/

open Filter Matrix MvPolynomial
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful.SecondOrder

open smoothGerm

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The germ of a polynomial of functions. -/
theorem isGermOf_aeval {σ : Type*} {x : E} {γ : σ → smoothGerm x} {f : σ → E → ℂ}
    (h : ∀ i, IsGermOf (γ i) (f i)) (P : MvPolynomial σ ℂ) :
    IsGermOf (aeval γ P) fun y => eval (fun i => f i y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [algHom_C, eval_C]; rfl
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P i hP => simpa only [map_mul, aeval_X, eval_X] using hP.mul (h i)

/-- The derivative of a vector function by the germs of its components. -/
theorem value_deriv {x : E} {f : E → Fin m → ℂ} (hf : DifferentiableAt ℝ f x)
    {γ : Fin m → smoothGerm x} (hγ : ∀ a, IsGermOf (γ a) fun y => f y a) (v : E) (a : Fin m) :
    value x (smoothGerm.deriv v (γ a)) = fderiv ℝ f x v a := by
  rw [((hγ a).deriv v).value_eq]
  exact congrArg (fun L : E →L[ℝ] ℂ => L v) ((hasFDerivAt_apply a _).comp x hf.hasFDerivAt).fderiv

/-- The homogeneous polynomials of one degree are sums over the same monomials. -/
theorem exists_eq_sum_monomial (m l : ℕ) : ∃ S : Finset (Fin m →₀ ℕ), ∀ R : MvPolynomial (Fin m) ℂ,
    R.IsHomogeneous l → R = ∑ s ∈ S, coeff s R • monomial s 1 := by
  have hfin : {e : Fin m →₀ ℕ | e.degree ≤ l}.Finite := Finsupp.finite_of_degree_le l
  refine ⟨hfin.toFinset, fun R hR => ?_⟩
  conv_lhs => rw [as_sum R]
  refine (Finset.sum_subset (fun e he => ?_) fun e _ he => ?_).trans
    (Finset.sum_congr rfl fun s _ => by rw [smul_monomial, smul_eq_mul, mul_one])
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← hR (mem_support_iff.1 he),
      Finsupp.degree_eq_weight_one]
    rfl
  · rw [notMem_support_iff.1 he, monomial_zero]

section Coefficients

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : ℕ}
  {P : V → MvPolynomial (Fin m) ℂ} {p : V} (hP : ∀ᶠ u in 𝓝 p, (P u).IsHomogeneous l)
  (hPs : ∀ s, ContDiffAt ℝ ∞ (fun u => (P u).coeff s) p) {Z : V → Fin m → ℂ}
  (hZ : ContDiffAt ℝ ∞ Z p)

include hP hPs hZ

/-- The values of a homogeneous polynomial with smooth coefficients are smooth. -/
theorem contDiffAt_eval_of_coeff : ContDiffAt ℝ ∞ (fun u => eval (Z u) (P u)) p := by
  obtain ⟨S, hS⟩ := exists_eq_sum_monomial m l
  have h : ContDiffAt ℝ ∞ (fun u => ∑ s ∈ S, (P u).coeff s * eval (Z u) (monomial s (1 : ℂ))) p :=
    ContDiffAt.sum fun s _ => (hPs s).mul (isGermOf_aeval (x := p)
      (fun a => isGermOf_mk (contDiffAt_pi.1 hZ a)) (monomial s (1 : ℂ))).contDiffAt
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hP] with u hu
  conv_lhs => rw [hS _ hu]
  simp only [map_sum, smul_eval]

/-- The derivative of the values of a homogeneous polynomial with smooth coefficients. -/
theorem exists_fderiv_eval (v : V) : ∃ R : MvPolynomial (Fin m) ℂ,
    (∀ s, R.coeff s = fderiv ℝ (fun u => (P u).coeff s) p v) ∧
      fderiv ℝ (fun u => eval (Z u) (P u)) p v = eval (Z p) R +
        ∑ d, eval (Z p) (pderiv d (P p)) * fderiv ℝ Z p v d := by
  classical
  obtain ⟨S, hS⟩ := exists_eq_sum_monomial m l
  let z : Fin m → smoothGerm p := fun a => smoothGerm.mk _ (contDiffAt_pi.1 hZ a)
  have hz : ∀ a, IsGermOf (z a) fun x => Z x a := fun a => isGermOf_mk _
  let κ : (Fin m →₀ ℕ) → smoothGerm p := fun s => smoothGerm.mk _ (hPs s)
  have hκ : ∀ s, IsGermOf (κ s) fun u => (P u).coeff s := fun s => isGermOf_mk _
  have hg : IsGermOf (∑ s ∈ S, κ s * aeval z (monomial s (1 : ℂ))) fun u => eval (Z u) (P u) := by
    refine (IsGermOf.sum fun s _ => (hκ s).mul (isGermOf_aeval hz _)).congr ?_
    filter_upwards [hP] with u hu
    conv_rhs => rw [hS _ hu]
    simp only [map_sum, smul_eval]
  refine ⟨∑ s ∈ S, fderiv ℝ (fun u => (P u).coeff s) p v • monomial s 1, fun s => ?_, ?_⟩
  · simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']
    split_ifs with hs
    · rfl
    · have h1 : (fun u => (P u).coeff s) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [hP] with u hu
        rw [hS _ hu]
        simp [coeff_sum, coeff_monomial, hs]
      rw [h1.fderiv_eq]
      simp
  have h1 : ∀ s, value p (smoothGerm.deriv v (κ s)) = fderiv ℝ (fun u => (P u).coeff s) p v :=
    fun s => ((hκ s).deriv v).value_eq
  have h2 : ∀ d, eval (Z p) (pderiv d (P p)) =
      ∑ s ∈ S, coeff s (P p) * eval (Z p) (pderiv d (monomial s 1)) := fun d => by
    conv_lhs => rw [hS _ hP.self_of_nhds]
    simp only [map_sum, Derivation.map_smul, smul_eval]
  rw [← (hg.deriv v).value_eq]
  simp only [map_sum, Derivation.leibniz, derivation_aeval, map_add, smul_eq_mul, map_mul, h1, h2,
    value_deriv (hZ.differentiableAt (by simp)) hz, (hκ _).value_eq, (isGermOf_aeval hz _).value_eq,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, smul_eval]
  rw [add_comm, Finset.sum_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ => mul_comm _ _) ?_
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm

end Coefficients

section Commutator

variable {N : ℕ} {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}
  {W : Set (EuclideanSpace ℝ (Fin N))} {O : Set E} {Z b : EuclideanSpace ℝ (Fin N) × E → Fin m → ℂ}

/-- The coefficient of `Z` in the derivative of `Z` along a parameter. -/
def scalarPart (q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ)
    (Z b : EuclideanSpace ℝ (Fin N) × E → Fin m → ℂ) (i : Fin N)
    (p : EuclideanSpace ℝ (Fin N) × E) : ℂ :=
  b p ⬝ᵥ fderiv ℝ Z p (EuclideanSpace.single i 1, 0) -
    b p ⬝ᵥ (Matrix.of fun a e => eval (Z p) (q p.1 i a e)) *ᵥ b p

/-- **The derivatives of the frame along two parameters commute**, in terms of the tensors, of their
exterior derivative `r` and of the derivatives of the covector. -/
theorem exists_commutator (hW : IsOpen W) (hO : IsOpen O)
    (hq2 : ∀ y ∈ W, ∀ i a e, (q y i a e).IsHomogeneous 2)
    (hqs : ∀ i a e s, ContDiffOn ℝ ∞ (fun y => (q y i a e).coeff s) W)
    (hZ : ContDiffOn ℝ ∞ Z (W ×ˢ O)) (hb : ContDiffOn ℝ ∞ b (W ×ˢ O))
    (hbZ : ∀ y ∈ W, ∀ x ∈ O, b (y, x) ⬝ᵥ Z (y, x) = 1)
    (hi : ∀ y ∈ W, ∀ x ∈ O, ∀ i, ∃ μ : ℂ, fderiv ℝ Z (y, x) (EuclideanSpace.single i 1, 0) =
      (Matrix.of fun a e => eval (Z (y, x)) (q y i a e)) *ᵥ b (y, x) + μ • Z (y, x))
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W) {i j : Fin N}
    {r : Fin m → Fin m → MvPolynomial (Fin m) ℂ}
    (hr : ∀ a e s, (r a e).coeff s =
      deriv (fun t : ℝ => (q (y + t • EuclideanSpace.single i 1) j a e).coeff s) 0 -
        deriv (fun t : ℝ => (q (y + t • EuclideanSpace.single j 1) i a e).coeff s) 0)
    {x : E} (hx : x ∈ O) : ∃ l : ℂ, ∀ a,
      ∑ e, eval (Z (y, x)) (r a e) * b (y, x) e +
        (∑ e, (∑ d, eval (Z (y, x)) (pderiv d (q y j a e)) *
            fderiv ℝ Z (y, x) (EuclideanSpace.single i 1, 0) d) * b (y, x) e +
          ∑ e, eval (Z (y, x)) (q y j a e) *
            fderiv ℝ b (y, x) (EuclideanSpace.single i 1, 0) e +
          scalarPart q Z b j (y, x) * fderiv ℝ Z (y, x) (EuclideanSpace.single i 1, 0) a) -
        (∑ e, (∑ d, eval (Z (y, x)) (pderiv d (q y i a e)) *
            fderiv ℝ Z (y, x) (EuclideanSpace.single j 1, 0) d) * b (y, x) e +
          ∑ e, eval (Z (y, x)) (q y i a e) *
            fderiv ℝ b (y, x) (EuclideanSpace.single j 1, 0) e +
          scalarPart q Z b i (y, x) * fderiv ℝ Z (y, x) (EuclideanSpace.single j 1, 0) a) =
      l * Z (y, x) a := by
  have hWO : W ×ˢ O ∈ 𝓝 (y, x) := (hW.prod hO).mem_nhds ⟨hy, hx⟩
  have hZp := hZ.contDiffAt hWO
  have hbp := hb.contDiffAt hWO
  let z : Fin m → smoothGerm (y, x) := fun a => smoothGerm.mk _ (contDiffAt_pi.1 hZp a)
  let β : Fin m → smoothGerm (y, x) := fun a => smoothGerm.mk _ (contDiffAt_pi.1 hbp a)
  have hz : ∀ a, IsGermOf (z a) fun x => Z x a := fun a => isGermOf_mk _
  have hβ : ∀ a, IsGermOf (β a) fun x => b x a := fun a => isGermOf_mk _
  have hP : ∀ i a e, ∀ᶠ u : EuclideanSpace ℝ (Fin N) × E in 𝓝 (y, x),
      (q u.1 i a e).IsHomogeneous 2 := fun i a e => by
    filter_upwards [hWO] with u hu using hq2 _ hu.1 i a e
  have hPs : ∀ i a e s, ContDiffAt ℝ ∞
      (fun u : EuclideanSpace ℝ (Fin N) × E => (q u.1 i a e).coeff s) (y, x) := fun i a e s =>
    ((hqs i a e s).contDiffAt (hW.mem_nhds hy)).comp (y, x) contDiffAt_fst
  let Q : Fin N → Fin m → Fin m → smoothGerm (y, x) := fun i a e =>
    smoothGerm.mk _ (contDiffAt_eval_of_coeff (hP i a e) (hPs i a e) hZp)
  have hQ : ∀ i a e, IsGermOf (Q i a e) fun u => eval (Z u) (q u.1 i a e) := fun i a e =>
    isGermOf_mk _
  have hcoord : ∀ {u : EuclideanSpace ℝ (Fin N) × E}, u ∈ W ×ˢ O → ∀ a v,
      fderiv ℝ (fun u => Z u a) u v = fderiv ℝ Z u v a := fun {u} hu a v => by
    have hd := (hZ.contDiffAt ((hW.prod hO).mem_nhds hu)).differentiableAt (by simp)
    exact congrArg (fun L : EuclideanSpace ℝ (Fin N) × E →L[ℝ] ℂ => L v)
      ((hasFDerivAt_apply a _).comp u hd.hasFDerivAt).fderiv
  have hν : ∀ i, ContDiffAt ℝ ∞ (scalarPart q Z b i) (y, x) := fun i => by
    refine ((IsGermOf.sum fun a (_ : a ∈ Finset.univ) => (hβ a).mul ((hz a).deriv
      (EuclideanSpace.single i 1, 0))).sub (IsGermOf.sum fun a (_ : a ∈ Finset.univ) => (hβ a).mul
        (IsGermOf.sum fun e (_ : e ∈ Finset.univ) =>
          (hQ i a e).mul (hβ e)))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hWO] with u hu
    simp only [hcoord hu]
    rfl
  let ν : Fin N → smoothGerm (y, x) := fun i => smoothGerm.mk _ (hν i)
  have hνg : ∀ i, IsGermOf (ν i) (scalarPart q Z b i) := fun i => isGermOf_mk _
  have h1 : ∀ i a, smoothGerm.deriv (EuclideanSpace.single i 1, 0) (z a) =
      ∑ e, Q i a e * β e + ν i * z a := fun i a => by
    refine ((hz a).deriv _).ext ((IsGermOf.sum fun e _ => (hQ i a e).mul (hβ e)).add
      ((hνg i).mul (hz a))) ?_
    filter_upwards [hWO] with u hu
    obtain ⟨μ, hμ⟩ := hi u.1 hu.1 u.2 hu.2 i
    have h2 : scalarPart q Z b i u = μ := by
      rw [scalarPart, hμ, dotProduct_add, dotProduct_smul, hbZ _ hu.1 _ hu.2, smul_eq_mul, mul_one,
        add_sub_cancel_left]
    rw [hcoord hu, h2, hμ]
    rfl
  have hQd : ∀ i j a e, ∃ R : MvPolynomial (Fin m) ℂ,
      (∀ s, R.coeff s = deriv (fun t : ℝ =>
        (q (y + t • EuclideanSpace.single i 1) j a e).coeff s) 0) ∧
      value (y, x) (smoothGerm.deriv (EuclideanSpace.single i 1, 0) (Q j a e)) =
        eval (Z (y, x)) R + ∑ d, eval (Z (y, x)) (pderiv d (q y j a e)) *
          fderiv ℝ Z (y, x) (EuclideanSpace.single i 1, 0) d := fun i j a e => by
    obtain ⟨R, hR, hR'⟩ := exists_fderiv_eval (hP j a e) (hPs j a e) hZp
      (EuclideanSpace.single i 1, 0)
    refine ⟨R, fun s => ?_, ((hQ j a e).deriv _).value_eq.trans hR'⟩
    rw [hR]
    have h3 := ((hqs j a e s).contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
    have h4 := HasFDerivAt.comp (f := Prod.fst) (y, x) h3.hasFDerivAt hasFDerivAt_fst
    rw [HasDerivAt.deriv (h3.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single i 1))]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin N) × E →L[ℝ] ℂ =>
      L (EuclideanSpace.single i 1, 0)) h4.fderiv
  choose R hR hR' using hQd
  have hrR : ∀ a e, eval (Z (y, x)) (r a e) =
      eval (Z (y, x)) (R i j a e) - eval (Z (y, x)) (R j i a e) := fun a e => by
    rw [← map_sub]
    exact congrArg _ (by ext s; rw [coeff_sub, hR, hR, hr])
  refine ⟨value (y, x) (smoothGerm.deriv (EuclideanSpace.single j 1, 0) (ν i)) -
    value (y, x) (smoothGerm.deriv (EuclideanSpace.single i 1, 0) (ν j)), fun a => ?_⟩
  have h5 := congrArg (value (y, x)) (deriv_comm (EuclideanSpace.single i 1, 0)
    (EuclideanSpace.single j 1, 0) (z a))
  rw [h1 j, h1 i] at h5
  have hZd := hZp.differentiableAt (n := ∞) (by simp)
  have hbd := hbp.differentiableAt (n := ∞) (by simp)
  simp only [map_add, map_sum, Derivation.leibniz, smul_eq_mul, map_mul, hR', (hβ _).value_eq,
    (hz _).value_eq, (hνg _).value_eq, (hQ _ _ _).value_eq, value_deriv hZd hz,
    value_deriv hbd hβ] at h5
  simp only [mul_comm (b (y, x) _), add_mul, Finset.sum_add_distrib] at h5
  simp only [hrR, sub_mul, Finset.sum_sub_distrib]
  linear_combination h5

end Commutator

end FurtherTheory.Faithful.SecondOrder
