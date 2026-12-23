/-
The values of spheres of thickness one with dots.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleFoams
import Canon.LinkPoly.FoamEvaluation.PolynomialValue
import Mathlib.LinearAlgebra.Lagrange

/-!
# Spheres with dots

A sphere of thickness one with `k` dots has one colouring for each pigment, and their terms are, up
to the sign `-1`, those of Lagrange's formula for the leading coefficient of `T ^ k` at the nodes
`xⱼ`.  So with `N - 1` dots its value is `-1`.

* `GlFoam.Witness.evaluation_dotSphere`: the sum over the pigments.
* `GlFoam.Witness.polynomialValue_dotSphere`: **the value with `N - 1` dots.**
-/

open GlFoam.Triangulation

namespace GlFoam.Witness

variable {N : ℕ}

/-- The sphere of thickness one with `k` dots. -/
noncomputable def dotSphere (k : ℕ) : DecoratedFoam (Fin 4) :=
  { sphere 1 one_pos with
    decoration := fun _ => ⟨MvPolynomial.esymm _ ℤ 1 ^ k,
      pow_mem (MvPolynomial.esymm_isSymmetric _ _ 1) _⟩ }

/-- The sphere has one facet. -/
theorem subsingleton_facet_sphere : Subsingleton (Facet sphereVertex) := by
  refine ⟨?_⟩
  rintro ⟨a⟩ ⟨b⟩
  exact Quot.eqvGen_sound (FiniteCheck.eqvGen_of_mem_reach (RegularAdj sphereVertex) (n := 3)
    ((by decide +kernel :
      ∀ t t' : Fin 4, t' ∈ FiniteCheck.reach (RegularAdj sphereVertex) 3 t) a b))

/-- The sphere of thickness one coloured by the pigment `i`. -/
def pigmentColour (i : Fin N) : Colouring N (sphere 1 one_pos) :=
  ⟨fun _ => {i}, fun _ => Finset.card_singleton i,
    fun s h => absurd h.1 (by revert s; decide +kernel)⟩

/-- These are all its colourings. -/
theorem bijective_pigmentColour : Function.Bijective (pigmentColour (N := N)) := by
  have : Subsingleton (Facet (sphere 1 one_pos).vertex) := subsingleton_facet_sphere
  refine ⟨fun i j h => Finset.singleton_inj.1 (congrArg (fun c : Colouring N (sphere 1 one_pos) =>
    c.1 (facetOf sphereVertex 0)) h), fun c => ?_⟩
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (c.2.1 (facetOf sphereVertex 0))
  exact ⟨i, Subtype.ext (funext fun f => hi.symm.trans (congrArg c.1 (Subsingleton.elim _ _)))⟩

/-- The numerator of a colouring is a power of the variable of its pigment. -/
theorem numerator_dotSphere (k : ℕ) (i : Fin N) :
    (dotSphere k).numerator (pigmentColour i) = MvPolynomial.X i ^ k := by
  have : Subsingleton (Facet (dotSphere k).vertex) := subsingleton_facet_sphere
  unfold DecoratedFoam.numerator
  refine (Finset.prod_eq_single (ι := Facet (dotSphere k).vertex) (facetOf sphereVertex 0)
    (fun f _ hf => absurd (Subsingleton.elim _ _) hf)
    fun hf => (hf (@Finset.mem_univ _ (_) _)).elim).trans ?_
  change MvPolynomial.rename (({i} : Finset (Fin N)).orderEmbOfFin _)
    (MvPolynomial.esymm (Fin 1) ℤ 1 ^ k) = _
  simp [MvPolynomial.esymm_one, Finset.orderEmbOfFin_singleton]

/-- The Euler characteristics of the parts of a coloured sphere with one pigment, halved. -/
theorem monochrome_pigmentColour (i j : Fin N) :
    eulerChar (sphere 1 one_pos).vertex ((pigmentColour i).monochrome j) / 2 =
      if j = i then 1 else 0 := by
  by_cases h : j = i
  · rw [if_pos h, show (pigmentColour i).monochrome j = Finset.univ from
      Finset.filter_true_of_mem fun t _ => Finset.mem_singleton.2 h]
    decide +kernel
  · rw [if_neg h, show (pigmentColour i).monochrome j = ∅ from
      Finset.filter_false_of_mem fun t _ q => h (Finset.mem_singleton.1 q)]
    decide +kernel

/-- The sign of a colouring. -/
theorem sign_pigmentColour (i : Fin N) : (pigmentColour i).sign = (i : ℕ) + 1 := by
  have none : ∀ a b : Fin N, (pigmentColour i).positiveCircleCount a b = 0 := fun a b => by
    refine (congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 ?_)).trans (Set.ncard_empty _)
    rintro C ⟨⟨s, hs, -⟩, -⟩
    exact (by decide +kernel : ∀ s, ¬IsBinding sphereVertex s) s hs.1.1
  rw [Colouring.sign, Finset.sum_eq_zero (s := Finset.univ.filter _) fun p _ => by rw [none]; rfl,
    add_zero]
  simp only [monochrome_pigmentColour]
  simp

/-- The differences of two nodes in order, one of them `x i`, are up to sign those from `x i`. -/
theorem prod_differences {K : Type*} [Field K] (x : Fin N → K) (i : Fin N) :
    ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
        (x p.1 - x p.2) ^ (if p.1 = i ∨ p.2 = i then (1 : ℤ) else 0) =
      (-1) ^ (i : ℕ) * ∏ b ∈ Finset.univ.erase i, (x i - x b) := by
  have row : ∀ a, ∏ b, (if a < b then
      (x a - x b) ^ (if a = i ∨ b = i then (1 : ℤ) else 0) else 1) =
        if a = i then ∏ b, (if i < b then x i - x b else 1)
        else if a < i then x a - x i else 1 := by
    intro a
    split_ifs with h h'
    · subst h
      simp
    · rw [Finset.prod_eq_single i (fun b _ hb => by simp [h, hb]) (by simp)]
      simp [h']
    · refine Finset.prod_eq_one fun b _ => ?_
      by_cases hb : b = i
      · simp [hb, h']
      · simp [h, hb]
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  simp only [row]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_pos rfl,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_neg (lt_irrefl i), one_mul,
    ← Finset.prod_mul_distrib]
  have e : (-1 : K) ^ (i : ℕ) = ∏ b ∈ Finset.univ.erase i, if b < i then -1 else 1 := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    rw [show (Finset.univ.erase i).filter (fun b => b < i) = Finset.Iio i from by
      ext b
      simpa using fun h : b < i => h.ne]
    simp
  rw [e, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b hb => ?_
  have hne := Finset.ne_of_mem_erase hb
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h, h.not_gt, hne]
  · simp [h, h.not_gt, hne]

/-- The variable of a pigment as a fraction. -/
noncomputable def node (i : Fin N) : FractionRing (MvPolynomial (Fin N) ℤ) :=
  algebraMap (MvPolynomial (Fin N) ℤ) _ (MvPolynomial.X i)

/-- **The terms of the pigments** are those of Lagrange's formula. -/
theorem evaluation_dotSphere (N k : ℕ) : (dotSphere k).evaluation N =
    -∑ i : Fin N, node i ^ k / ∏ b ∈ Finset.univ.erase i, (node i - node b) := by
  have den : ∀ i : Fin N, (pigmentColour i).denominator =
      (-1) ^ (i : ℕ) * ∏ b ∈ Finset.univ.erase i, (node i - node b) := by
    intro i
    rw [← prod_differences, Colouring.denominator]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.1 hp).2
    rw [map_sub]
    congr 1
    by_cases h : p.1 = i ∨ p.2 = i
    · rw [if_pos h, show (pigmentColour i).bichrome p.1 p.2 = Finset.univ from
        Finset.filter_true_of_mem fun t _ => by
          show ¬(p.1 ∈ ({i} : Finset (Fin N)) ↔ p.2 ∈ ({i} : Finset (Fin N)))
          rw [Finset.mem_singleton, Finset.mem_singleton]
          rintro q
          exact hne (h.elim (fun h => h.trans (q.1 h).symm) fun h => (q.2 h).trans h.symm)]
      decide +kernel
    · rw [if_neg h, show (pigmentColour i).bichrome p.1 p.2 = ∅ from
        Finset.filter_false_of_mem fun t _ => by
          show ¬¬(p.1 ∈ ({i} : Finset (Fin N)) ↔ p.2 ∈ ({i} : Finset (Fin N)))
          rw [Finset.mem_singleton, Finset.mem_singleton, not_not]
          exact iff_of_false (fun q => h (.inl q)) fun q => h (.inr q)]
      decide +kernel
  refine (bijective_pigmentColour.sum_comp _).symm.trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (-1) ^ (pigmentColour i).sign * (algebraMap _ _ ((dotSphere k).numerator
    (pigmentColour i)) / (pigmentColour i).denominator) = _
  rw [sign_pigmentColour, numerator_dotSphere, den, map_pow, ← Nat.cast_succ, zpow_natCast, pow_succ]
  have h : ((-1 : FractionRing (MvPolynomial (Fin N) ℤ)) ^ (i : ℕ)) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  show _ * -1 * (node i ^ k / _) = _
  rw [mul_neg_one, neg_mul, ← mul_div_assoc, mul_div_mul_left _ _ h]

/-- The value is the polynomial that is this sum. -/
theorem polynomialValue_eq_of_evaluation {k : ℕ} {p : SymPoly N ℤ}
    (h : algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) p.1 =
      (dotSphere k).evaluation N) : (dotSphere k).polynomialValue N ℤ = p := by
  have closed : (dotSphere k).toFoam.IsClosed :=
    (by decide +kernel : ∀ s, ¬IsBoundary sphereVertex s)
  refine Subtype.ext ((congrArg (fun p : SymPoly N ℤ => MvPolynomial.map (Int.castRingHom ℤ) p.1)
    ((dotSphere k).integralValue_eq N closed p h)).trans ?_)
  simp [MvPolynomial.map_id]

/-- **A sphere with `N - 1` dots has the value `-1`.** -/
theorem polynomialValue_dotSphere (hN : 0 < N) :
    (dotSphere (N - 1)).polynomialValue N ℤ = -1 := by
  refine polynomialValue_eq_of_evaluation ?_
  rw [evaluation_dotSphere]
  have hx : Function.Injective (node (N := N)) := fun a b e =>
    MvPolynomial.X_injective (IsFractionRing.injective _ _ e)
  have lagrange := Lagrange.coeff_eq_sum (s := (Finset.univ : Finset (Fin N))) hx.injOn
    (P := Polynomial.X ^ (N - 1)) (by
      rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.sub_lt hN one_pos)
  rw [Finset.card_univ, Fintype.card_fin, Polynomial.coeff_X_pow_self] at lagrange
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at lagrange
  rw [← lagrange]
  simp

end GlFoam.Witness
