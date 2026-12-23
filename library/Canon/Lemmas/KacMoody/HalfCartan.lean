/-
The relations of Rouquier's monoidal category of quiver Hecke algebras for the matrix of
polynomials attached to a Cartan matrix.
-/
import Canon.Lemmas.KacMoody.Half
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The category `B` for the matrix of a Cartan matrix: lemmas

For a Cartan matrix `(a_st)` Rouquier takes `Q_st = t_st` if `a_st = 0` and otherwise
`Q_st = t_st u^m + ∑_{r < m, p < n} t_{s,t,r,p} u^r v^p + t_ts v^n` with `m = -a_st` and
`n = -a_ts`; Khovanov and Lauda take `t_st = 1` and `t_{s,t,r,p} = 0`. For a matrix `Q` whose
entry `Q s t` has this form, the double crossing of two strands of colours `s ≠ t`
(`KacMoody.halfCross_comp_cross_of_eq_sum`, `KacMoody.halfCross_comp_cross_of_eq_C`,
`KacMoody.halfCross_comp_cross_of_eq_pow_add_pow`) and the difference of the two ways of
crossing three strands of colours `s`, `t`, `s` (`KacMoody.halfCross_braid_sub_of_eq_sum`,
`KacMoody.halfCross_braid_sub_of_eq_pow_add_pow`) are computed from the relations.
-/

universe u w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

section Monomials

variable {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M] [Module k M]

/-- The sum over the monomials of a polynomial in two variables of the coefficient times a
value attached to the monomial is the value at the polynomial of the linear map with these
values on the monomials. -/
theorem sum_support_coeff_smul (F : (Fin 2 →₀ ℕ) → M) (p : MvPolynomial (Fin 2) k) :
    ∑ m ∈ p.support, p.coeff m • F m =
      (MvPolynomial.basisMonomials (Fin 2) k).constr k F p := by
  conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff p]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : MvPolynomial.monomial m (p.coeff m) =
      p.coeff m • (MvPolynomial.basisMonomials (Fin 2) k) m := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, Module.Basis.constr_basis]

/-- The linear map with given values on the monomials sends `a u^r v^p` to `a` times the value
at `u^r v^p`. -/
theorem constr_C_mul_X_pow_mul_X_pow (F : (Fin 2 →₀ ℕ) → M) (a : k) (r p : ℕ) :
    (MvPolynomial.basisMonomials (Fin 2) k).constr k F
      (MvPolynomial.C a * (MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ p)) =
      a • F (Finsupp.single 0 r + Finsupp.single 1 p) := by
  have h : (MvPolynomial.C a * (MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ p) :
      MvPolynomial (Fin 2) k) =
      a • (MvPolynomial.basisMonomials (Fin 2) k) (Finsupp.single 0 r + Finsupp.single 1 p) := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.C_mul_monomial,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one, mul_one]
  rw [h, map_smul, Module.Basis.constr_basis]

end Monomials

section TwoColour

variable {I : Type u} {k : Type w} [CommRing k]
  {R : Unit → List I → List I → Set (PreCell k I (HalfGen I))}
  {Q : I → I → MvPolynomial (Fin 2) k} (hR : ∀ x y, halfRel k Q x y ⊆ R () x y)

include hR

/-- On two strands `E_s E_t` of different colours, if
`Q s t = a u^m + ∑_{r < m, p < n} c_{r p} u^r v^p + b v^n`, the crossing `τ_st` followed by
`τ_ts` is `a x₁^m + ∑_{r < m, p < n} c_{r p} x₁^r x₂^p + b x₂^n`, where `x₁` and `x₂` are the
dots on the first and on the second strand. -/
theorem halfCross_comp_cross_of_eq_sum {s t : I} (hst : s ≠ t) (m n : ℕ) (a b : k)
    (c : ℕ → ℕ → k)
    (hQ : Q s t = MvPolynomial.C a * MvPolynomial.X 0 ^ m +
      ∑ r ∈ Finset.range m, ∑ p ∈ Finset.range n,
        MvPolynomial.C (c r p) * (MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ p) +
      MvPolynomial.C b * MvPolynomial.X 1 ^ n) :
    (halfCrossCell s t : (halfWord [t] ≫ halfWord [s] : (PresentedBicategory.mk (()) :
        PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
        (PresentedBicategory.mk (()))) ⟶ halfWord [s] ≫ halfWord [t]) ≫ halfCrossCell t s =
      a • (End.of (halfWord [t] ◁ halfDotCell s) ^ m).asHom +
        ∑ r ∈ Finset.range m, ∑ p ∈ Finset.range n, c r p •
          ((End.of (halfWord [t] ◁ halfDotCell s) ^ r) ≫
            (End.of (halfDotCell t ▷ halfWord [s]) ^ p)) +
        b • (End.of (halfDotCell t ▷ halfWord [s]) ^ n).asHom := by
  refine (halfCross_comp_cross hR hst).trans ?_
  rw [sum_support_coeff_smul, hQ, map_add, map_add, map_sum]
  have h0 : ∀ (x : k) (e : ℕ),
      (MvPolynomial.C x * MvPolynomial.X 0 ^ e : MvPolynomial (Fin 2) k) =
        MvPolynomial.C x * (MvPolynomial.X 0 ^ e * MvPolynomial.X 1 ^ 0) := fun x e => by
    rw [pow_zero, mul_one]
  have h1 : ∀ (x : k) (e : ℕ),
      (MvPolynomial.C x * MvPolynomial.X 1 ^ e : MvPolynomial (Fin 2) k) =
        MvPolynomial.C x * (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ e) := fun x e => by
    rw [pow_zero, one_mul]
  rw [h0, h1, constr_C_mul_X_pow_mul_X_pow, constr_C_mul_X_pow_mul_X_pow]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · simp [End.asHom, End.one_def]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [constr_C_mul_X_pow_mul_X_pow]
    simp
  · simp [End.asHom, End.one_def]

/-- On two strands `E_s E_t` of different colours with `Q s t` the constant `a`, the crossing
`τ_st` followed by `τ_ts` is `a` times the identity. -/
theorem halfCross_comp_cross_of_eq_C {s t : I} (hst : s ≠ t) (a : k)
    (hQ : Q s t = MvPolynomial.C a) :
    (halfCrossCell s t : (halfWord [t] ≫ halfWord [s] : (PresentedBicategory.mk (()) :
        PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
        (PresentedBicategory.mk (()))) ⟶ halfWord [s] ≫ halfWord [t]) ≫ halfCrossCell t s = a • 𝟙 _
            := by
  refine (halfCross_comp_cross hR hst).trans ?_
  have h : (MvPolynomial.C a : MvPolynomial (Fin 2) k) =
      MvPolynomial.C a * (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 0) := by
    rw [pow_zero, pow_zero, mul_one, mul_one]
  rw [sum_support_coeff_smul, hQ, h, constr_C_mul_X_pow_mul_X_pow]
  simp [End.one_def]

/-- On two strands `E_s E_t` of different colours with `Q s t = u^m + v^n`, the crossing `τ_st`
followed by `τ_ts` is `x₁^m + x₂^n`: `m` dots on the first strand plus `n` dots on the second. -/
theorem halfCross_comp_cross_of_eq_pow_add_pow {s t : I} (hst : s ≠ t) (m n : ℕ)
    (hQ : Q s t = MvPolynomial.X 0 ^ m + MvPolynomial.X 1 ^ n) :
    (halfCrossCell s t : (halfWord [t] ≫ halfWord [s] : (PresentedBicategory.mk (()) :
        PresentedBicategory k
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶
        (PresentedBicategory.mk (()))) ⟶ halfWord [s] ≫ halfWord [t]) ≫ halfCrossCell t s =
      (End.of (halfWord [t] ◁ halfDotCell s) ^ m).asHom +
        (End.of (halfDotCell t ▷ halfWord [s]) ^ n).asHom := by
  have h := halfCross_comp_cross_of_eq_sum hR hst m n 1 1 (fun _ _ => 0)
    (by simp [hQ])
  simpa using h

/-- On three strands `E_s E_t E_s` with `s ≠ t`, if
`Q s t = a u^m + ∑_{r < m, p < n} c_{r p} u^r v^p + b v^n`, the two ways of crossing all the
strands differ by `a ∑_{j < m} x₁^j x₃^(m - 1 - j) + ∑_{r < m, p < n} c_{r p} ∑_{j < r} x₁^j
x₃^(r - 1 - j) x₂^p`, where `x₁`, `x₂`, `x₃` are the dots on the three strands; the term
`b v^n` does not contribute. -/
theorem halfCross_braid_sub_of_eq_sum {s t : I} (hst : s ≠ t) (m n : ℕ) (a b : k)
    (c : ℕ → ℕ → k)
    (hQ : Q s t = MvPolynomial.C a * MvPolynomial.X 0 ^ m +
      ∑ r ∈ Finset.range m, ∑ p ∈ Finset.range n,
        MvPolynomial.C (c r p) * (MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ p) +
      MvPolynomial.C b * MvPolynomial.X 1 ^ n) :
    (halfWord [s] : (PresentedBicategory.mk (()) : PresentedBicategory k (fun (_ : I) (a : Unit) =>
        a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ PresentedBicategory.mk (())) ◁
          halfCrossCell s t ≫
        (α_ _ _ _).inv ≫ halfCrossCell s s ▷ halfWord [t] ≫ (α_ _ _ _).hom ≫
          halfWord [s] ◁ halfCrossCell t s -
      (α_ _ _ _).inv ≫ halfCrossCell t s ▷ halfWord [s] ≫ (α_ _ _ _).hom ≫
        halfWord [t] ◁ halfCrossCell s s ≫ (α_ _ _ _).inv ≫ halfCrossCell s t ▷ halfWord [s] ≫
          (α_ _ _ _).hom =
      a • ∑ j ∈ Finset.range m,
          (End.of (halfWord [s] ◁ (halfWord [t] ◁ halfDotCell s)) ^ j) ≫
            (End.of (halfDotCell s ▷ (halfWord [t] ≫ halfWord [s])) ^ (m - 1 - j)) +
        ∑ r ∈ Finset.range m, ∑ p ∈ Finset.range n, c r p • ∑ j ∈ Finset.range r,
          (End.of (halfWord [s] ◁ (halfWord [t] ◁ halfDotCell s)) ^ j) ≫
            (End.of (halfDotCell s ▷ (halfWord [t] ≫ halfWord [s])) ^ (r - 1 - j)) ≫
              (End.of (halfWord [s] ◁ (halfDotCell t ▷ halfWord [s])) ^ p) := by
  refine (halfCross_braid_sub hR hst).trans ?_
  rw [sum_support_coeff_smul, hQ, map_add, map_add, map_sum]
  have h0 : ∀ (x : k) (e : ℕ),
      (MvPolynomial.C x * MvPolynomial.X 0 ^ e : MvPolynomial (Fin 2) k) =
        MvPolynomial.C x * (MvPolynomial.X 0 ^ e * MvPolynomial.X 1 ^ 0) := fun x e => by
    rw [pow_zero, mul_one]
  have h1 : ∀ (x : k) (e : ℕ),
      (MvPolynomial.C x * MvPolynomial.X 1 ^ e : MvPolynomial (Fin 2) k) =
        MvPolynomial.C x * (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ e) := fun x e => by
    rw [pow_zero, one_mul]
  rw [h0, h1, constr_C_mul_X_pow_mul_X_pow, constr_C_mul_X_pow_mul_X_pow]
  have hb : ∀ y : _, y + b • (∑ j ∈ Finset.range
      ((Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 n : Fin 2 →₀ ℕ) 0),
        (End.of ((halfWord [s] : (PresentedBicategory.mk (()) : PresentedBicategory k (fun (_ : I)
            (a : Unit) => a)
          (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ PresentedBicategory.mk (())) ◁
            (halfWord [t] ◁ halfDotCell s)) ^ j) ≫
          (End.of (halfDotCell s ▷ (halfWord [t] ≫ halfWord [s])) ^
            ((Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 n : Fin 2 →₀ ℕ) 0 - 1 - j)) ≫
            (End.of (halfWord [s] ◁ (halfDotCell t ▷ halfWord [s])) ^
              (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 n : Fin 2 →₀ ℕ) 1)) = y :=
    fun y => by simp
  rw [hb]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp [End.one_def]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [constr_C_mul_X_pow_mul_X_pow]
    simp

/-- On three strands `E_s E_t E_s` with `s ≠ t` and `Q s t = u^m + v^n`, the two ways of
crossing all the strands differ by `∑_{j < m} x₁^j x₃^(m - 1 - j)`, where `x₁` and `x₃` are
the dots on the first and on the third strand. -/
theorem halfCross_braid_sub_of_eq_pow_add_pow {s t : I} (hst : s ≠ t) (m n : ℕ)
    (hQ : Q s t = MvPolynomial.X 0 ^ m + MvPolynomial.X 1 ^ n) :
    (halfWord [s] : (PresentedBicategory.mk (()) : PresentedBicategory k (fun (_ : I) (a : Unit) =>
        a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod R) ⟶ PresentedBicategory.mk (())) ◁
          halfCrossCell s t ≫
        (α_ _ _ _).inv ≫ halfCrossCell s s ▷ halfWord [t] ≫ (α_ _ _ _).hom ≫
          halfWord [s] ◁ halfCrossCell t s -
      (α_ _ _ _).inv ≫ halfCrossCell t s ▷ halfWord [s] ≫ (α_ _ _ _).hom ≫
        halfWord [t] ◁ halfCrossCell s s ≫ (α_ _ _ _).inv ≫ halfCrossCell s t ▷ halfWord [s] ≫
          (α_ _ _ _).hom =
      ∑ j ∈ Finset.range m,
        (End.of (halfWord [s] ◁ (halfWord [t] ◁ halfDotCell s)) ^ j) ≫
          (End.of (halfDotCell s ▷ (halfWord [t] ≫ halfWord [s])) ^ (m - 1 - j)) := by
  have h := halfCross_braid_sub_of_eq_sum hR hst m n 1 1 (fun _ _ => 0) (by simp [hQ])
  simpa using h

end TwoColour

end KacMoody
