/-
Decorations of the facets of a `gl₃` foam as polynomials in one variable.
-/
import Canon.LinkPoly.FoamEvaluation.PolynomialValue
import Canon.Lemmas.LinkPoly.FoamEvaluation.ThinFacetsLocal
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# The single pigment of a facet

A set of one or two of three pigments is known by a single one: its element, or the pigment that it
lacks.  So a symmetric polynomial in the variables of a facet of a foam coloured by three pigments
is a polynomial in the variable of its single pigment, with coefficients that are symmetric in all
three variables.

## Main results

* `GlFoam.DecoratedFoam.exists_dots`: the decorations of a foam as a polynomial in the variables of
  the single pigments of its facets.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open MvPolynomial Triangulation

/-- The element of a set with one element, and the one that is missing in a set with two. -/
def singlePigment (A : Finset (Fin 3)) : Fin 3 :=
  if A = {0} ∨ A = {1, 2} then 0 else if A = {1} ∨ A = {0, 2} then 1 else 2

/-- The elementary symmetric polynomial of degree `n` in three variables. -/
noncomputable def symmetricCoeff (n : ℕ) : SymPoly 3 ℤ :=
  ⟨esymm (Fin 3) ℤ n, esymm_isSymmetric _ _ _⟩

/-- A polynomial in one variable on a set with one pigment. -/
theorem exists_polynomial_one (p : MvPolynomial (Fin 1) ℤ) :
    ∃ q : Polynomial (SymPoly 3 ℤ), ∀ (A : Finset (Fin 3)) (h : A.card = 1),
      rename (A.orderEmbOfFin h) p = Polynomial.aeval (X (singlePigment A)) q := by
  refine ⟨aeval (fun _ => Polynomial.X) p, fun A h => ?_⟩
  have hA : ∀ i, A.orderEmbOfFin h i = singlePigment A := by
    have key : ∀ A : Finset (Fin 3), A.card = 1 → ∀ x ∈ A, x = singlePigment A := by decide
    exact fun i => key A h _ (A.orderEmbOfFin_mem h i)
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, rename_X, aeval_X, Polynomial.aeval_X, hA]

/-- A symmetric polynomial in two variables on a set with two pigments. -/
theorem exists_polynomial_two {p : MvPolynomial (Fin 2) ℤ} (hp : p.IsSymmetric) :
    ∃ q : Polynomial (SymPoly 3 ℤ), ∀ (A : Finset (Fin 3)) (h : A.card = 2),
      rename (A.orderEmbOfFin h) p = Polynomial.aeval (X (singlePigment A)) q := by
  obtain ⟨r, rfl⟩ : ∃ r, aeval (fun i : Fin 2 => esymm (Fin 2) ℤ (i + 1)) r = p := by
    obtain ⟨r, hr⟩ := esymmAlgHom_fin_surjective ℤ le_rfl ⟨p, hp⟩
    exact ⟨r, by rw [← esymmAlgHom_apply, hr]⟩
  clear hp
  have h₁ : (symmetricCoeff 1).1 = X 0 + X 1 + X 2 := by
    simp [symmetricCoeff, esymm_one, Fin.sum_univ_three]
  have h₂ : (symmetricCoeff 2).1 = X 0 * X 1 + X 0 * X 2 + X 1 * X 2 := by
    have : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) = {{0, 1}, {0, 2}, {1, 2}} := by
      decide
    simp only [symmetricCoeff, esymm, this]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide),
      add_assoc]
  refine ⟨aeval ![.C (symmetricCoeff 1) - .X, .C (symmetricCoeff 2) -
    .X * (.C (symmetricCoeff 1) - .X)] r, fun A h => ?_⟩
  have key : ∀ A : Finset (Fin 3), A.card = 2 → ∀ a ∈ A, ∀ b ∈ A, a < b →
      (a = 0 ∧ b = 1 ∧ singlePigment A = 2) ∨ (a = 0 ∧ b = 2 ∧ singlePigment A = 1) ∨
        (a = 1 ∧ b = 2 ∧ singlePigment A = 0) := by decide
  have hab := key A h _ (A.orderEmbOfFin_mem h 0) _ (A.orderEmbOfFin_mem h 1)
    ((A.orderEmbOfFin h).strictMono (by decide))
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    have hX : ∀ c : SymPoly 3 ℤ, Polynomial.aeval (X (singlePigment A) : MvPolynomial (Fin 3) ℤ)
        (Polynomial.C c) = c.1 := fun c => Polynomial.aeval_C _ _
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, zero_add, esymm_one, Fin.sum_univ_two,
        map_add, rename_X, Matrix.cons_val_zero, map_sub, hX, Polynomial.aeval_X, h₁]
      rcases hab with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c] <;> ring
    · have h2 : esymm (Fin 2) ℤ 2 = X 0 * X 1 := by
        have : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {{0, 1}} := by decide
        rw [esymm, this, Finset.sum_singleton, Finset.prod_pair (by decide)]
      simp only [Fin.mk_one, Fin.isValue, Nat.reduceAdd, h2, map_mul, rename_X,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, map_sub, hX, Polynomial.aeval_X, h₁, h₂]
      rcases hab with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c] <;> ring

/-- A symmetric polynomial in three variables on the set of all pigments. -/
theorem exists_polynomial_three {p : MvPolynomial (Fin 3) ℤ} (hp : p.IsSymmetric) :
    ∀ (A : Finset (Fin 3)) (h : A.card = 3), rename (A.orderEmbOfFin h) p = p := by
  intro A h
  have hb : Function.Bijective (A.orderEmbOfFin h) :=
    Finite.injective_iff_bijective.1 (A.orderEmbOfFin h).injective
  exact hp (Equiv.ofBijective _ hb)

variable {α : Type} [DecidableEq α]

/-- The pigment of a triangle of thickness one, and the one that a triangle of thickness two does
not carry. -/
def Colouring.thinColour {F : Foam α} (c : Colouring 3 F) (t : Fin F.numTriangles) : Fin 3 :=
  singlePigment (c.pigments t)

/-- **The decorations of a foam** with thicknesses at most three are a polynomial in the variables
of the single pigments of its facets, one for all colourings, with symmetric coefficients. -/
theorem DecoratedFoam.exists_dots (F : DecoratedFoam α) (h3 : ∀ f, F.thickness f ≤ 3) :
    ∃ P : MvPolynomial {t // F.toFoam.thinSign t ≠ 0} (SymPoly 3 ℤ), ∀ c : Colouring 3 F.toFoam,
      F.numerator c = aeval (fun t => X (c.thinColour t.1)) P := by
  classical
  let : Fintype (Facet F.vertex) := Fintype.ofFinite _
  have one : ∀ {n : ℕ}, n = 1 ∨ n = 2 → ∀ p : symmetricSubalgebra (Fin n) ℤ,
      ∃ q : Polynomial (SymPoly 3 ℤ), ∀ (A : Finset (Fin 3)) (h : A.card = n),
        rename (A.orderEmbOfFin h) p.1 = Polynomial.aeval (X (singlePigment A)) q := by
    rintro n (rfl | rfl) p
    exacts [exists_polynomial_one p.1, exists_polynomial_two p.2]
  have three : ∀ {n : ℕ}, n = 3 → ∀ p : symmetricSubalgebra (Fin n) ℤ,
      ∃ a : SymPoly 3 ℤ, ∀ (A : Finset (Fin 3)) (h : A.card = n),
        rename (A.orderEmbOfFin h) p.1 = a.1 := by
    rintro n rfl p
    exact ⟨p, exists_polynomial_three p.2⟩
  have key : ∀ f : Facet F.vertex, ∃ P : MvPolynomial {t // F.toFoam.thinSign t ≠ 0} (SymPoly 3 ℤ),
      ∀ c : Colouring 3 F.toFoam, rename ((c.1 f).orderEmbOfFin (c.2.1 f)) (F.decoration f).1 =
        aeval (fun t => X (c.thinColour t.1)) P := by
    intro f
    have hpos := F.thickness_pos f
    have hle := h3 f
    by_cases hf : F.thickness f = 3
    · obtain ⟨a, ha⟩ := three hf (F.decoration f)
      exact ⟨C a, fun c => by rw [ha, aeval_C]; rfl⟩
    · obtain ⟨q, hq⟩ := one (by omega) (F.decoration f)
      induction f using Quot.ind with | _ t => ?_
      have ht : F.toFoam.thinSign t ≠ 0 := by
        change 0 < F.thickness (F.toFoam.facet t) at hpos
        change F.thickness (F.toFoam.facet t) ≤ 3 at hle
        change ¬ F.thickness (F.toFoam.facet t) = 3 at hf
        unfold Foam.thinSign
        split_ifs <;> omega
      refine ⟨Polynomial.aeval (X ⟨t, ht⟩) q, fun c => ?_⟩
      rw [hq, ← Polynomial.aeval_algHom_apply, aeval_X]
      rfl
  choose P hP using key
  refine ⟨∏ f, P f, fun c => ?_⟩
  rw [map_prod]
  exact Finset.prod_congr rfl fun f _ => hP f c

end GlFoam
