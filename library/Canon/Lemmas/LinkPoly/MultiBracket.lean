/-
Rules for the Kauffman multi-bracket: monomials, linearity in each colour, change of ring.
-/
import Canon.LinkPoly.MultiBracket
import Canon.Lemmas.LinkPoly.PolynomialExpansion
import Canon.Lemmas.LinkPoly.JonesBridge

/-!
# Rules for the Kauffman multi-bracket

The multi-bracket of a diagram is the expansion of a family of polynomials, one for each
component, in which a family of monomials is replaced by the Kauffman state sum of the
corresponding cable.  The rules for such expansions give: the value on monomials, the form for a
diagram with one component, linearity in each colour, and compatibility with ring homomorphisms
and with the evaluation of Laurent polynomials.
-/

open Polynomial

namespace LinkPoly

open Diagram LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- In the multi-bracket the exponents may be taken from any finite sets that contain the
supports of the colours. -/
theorem multiBracketAt_of_subset (A : Rˣ) (D : PD) (p : D.Component → R[X])
    (s : D.Component → Finset ℕ) (hs : ∀ i, (p i).support ⊆ s i) :
    ∑ m ∈ Fintype.piFinset s, (∏ i, (p i).coeff (m i)) * bracketAt A (D.cable m)
      = multiBracketAt A D p :=
  sum_piFinset_prod_coeff_mul_of_subset p (fun m => bracketAt A (D.cable m)) s hs

/-- The multi-bracket of a family of monomials `z ^ (k i)` is the Kauffman state sum of the cable
with multiplicities `k`. -/
theorem multiBracketAt_monomial [Nontrivial R] (A : Rˣ) (D : PD) (k : D.Component → ℕ) :
    multiBracketAt A D (fun i => (X : R[X]) ^ k i) = bracketAt A (D.cable k) :=
  sum_piFinset_prod_coeff_mul_monomial k fun m => bracketAt A (D.cable m)

/-- The multi-bracket of a diagram with one component: the sum over the exponents `k` of the
colour of its coefficient times the Kauffman state sum of the `k`-fold cable. -/
theorem multiBracketAt_of_unique (A : Rˣ) (D : PD) [Unique D.Component]
    (p : D.Component → R[X]) :
    multiBracketAt A D p
      = ∑ k ∈ (p default).support, (p default).coeff k * bracketAt A (D.cable fun _ => k) :=
  sum_piFinset_prod_coeff_mul_of_unique p fun m => bracketAt A (D.cable m)

/-- The multi-bracket is additive in the colour of each component. -/
theorem multiBracketAt_update_add (A : Rˣ) (D : PD) (p : D.Component → R[X]) (j : D.Component)
    (a b : R[X]) :
    multiBracketAt A D (Function.update p j (a + b))
      = multiBracketAt A D (Function.update p j a) + multiBracketAt A D (Function.update p j b) :=
  sum_piFinset_prod_coeff_mul_update_add p (fun m => bracketAt A (D.cable m)) j a b

/-- The multi-bracket is homogeneous in the colour of each component. -/
theorem multiBracketAt_update_smul (A : Rˣ) (D : PD) (p : D.Component → R[X]) (j : D.Component)
    (c : R) (a : R[X]) :
    multiBracketAt A D (Function.update p j (c • a))
      = c * multiBracketAt A D (Function.update p j a) :=
  sum_piFinset_prod_coeff_mul_update_smul p (fun m => bracketAt A (D.cable m)) j c a

/-- For a diagram with one component the multi-bracket of a linear combination of colours is the
linear combination of the multi-brackets. -/
theorem multiBracketAt_sum_of_unique (A : Rˣ) (D : PD) [Unique D.Component] {κ : Type*}
    (s : Finset κ) (a : κ → R) (q : κ → R[X]) :
    multiBracketAt A D (fun _ => ∑ i ∈ s, Polynomial.C (a i) * q i)
      = ∑ i ∈ s, a i * multiBracketAt A D fun _ => q i := by
  have h : ∀ q : R[X], multiBracketAt A D (fun _ => q)
      = Polynomial.lsum (fun k => LinearMap.mulRight R (bracketAt A (D.cable fun _ => k))) q :=
    fun q => multiBracketAt_of_unique A D fun _ => q
  simp only [h, map_sum, Polynomial.C_mul', map_smul, smul_eq_mul]

/-- A ring homomorphism carries the multi-bracket at `A` to the multi-bracket at the image of `A`
of the images of the colours. -/
theorem map_multiBracketAt {S : Type*} [CommRing S] (φ : R →+* S) (A : Rˣ) (D : PD)
    (p : D.Component → R[X]) :
    φ (multiBracketAt A D p)
      = multiBracketAt (Units.map (φ : R →* S) A) D fun i => (p i).map φ := by
  unfold multiBracketAt
  rw [map_sum_piFinset_prod_coeff_mul]
  simp only [map_bracketAt]

/-- The value at a unit `A` of a commutative ring of the multi-bracket of a diagram is the
multi-bracket at `A` of the values of the colours. -/
theorem eval₂_multiBracket (A : Rˣ) (D : PD) (p : D.Component → Polynomial ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom R) A (multiBracket D p)
      = multiBracketAt A D fun i => (p i).map (eval₂ (Int.castRingHom R) A) := by
  unfold multiBracket
  rw [map_multiBracketAt]
  congr 1
  ext
  simp [LaurentPolynomial.eval₂_T]

end LinkPoly
