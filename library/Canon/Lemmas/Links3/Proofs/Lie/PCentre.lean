import Canon.Lemmas.GarsideBaxter.FiniteGeneration.HeightOne.PowerFamily
import Canon.Lemmas.Links3.Lie.Jacobson
import Canon.Published3.Lie.PCentre

/-!
# The `p`-centre of the Lie algebra of all matrices

The proofs use the central elements of the enveloping algebra of the Lie algebra of all matrices in
characteristic `p`, and the homomorphism from the polynomials in those of the elementary matrices.
They are the official ones, for the `p`-th power map of matrices.

## Main results

* `Published3.Links.PCentre.coe_pCentralElement`: the central element of a matrix.
* `Published3.Links.PCentre.glCentralFamily_eq`: those of the elementary matrices.
* `Published3.Links.PCentre.glCentralHom_polynomialEquiv`: the polynomials in them.
-/

noncomputable section

namespace Published3.Links.PCentre

open GarsideBaxter.FiniteGeneration

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [Field k] {m : Type} [Fintype m] [DecidableEq m] {p : ℕ} [Fact p.Prime]
  [CharP k p]

/-- **The central element** of a matrix. -/
theorem coe_pCentralElement (X : Matrix m m k) :
    (pCentralElement (Jacobson.powerMap k (Matrix m m k) p).ad_map' X :
      UniversalEnvelopingAlgebra k (Matrix m m k)) = glCentralElement p X :=
  rfl

/-- **The central elements of the elementary matrices.** -/
theorem glCentralFamily_eq (v : m × m) : glCentralFamily k m p v =
    pCentralElement (Jacobson.powerMap k (Matrix m m k) p).ad_map' (Matrix.single v.1 v.2 1) :=
  rfl

variable (k m) in
/-- The polynomial ring, which the proofs write with exponents in a product with a trivial group. -/
def polynomialEquiv : MvPolynomial (m × m) k ≃ₐ[k]
    AddMonoidAlgebra k (((m × m) →₀ ℕ) × (PEmpty.{1} →₀ ℤ)) :=
  AddMonoidAlgebra.domCongr k k AddEquiv.prodUnique.symm

/-- **The polynomials in the central elements** of the elementary matrices. -/
theorem glCentralHom_polynomialEquiv (f : MvPolynomial (m × m) k) :
    glCentralHom k m p (polynomialEquiv k m f) =
      pCentreHom (Jacobson.powerMap k (Matrix m m k) p).ad_map'
        (fun v : m × m => Matrix.single v.1 v.2 1) f := by
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext (f := (glCentralHom k m p).comp
    (polynomialEquiv k m).toAlgHom) fun v => ?_) f
  have hv : polynomialEquiv k m (MvPolynomial.X v) =
      AddMonoidAlgebra.single (Finsupp.single v 1, 0) 1 :=
    AddMonoidAlgebra.mapDomain_single
  refine (congrArg (glCentralHom k m p) hv).trans ?_
  rw [glCentralHom_single, Finsupp.prod_single_index (h := fun v e => glCentralFamily k m p v ^ e)
    (pow_zero _), pow_one, pCentreHom, MvPolynomial.aeval_X, glCentralFamily_eq]

end Published3.Links.PCentre
