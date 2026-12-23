/-
The enveloping algebra of an abelian Lie algebra as a polynomial algebra, and maps out of its
algebra of formal series.
-/
import Canon.Lemmas.Hadic.AbelianEnveloping
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# `U(𝔤)[[h]]` for an abelian Lie algebra with a basis

Let `𝔤` be an abelian Lie algebra over `k` with a basis `b`.

* `Hadic.EnvelopingSeries.polynomialEquiv`: the enveloping algebra `U(𝔤)` is the polynomial
  algebra in the elements of the basis.
* `Hadic.EnvelopingSeries.monomial`: the monomials in the elements of the basis, as constant
  series; they form a topological basis of `U(𝔤)[[h]]`.
* `Hadic.EnvelopingSeries.liftBasis`: the map of algebras over `k⟦X⟧` from `U(𝔤)[[h]]` to a
  commutative complete algebra with given values on the basis.
-/

open PowerSeries

universe u

namespace Hadic.EnvelopingSeries

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g] {ι : Type*}

section Polynomial

attribute [local instance] LieRing.ofAssociativeRing

/-- The enveloping algebra of an abelian Lie algebra is a commutative ring. -/
@[instance_reducible]
def envelopingCommRing (hg : ∀ x y : g, ⁅x, y⁆ = 0) :
    CommRing (UniversalEnvelopingAlgebra k g) :=
  { (inferInstance : Ring (UniversalEnvelopingAlgebra k g)) with
    mul_comm := enveloping_mul_comm hg }

/-- For an abelian Lie algebra `𝔤` with a basis `b`, the map of algebras `U(𝔤) → k[xᵢ]` that sends
the element `bᵢ` of the basis to the variable `xᵢ`. -/
noncomputable def toPolynomial (hg : ∀ x y : g, ⁅x, y⁆ = 0) (b : Module.Basis ι k g) :
    UniversalEnvelopingAlgebra k g →ₐ[k] MvPolynomial ι k :=
  UniversalEnvelopingAlgebra.lift k
    { toLinearMap := b.constr k fun i => (MvPolynomial.X i : MvPolynomial ι k)
      map_lie' := fun {x y} => by
        change b.constr k _ ⁅x, y⁆ = ⁅b.constr k _ x, b.constr k _ y⁆
        rw [hg, map_zero, LieRing.of_associative_ring_bracket, mul_comm, sub_self] }

theorem toPolynomial_ι (hg : ∀ x y : g, ⁅x, y⁆ = 0) (b : Module.Basis ι k g) (x : g) :
    toPolynomial hg b (UniversalEnvelopingAlgebra.ι k x) =
      b.constr k (fun i => (MvPolynomial.X i : MvPolynomial ι k)) x :=
  UniversalEnvelopingAlgebra.lift_ι_apply k _ x

/-- For an abelian Lie algebra `𝔤` with a basis `b`, the enveloping algebra `U(𝔤)` is the
polynomial algebra in variables that correspond to the elements of the basis. -/
noncomputable def polynomialEquiv (hg : ∀ x y : g, ⁅x, y⁆ = 0) (b : Module.Basis ι k g) :
    MvPolynomial ι k ≃ₐ[k] UniversalEnvelopingAlgebra k g :=
  letI := envelopingCommRing (k := k) hg
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun i => UniversalEnvelopingAlgebra.ι k (b i))
    (toPolynomial hg b)
    (by
      refine UniversalEnvelopingAlgebra.hom_ext (h := LieHom.ext fun x => ?_)
      have h : (MvPolynomial.aeval fun i => UniversalEnvelopingAlgebra.ι k (b i)).toLinearMap ∘ₗ
          b.constr k (fun i => (MvPolynomial.X i : MvPolynomial ι k)) =
          (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap :=
        b.ext fun i => by
          rw [LinearMap.comp_apply, b.constr_basis, AlgHom.toLinearMap_apply, MvPolynomial.aeval_X]
          rfl
      exact (congrArg (MvPolynomial.aeval fun i => UniversalEnvelopingAlgebra.ι k (b i))
        (toPolynomial_ι hg b x)).trans (LinearMap.congr_fun h x))
    (MvPolynomial.algHom_ext fun i => by
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, toPolynomial_ι, b.constr_basis, AlgHom.id_apply])

/-- The isomorphism sends the variable `xᵢ` to the element `bᵢ` of the basis. -/
theorem polynomialEquiv_X (hg : ∀ x y : g, ⁅x, y⁆ = 0) (b : Module.Basis ι k g) (i : ι) :
    polynomialEquiv hg b (MvPolynomial.X i) = UniversalEnvelopingAlgebra.ι k (b i) :=
  letI := envelopingCommRing (k := k) hg
  MvPolynomial.aeval_X _ i

end Polynomial

/-- The monomial `∏ bᵢ ^ αᵢ` in the elements of the basis `b`, as a constant series of
`U(𝔤)[[h]]`. -/
noncomputable def monomial (hg : ∀ x y : g, ⁅x, y⁆ = 0) (b : Module.Basis ι k g) (α : ι →₀ ℕ) :
    EnvelopingSeries k g :=
  FormalSeries.const (polynomialEquiv hg b (MvPolynomial.monomial α 1))

theorem monomial_zero (hg : ∀ x y : g, ⁅x, y⁆ = 0) (b : Module.Basis ι k g) :
    monomial hg b 0 = 1 := by
  rw [monomial, ← MvPolynomial.C_apply, map_one, map_one, map_one]

theorem monomial_add (hg : ∀ x y : g, ⁅x, y⁆ = 0) (b : Module.Basis ι k g) (α β : ι →₀ ℕ) :
    monomial hg b (α + β) = monomial hg b α * monomial hg b β := by
  rw [monomial, monomial, monomial, ← map_mul, ← map_mul, MvPolynomial.monomial_mul, one_mul]

theorem monomial_single (hg : ∀ x y : g, ⁅x, y⁆ = 0) (b : Module.Basis ι k g) (i : ι) :
    monomial hg b (Finsupp.single i 1) = gen k g (b i) :=
  congrArg FormalSeries.const (polynomialEquiv_X hg b i)

/-- The multiples of the monomials by units of `k` form a topological basis of `U(𝔤)[[h]]`. -/
theorem isTopologicalBasis_smul_monomial (hg : ∀ x y : g, ⁅x, y⁆ = 0) (b : Module.Basis ι k g)
    {c : (ι →₀ ℕ) → k} (hc : ∀ α, IsUnit (c α)) :
    IsTopologicalBasis k fun α => (C (c α) : k⟦X⟧) • monomial hg b α := by
  have h := FormalSeries.isTopologicalBasis_const
    (((MvPolynomial.basisMonomials ι k).map (polynomialEquiv hg b).toLinearEquiv).isUnitSMul hc)
  refine (congrArg (IsTopologicalBasis k) (funext fun α => ?_)).mp h
  rw [Module.Basis.isUnitSMul_apply, FormalSeries.const_smul, Module.Basis.map_apply,
    MvPolynomial.coe_basisMonomials]
  rfl

/-- The monomials in the elements of the basis form a topological basis of `U(𝔤)[[h]]`. -/
theorem isTopologicalBasis_monomial (hg : ∀ x y : g, ⁅x, y⁆ = 0) (b : Module.Basis ι k g) :
    IsTopologicalBasis k (monomial hg b) := by
  have h := isTopologicalBasis_smul_monomial hg b (c := fun _ => 1) fun _ => isUnit_one
  simp only [map_one, one_smul] at h
  exact h

/-- Two maps of algebras over `k⟦X⟧` from `U(𝔤)[[h]]` to a separated algebra that agree on a basis
of `𝔤` are equal. -/
theorem algHom_ext_basis {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B] (b : Module.Basis ι k g)
    {φ ψ : EnvelopingSeries k g →ₐ[k⟦X⟧] B}
    (h : ∀ i, φ (gen k g (b i)) = ψ (gen k g (b i))) : φ = ψ := by
  refine algHom_ext_gen fun x => ?_
  induction b.mem_span x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h i
  | zero => rw [gen, map_zero, map_zero, map_zero, map_zero]
  | add x y _ _ hx hy =>
    have e : gen k g (x + y) = gen k g x + gen k g y := by rw [gen, map_add, map_add]; rfl
    rw [e, map_add, map_add, hx, hy]
  | smul c x _ hx =>
    have e : gen k g (c • x) = (C c : k⟦X⟧) • gen k g x := by
      rw [gen, map_smul, FormalSeries.const_smul]
      rfl
    rw [e, map_smul, map_smul, hx]

section Lift

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- For an abelian Lie algebra `𝔤` with a basis `b`, the map of algebras over `k⟦X⟧` from
`U(𝔤)[[h]]` to a commutative, separated and complete algebra `B` that sends the element `bᵢ` of
the basis to `wᵢ`. -/
noncomputable def liftBasis (hg : ∀ x y : g, ⁅x, y⁆ = 0) (b : Module.Basis ι k g)
    (hB : ∀ x y : B, Commute x y) (w : ι → B) : EnvelopingSeries k g →ₐ[k⟦X⟧] B :=
  letI : CommRing B := { (inferInstance : Ring B) with mul_comm := hB }
  FormalSeries.liftHom
    ((MvPolynomial.eval₂Hom ((algebraMap k⟦X⟧ B).comp C) w).comp
      ((polynomialEquiv hg b).symm : UniversalEnvelopingAlgebra k g →+* MvPolynomial ι k))
    fun c => by
      change MvPolynomial.eval₂Hom ((algebraMap k⟦X⟧ B).comp C) w
        ((polynomialEquiv hg b).symm (algebraMap k _ c)) = _
      rw [AlgEquiv.commutes]
      exact MvPolynomial.eval₂Hom_C _ _ c

theorem liftBasis_gen (hg : ∀ x y : g, ⁅x, y⁆ = 0) (b : Module.Basis ι k g)
    (hB : ∀ x y : B, Commute x y) (w : ι → B) (i : ι) :
    liftBasis hg b hB w (gen k g (b i)) = w i := by
  let _ : CommRing B := { (inferInstance : Ring B) with mul_comm := hB }
  refine (FormalSeries.liftHom_const _ _ _).trans ?_
  change MvPolynomial.eval₂Hom ((algebraMap k⟦X⟧ B).comp C) w
    ((polynomialEquiv hg b).symm (UniversalEnvelopingAlgebra.ι k (b i))) = w i
  rw [← polynomialEquiv_X hg b i, AlgEquiv.symm_apply_apply]
  exact MvPolynomial.eval₂Hom_X' _ _ i

end Lift

end Hadic.EnvelopingSeries
