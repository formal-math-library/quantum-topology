/-
Integration over the fixed maps with given branch points.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.GraphIntegral
import Canon.Lemmas.GromovWitten.VirtualClass.ActionContinuous
import Canon.Lemmas.GromovWitten.VirtualClass.AssemblyBranch
import Canon.Lemmas.GromovWitten.VirtualClass.DilatedAssembly
import Canon.Lemmas.GromovWitten.VirtualClass.FixedPullback
import Canon.Lemmas.GromovWitten.VirtualClass.GluingContinuity
import Canon.Lemmas.GromovWitten.VirtualClass.PointClass
import Canon.Lemmas.GromovWitten.VirtualClass.SmallSpace
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Integrals over the fixed maps

The multiplicative group acts on the space of stable maps to the sphere.  Its fixed points are the
maps that are put together along graphs, so an equivariant class of the space has a value on the
moduli space of the curves at the vertices of every graph, a polynomial in the parameter.  The sum
of the integrals over the graphs with `j` branch points at `0`, each against a given class, is a
polynomial.  These polynomials are the values of exactly one linear form on the multiples of the
classes of the fixed branch divisors.

## Main definitions

* `GromovWitten.FixedMaps.graphPullback`: the value of a class on the maps with a given graph.
* `GromovWitten.FixedMaps.fixedForm`: the integral over the maps with `j` branch points at `0`.
* `GromovWitten.FixedMaps.branchMap`: the branch map on the small copy of the space.

## Main results

* `GromovWitten.FixedMaps.existsUnique_fixedForm`: the linear form with these values.
-/

open Function Set GromovWitten.TorusKnotBrane StableMappingClass.Moduli StableMappingClass.Recon
open AlgebraicTopology Polynomial
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten

section Coefficients

variable {A : Type*} [Ring A] [Algebra ℂ A] (I : A →ₗ[ℂ] ℂ)

/-- A linear form, applied to the coefficients of polynomials. -/
def coeffForm : A[X] →ₗ[ℂ] ℂ[X] :=
  Polynomial.lsum fun n => (Polynomial.monomial n : ℂ →ₗ[ℂ] ℂ[X]) ∘ₗ I

/-- The value at a monomial. -/
theorem coeffForm_monomial (n : ℕ) (a : A) : coeffForm I (monomial n a) = monomial n (I a) :=
  Polynomial.sum_monomial_index _ _ (by simp)

@[simp]
theorem coeff_coeffForm (f : A[X]) (n : ℕ) : (coeffForm I f).coeff n = I (f.coeff n) := by
  induction f using Polynomial.induction_on' with
  | add f f' hf hf' => rw [map_add, coeff_add, coeff_add, hf, hf', map_add]
  | monomial k a =>
    rw [coeffForm_monomial, coeff_monomial, coeff_monomial]
    split_ifs <;> simp

/-- It respects the parameter. -/
theorem coeffForm_mul_X (f : A[X]) : coeffForm I (f * X) = X * coeffForm I f := by
  ext n
  cases n <;> simp

/-- It respects the powers of the parameter. -/
theorem coeffForm_mul_X_pow (f : A[X]) (n : ℕ) :
    coeffForm I (f * X ^ n) = X ^ n * coeffForm I f := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, one_mul]
  | succ n ih => rw [pow_succ, ← mul_assoc, coeffForm_mul_X, ih, pow_succ', mul_assoc]

/-- The value of the polynomial at a number. -/
theorem eval_coeffForm (f : A[X]) (t : ℂ) :
    (coeffForm I f).eval t = I (f.eval (algebraMap ℂ A t)) := by
  induction f using Polynomial.induction_on' with
  | add f f' hf hf' => rw [map_add, eval_add, eval_add, hf, hf', map_add]
  | monomial k a =>
    rw [coeffForm_monomial, eval_monomial, eval_monomial, ← map_pow, ← Algebra.commutes,
      ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

end Coefficients

namespace FixedMaps

attribute [local instance] nonzeroSeqAction

variable {g d a b e : ℕ}

/-- The moduli space of the curves at the vertices of a graph of fixed maps. -/
abbrev VertexModuli (Γ : FixedGraph g d 0 a b e) : Type 1 :=
  ∀ v, StableNodalCurve.Moduli (Γ.genus v) (numPoints Γ ![] v)

/-- The equivariant cohomology of the space of stable maps. -/
abbrev MapCohomology (g d : ℕ) : Type :=
  ComplexCohomology (HomotopyQuotient Unit (StableMap.SmallModuli g 0 d))

/-- A cover ends at every vertex. -/
theorem exists_slotVertex_eq_of_pos (hd : 0 < d) (Γ : FixedGraph g d 0 a b e) (v : Fin a ⊕ Fin b) :
    ∃ s, slotVertex Γ (![] : Fin 0 → Fin a ⊕ Fin b) (.inl s) = v :=
  exists_slotVertex_eq ⟨0, pos_of_fixedGraph hd Γ⟩ v

/-- The fixed maps with a given graph, in the space of stable maps. -/
def graphMap (hd : 0 < d) (Γ : FixedGraph g d 0 a b e) :
    C(∀ v, SmallModuli (Γ.genus v) (numPoints Γ ![] v), StableMap.SmallModuli g 0 d) where
  toFun x := StableMap.toSmallModuli g 0 d
    (glueMap (fun v _ => exists_slotVertex_eq_of_pos hd Γ v) fun v =>
      (toSmallModuli _ _).symm (x v))
  continuous_toFun := (StableMap.toSmallModuli g 0 d).continuous.comp
    ((continuous_glueMap _).comp (by fun_prop))

/-- They are fixed. -/
theorem smul_graphMap (hd : 0 < d) (Γ : FixedGraph g d 0 a b e) (t : Unit → ℂˣ) (x) :
    t • graphMap hd Γ x = graphMap hd Γ x :=
  (StableMap.toSmallModuli_smul t _).symm.trans
    (congrArg (StableMap.toSmallModuli g 0 d) (smul_glueMap _ t _))

/-- The values of equivariant classes of the space of stable maps on the fixed maps with a given
graph: polynomials over the cohomology of the moduli space of the curves at the vertices. -/
def graphPullback (hd : 0 < d) (Γ : FixedGraph g d 0 a b e) :
    MapCohomology g d →ₐ[ℂ] (ComplexCohomology (VertexModuli Γ))[X] :=
  (mapAlgHom (StableMappingClass.cohomologyRingTransport ℂ (⟨fun x v => toSmallModuli _ _ (x v),
    by fun_prop⟩ : C(VertexModuli Γ, ∀ v, SmallModuli (Γ.genus v) (numPoints Γ ![] v))))).comp
      (fixedPullback (graphMap hd Γ) (smul_graphMap hd Γ))

/-- The integral of an equivariant class over the fixed maps with a given graph, against a class
there. -/
def graphForm (hd : 0 < d) (Γ : FixedGraph g d 0 a b e)
    (E : (ComplexCohomology (VertexModuli Γ))[X]) : MapCohomology g d →ₗ[ℂ] ℂ[X] where
  toFun x := coeffForm (graphIntegral (fun v => Γ.genus v) (numPoints Γ ![]))
    (graphPullback hd Γ x * E)
  map_add' x y := by rw [map_add, add_mul, map_add]
  map_smul' r x := by rw [map_smul, smul_mul_assoc, map_smul, RingHom.id_apply]

/-- **The integral over the maps with the branch divisor** `j [0] + (r - j) [∞]`, against given
classes.  It is the sum over the numbered graphs with `j` branch points at `0`, divided by the
numbers of numberings and by the degrees of the covers. -/
def fixedForm (hd : 0 < d)
    (E : ∀ ⦃a b e⦄ (Γ : FixedGraph g d 0 a b e), (ComplexCohomology (VertexModuli Γ))[X]) (j : ℕ) :
    MapCohomology g d →ₗ[ℂ] ℂ[X] :=
  ∑ e ∈ Finset.range (d + 1), ∑ a ∈ Finset.range (e + 2), ∑ b ∈ Finset.range (e + 2),
    ((a.factorial * b.factorial * e.factorial : ℕ) : ℂ)⁻¹ •
      ∑ Γ : FixedGraph g d 0 a b e with ∑ v, branchNumber Γ (.inl v) = j,
        (∏ k, (Γ.degree k : ℂ))⁻¹ • graphForm hd Γ (E Γ)

variable {hd : 0 < d}
  {E : ∀ ⦃a b e⦄ (Γ : FixedGraph g d 0 a b e), (ComplexCohomology (VertexModuli Γ))[X]}

/-- The value of the integral at a number, as a sum over the graphs. -/
theorem eval_fixedForm (j : ℕ) (x : MapCohomology g d) (t : ℂ) :
    (fixedForm hd E j x).eval t = sumFixedGraph g d 0 fun Γ =>
      if ∑ v, branchNumber Γ (.inl v) = j then
        graphIntegral (fun v => Γ.genus v) (numPoints Γ ![])
          ((graphPullback hd Γ x * E Γ).eval (algebraMap ℂ _ t)) / ∏ k, (Γ.degree k : ℂ)
      else 0 := by
  simp only [fixedForm, sumFixedGraph, LinearMap.sum_apply, LinearMap.smul_apply, eval_finsetSum,
    eval_smul, Finset.sum_filter, smul_eq_mul]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl
    fun b _ => ?_
  rw [div_eq_inv_mul]
  refine congrArg _ (Finset.sum_congr rfl fun Γ _ => ?_)
  split_ifs
  · rw [div_eq_inv_mul, LinearMap.smul_apply, eval_smul, smul_eq_mul]
    exact congrArg _ (eval_coeffForm _ _ _)
  · simp

/-- A class with a constant multiple of the parameter as its value at the fixed maps. -/
theorem fixedForm_mul {j : ℕ} {y : MapCohomology g d} {m : ℂ}
    (hy : ∀ {a b e} (Γ : FixedGraph g d 0 a b e), ∑ v, branchNumber Γ (.inl v) = j →
      graphPullback hd Γ y = m • X) (x : MapCohomology g d) :
    fixedForm hd E j (x * y) = m • (X * fixedForm hd E j x) := by
  have h {a b e} (Γ : FixedGraph g d 0 a b e) (hΓ : ∑ v, branchNumber Γ (.inl v) = j) :
      graphForm hd Γ (E Γ) (x * y) = m • (X * graphForm hd Γ (E Γ) x) := by
    change coeffForm _ _ = m • (X * coeffForm _ _)
    rw [map_mul (graphPullback hd Γ), hy Γ hΓ, mul_smul_comm, smul_mul_assoc, map_smul, mul_assoc,
      X_mul, ← mul_assoc, coeffForm_mul_X]
  simp only [fixedForm, LinearMap.sum_apply, LinearMap.smul_apply, Finset.mul_sum, mul_smul_comm,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl
    fun b _ => Finset.sum_congr rfl fun Γ hΓ => ?_
  rw [h Γ (Finset.mem_filter.1 hΓ).2, smul_comm m, smul_comm m]

/-- The branch map on the small copy of the space. -/
def branchMap {r : ℕ} (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) :
    C(StableMap.SmallModuli g 0 d, FormSpace r) where
  toFun x := StableMap.Moduli.branchForm hd hr ((StableMap.toSmallModuli g 0 d).symm x)
  continuous_toFun := (StableMap.Moduli.continuous_branchForm hd hr).comp
    (StableMap.toSmallModuli g 0 d).symm.continuous

/-- The branch map of the small copy is that of the space. -/
theorem branchMap_toSmallModuli {r : ℕ} (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d)
    (x : StableMap.Moduli g 0 d) :
    branchMap hd hr (StableMap.toSmallModuli g 0 d x) = StableMap.Moduli.branchForm hd hr x :=
  congrArg (StableMap.Moduli.branchForm hd hr) ((StableMap.toSmallModuli g 0 d).symm_apply_apply x)

/-- It is equivariant. -/
theorem branchMap_smul {r : ℕ} (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) (t : Unit → ℂˣ)
    (x : StableMap.SmallModuli g 0 d) : branchMap hd hr (t • x) = t • branchMap hd hr x := by
  obtain ⟨x, rfl⟩ := (StableMap.toSmallModuli g 0 d).surjective x
  rw [← StableMap.toSmallModuli_smul, branchMap_toSmallModuli, branchMap_toSmallModuli,
    StableMap.Moduli.smul_branchForm]

/-- The value of the hyperplane class on fixed points over the divisor `j [0] + (r - j) [∞]`. -/
theorem fixedPullback_hyperplaneClass {F : Type} [TopologicalSpace F] {r : ℕ} {j : Fin (r + 1)}
    (φ : C(F, FormSpace r)) (hφ : ∀ (t : Unit → ℂˣ) y, t • φ y = φ y) (h : ∀ y, φ y = .point j) :
    fixedPullback φ hφ (hyperplaneClass r) = (j : ℂ) • X := by
  have h1 := pullback_hyperplaneClass (g := (⟨φ, φ.continuous⟩ : C(Still F, FormSpace r)))
    (fun t y => (hφ t y).symm) h
  rw [← pullback_borelParameter (g := (⟨φ, φ.continuous⟩ : C(Still F, FormSpace r)))
    (fun t y => (hφ t y).symm), ← map_smul] at h1
  exact ((congrArg (toPolynomial F) h1).trans (map_smul (fixedPullback φ hφ) _ _)).trans
    (congrArg _ (fixedPullback_borelParameter φ hφ))

/-- **The hyperplane class of the branch map at the fixed maps.** -/
theorem graphPullback_hyperplaneClass {r : ℕ} (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d)
    (Γ : FixedGraph g d 0 a b e) {j : Fin (r + 1)} (hj : ∑ v, branchNumber Γ (.inl v) = j) :
    graphPullback hd Γ (ComplexCohomology.pullback (homotopyQuotientMap id (branchMap hd hr)
      (branchMap_smul hd hr)) (hyperplaneClass r)) = (j : ℂ) • X := by
  rw [graphPullback, AlgHom.comp_apply, fixedPullback_pullback, fixedPullback_hyperplaneClass _ _
    fun y => (branchMap_toSmallModuli hd hr _).trans (branchForm_glueMap hd hr _ _ hj), map_smul]
  exact congrArg _ (map_X _)

variable [ContinuousSMul (Unit → ℂˣ) (StableMap.Moduli g 0 d)]

/-- The parameter has the value `X`. -/
theorem graphPullback_borelParameter (hd : 0 < d) (Γ : FixedGraph g d 0 a b e) :
    graphPullback hd Γ (borelParameter _) = X := by
  rw [graphPullback, AlgHom.comp_apply, fixedPullback_borelParameter]
  exact map_X _

/-- The integral respects the parameter. -/
theorem fixedForm_mul_borelParameter (j : ℕ) (x : MapCohomology g d) :
    fixedForm hd E j (x * borelParameter _) = X * fixedForm hd E j x :=
  (fixedForm_mul (m := 1) (fun Γ _ => (graphPullback_borelParameter hd Γ).trans (one_smul _ _).symm)
    x).trans (one_smul _ _)

/-- **The linear form with given integrals over the fixed maps**: there is exactly one linear form
on the equivariant cohomology of the space of stable maps that respects the parameter and whose
values on the multiples of the classes of the fixed branch divisors are these integrals. -/
theorem existsUnique_fixedForm {r : ℕ} (hr : r + 2 = 2 * g + 2 * d) :
    ∃! c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹],
      (∀ x, c (x * borelParameter _) = LaurentPolynomial.T 1 * c x) ∧ ∀ (j : Fin (r + 1)) x,
        c (x * ComplexCohomology.pullback (homotopyQuotientMap id (branchMap hd hr)
          (branchMap_smul hd hr)) (pointClass j)) = (fixedForm hd E j x).toLaurent := by
  have key := existsUnique_interpolation_evenRing (m := fun j : Fin (r + 1) => ((j : ℕ) : ℂ))
    (fun j k hjk => Fin.ext (Nat.cast_injective hjk)) (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit
    (u := evenParameter (StableMap.SmallModuli g 0 d))
    (h := evenHyperplaneClass (branchMap_smul hd hr))
    (L := fun j => toLaurentAlg.toLinearMap ∘ₗ fixedForm hd E j) (fun j x => ?_) fun j x => ?_
  · simp only [← evenPullback_pointClass] at key
    exact key
  · exact (congrArg toLaurentAlg (fixedForm_mul_borelParameter (j : ℕ) x)).trans (by
      rw [map_mul]
      exact congrArg (· * _) toLaurent_X)
  · refine (congrArg toLaurentAlg (fixedForm_mul (fun Γ hj =>
      graphPullback_hyperplaneClass hd hr Γ hj) x)).trans ?_
    rw [map_smul, map_mul]
    exact congrArg (fun y => _ • (y * _)) toLaurent_X

end FixedMaps

end GromovWitten
