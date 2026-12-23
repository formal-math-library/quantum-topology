/-
The Poincaré–Birkhoff–Witt theorem for the Lie algebra of matrices, in any characteristic.
-/
import Canon.Lemmas.RingTheory.DerivationPairing
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-!
# The enveloping algebra of `gl` by its action on polynomials

A matrix `X` acts on the polynomials in the entries of a matrix by the derivation given by left
multiplication plus the linear form of `X`.  This is an action of the Lie algebra, and it raises
the degree exactly by multiplying with the form.  So the action on `1` identifies the enveloping
algebra with the polynomials, up to terms of lower degree, in every characteristic.

## Main definitions

* `GarsideBaxter.FiniteGeneration.glValue`: the action on `1`.
* `GarsideBaxter.FiniteGeneration.glValueEquiv`: it is bijective.

## Main results

* `GarsideBaxter.FiniteGeneration.glValue_mul_sub_mem`: it is multiplicative in top degree.
-/

noncomputable section

open MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GarsideBaxter.FiniteGeneration

variable {k : Type*} [Field k] {m : Type*} [Fintype m] [DecidableEq m]

/-- The linear form of a matrix in the entries of the generic matrix. -/
def entryForm : Matrix m m k →ₗ[k] (MvPolynomial (m × m) k) where
  toFun X := ∑ i, ∑ j, X i j • MvPolynomial.X (i, j)
  map_add' X Y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.smul_sum, smul_smul]

/-- The derivation by left multiplication with a matrix. -/
def entryDerivation (X : Matrix m m k) : Derivation k (MvPolynomial (m × m) k)
    (MvPolynomial (m × m) k) :=
  mkDerivation k fun v => ∑ i, X i v.1 • MvPolynomial.X (i, v.2)

omit [DecidableEq m] in
/-- The derivation on a variable. -/
theorem entryDerivation_X (X : Matrix m m k) (v : m × m) :
    entryDerivation X (MvPolynomial.X v) = ∑ i, X i v.1 • MvPolynomial.X (i, v.2) :=
  mkDerivation_X _ _ _

omit [DecidableEq m] in
/-- The derivation of a matrix turns the form of another into the form of the product. -/
theorem entryDerivation_entryForm (X Y : Matrix m m k) :
    entryDerivation X (entryForm Y) = entryForm (X * Y) := by
  simp only [entryForm, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Derivation.map_smul,
      entryDerivation_X,
    Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_comm (γ := m) (f := fun i j => ∑ a, (X i a * Y a j) • _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by rw [mul_comm]

/-- The commutator of the derivations. -/
theorem entryDerivation_commutator (X Y : Matrix m m k) :
    entryDerivation ⁅X, Y⁆ = ⁅entryDerivation X, entryDerivation Y⁆ := by
  refine derivation_ext fun v => ?_
  simp only [Derivation.commutator_apply, entryDerivation_X, map_sum, Derivation.map_smul,
      Finset.smul_sum,
    smul_smul, LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply, sub_smul,
    Finset.sum_sub_distrib, Finset.sum_smul]
  congr 1 <;> (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun a _ => by rw [mul_comm])

variable (k m) in
/-- The action of the matrices on the polynomials. -/
def glAction : Matrix m m k →ₗ⁅k⁆ Module.End k (MvPolynomial (m × m) k) where
  toFun X := (entryDerivation X).toLinearMap + LinearMap.mulLeft k (entryForm X)
  map_add' X Y := by
    refine LinearMap.ext fun f => ?_
    have h : entryDerivation (X + Y) = entryDerivation X + entryDerivation Y :=
      derivation_ext fun v => by simp [entryDerivation_X, add_smul, Finset.sum_add_distrib]
    simp [h, add_mul]
    abel
  map_smul' c X := by
    refine LinearMap.ext fun f => ?_
    have h : entryDerivation (c • X) = c • entryDerivation X :=
      derivation_ext fun v => by simp [entryDerivation_X, smul_smul, Finset.smul_sum]
    simp [h, smul_add]
  map_lie' {X Y} := by
    refine LinearMap.ext fun f => ?_
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.add_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe, map_add,
      Derivation.leibniz, smul_eq_mul, map_sub, entryDerivation_entryForm]
    rw [← LieRing.of_associative_ring_bracket (X), entryDerivation_commutator,
      Derivation.commutator_apply]
    ring

variable (k m) in
/-- The action of the enveloping algebra. -/
def glRep : UniversalEnvelopingAlgebra k (Matrix m m k) →ₐ[k] Module.End k (MvPolynomial (m × m) k)
    :=
  UniversalEnvelopingAlgebra.lift k (glAction k m)

/-- A matrix acts by its operator. -/
theorem glRep_ι (X : Matrix m m k) (f : MvPolynomial (m × m) k) :
    glRep k m (UniversalEnvelopingAlgebra.ι k X) f = entryDerivation X f + entryForm X * f := by
  rw [glRep, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

variable (k m) in
/-- The action on `1`. -/
def glValue : UniversalEnvelopingAlgebra k (Matrix m m k) →ₗ[k] (MvPolynomial (m × m) k) :=
  (LinearMap.applyₗ (1 : MvPolynomial (m × m) k)).comp (glRep k m).toLinearMap

/-- The value is the action on `1`. -/
theorem glValue_apply (u : UniversalEnvelopingAlgebra k (Matrix m m k)) : glValue k m u = glRep k m
    u 1 :=
  rfl

/-- The value of a product. -/
theorem glValue_mul (u v : UniversalEnvelopingAlgebra k (Matrix m m k)) : glValue k m (u * v) =
    glRep k m u (glValue k m v) := by
  rw [glValue_apply, glValue_apply, map_mul, Module.End.mul_apply]

/-- The value of `1`. -/
theorem glValue_one : glValue k m 1 = 1 := by
  simp [glValue_apply]

/-- The value of a matrix is its linear form. -/
theorem glValue_ι (X : Matrix m m k) :
    glValue k m (UniversalEnvelopingAlgebra.ι k X) = entryForm X := by
  rw [glValue_apply, glRep_ι, Derivation.map_one_eq_zero, zero_add, mul_one]

/-- The linear form of a multiple of an elementary matrix. -/
theorem entryForm_single (v : m × m) (c : k) :
    entryForm (Matrix.single v.1 v.2 c) = c • (MvPolynomial.X v : MvPolynomial (m × m) k) := by
  simp [entryForm, Matrix.single_apply, ite_and, ite_smul]

section Degree

variable (k) in
/-- The polynomials of degree below a bound. -/
def degreeBelow (σ : Type*) (d : ℕ) : Submodule k (MvPolynomial σ k) :=
  restrictSupport k {a | a.degree < d}

/-- The filtration by degree increases. -/
theorem degreeBelow_mono {σ : Type*} {d e : ℕ} (h : d ≤ e) :
    degreeBelow k σ d ≤ degreeBelow k σ e :=
  restrictSupport_mono k fun _ (ha : _ < d) => lt_of_lt_of_le ha h

/-- A monomial of small degree lies in the filtration. -/
theorem monomial_mem_degreeBelow {σ : Type*} {d : ℕ} {a : σ →₀ ℕ} (h : a.degree < d) (c : k) :
    monomial a c ∈ degreeBelow k σ d :=
  (monomial_mem_restrictSupport k).2 (.inl h)

/-- A variable has degree below two. -/
theorem X_mem_degreeBelow {σ : Type*} (v : σ) : (X v : MvPolynomial σ k) ∈ degreeBelow k σ 2 :=
  monomial_mem_degreeBelow (by simp) 1

/-- The filtration is multiplicative. -/
theorem mul_mem_degreeBelow {σ : Type*} {d e : ℕ} {f g : MvPolynomial σ k}
    (hf : f ∈ degreeBelow k σ (d + 1)) (hg : g ∈ degreeBelow k σ e) :
    f * g ∈ degreeBelow k σ (d + e) := by
  have h := restrictSupport_add (R := k) (σ := σ) {a | a.degree < d + 1} {a | a.degree < e}
  refine restrictSupport_mono k ?_ (h ▸ Submodule.mul_mem_mul hf hg)
  rintro _ ⟨a, (ha : a.degree < d + 1), b, (hb : b.degree < e), rfl⟩
  show (a + b).degree < d + e
  rw [map_add]
  omega

/-- The filtration exhausts the polynomials. -/
theorem exists_mem_degreeBelow {σ : Type*} (f : MvPolynomial σ k) :
    ∃ d, f ∈ degreeBelow k σ d := by
  classical
  exact ⟨f.support.sup Finsupp.degree + 1, fun a ha =>
    Nat.lt_succ_of_le (Finset.le_sup (f := Finsupp.degree) ha)⟩

omit [DecidableEq m] in
/-- A linear form has degree below two. -/
theorem entryForm_mem_degreeBelow (X : Matrix m m k) :
    entryForm X ∈ degreeBelow k (m × m) 2 :=
  sum_mem fun _ _ => sum_mem fun _ _ => Submodule.smul_mem _ _ (X_mem_degreeBelow _)

omit [DecidableEq m] in
/-- The derivations keep the degree. -/
theorem entryDerivation_mem_degreeBelow (X : Matrix m m k) {d : ℕ} {f : MvPolynomial (m × m) k}
    (hf : f ∈ degreeBelow k (m × m) d) : entryDerivation X f ∈ degreeBelow k (m × m) d := by
  classical
  rw [f.as_sum, map_sum]
  refine sum_mem fun a ha => ?_
  have had : a.degree < d := hf ha
  rw [entryDerivation, mkDerivation_monomial, Finsupp.sum]
  refine Submodule.smul_mem _ _ (sum_mem fun v hv => ?_)
  rw [Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  rw [smul_comm, smul_eq_mul, MvPolynomial.X, monomial_mul]
  refine Submodule.smul_mem _ _ (monomial_mem_degreeBelow ?_ _)
  have hle : Finsupp.single v 1 ≤ a := Finsupp.single_le_iff.2
    (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv))
  have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
  rw [map_add, Finsupp.degree_single] at this
  rw [map_add, Finsupp.degree_single]
  omega

/-- A map that differs from the identity by lower degree is bijective. -/
theorem bijective_of_sub_mem_degreeBelow {σ : Type*}
    (F : MvPolynomial σ k →ₗ[k] MvPolynomial σ k)
    (hF : ∀ a : σ →₀ ℕ, F (monomial a 1) - monomial a 1 ∈ degreeBelow k σ a.degree) :
    Function.Bijective F := by
  classical
  have hsub : ∀ d, ∀ f ∈ degreeBelow k σ (d + 1), F f - f ∈ degreeBelow k σ d := fun d f hf => by
    rw [f.as_sum, map_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun a ha => ?_
    have had : a.degree < d + 1 := hf ha
    rw [← mul_one (coeff a f), ← smul_eq_mul, ← smul_monomial, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ (degreeBelow_mono (Nat.le_of_lt_succ had) (hF a))
  have hbot : degreeBelow k σ 0 = ⊥ := (Submodule.eq_bot_iff _).2 fun f hf =>
    support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2 fun a ha => Nat.not_lt_zero _ (hf ha))
  refine ⟨(injective_iff_map_eq_zero F).2 fun f hf => ?_, fun g => ?_⟩
  · obtain ⟨d, hd⟩ := exists_mem_degreeBelow f
    induction d with
    | zero => rwa [hbot] at hd
    | succ d ih =>
      have := hsub d f hd
      rw [hf, zero_sub, neg_mem_iff] at this
      exact ih this
  · obtain ⟨d, hd⟩ := exists_mem_degreeBelow g
    induction d generalizing g with
    | zero => exact ⟨0, by rw [map_zero, show g = 0 by simpa [hbot] using hd]⟩
    | succ d ih =>
      obtain ⟨f, hf⟩ := ih _ (hsub d g hd)
      exact ⟨g - f, by rw [map_sub, hf]; abel⟩

end Degree

/-- The product of a word in the standard basis. -/
def matrixWord (l : List (m × m)) : (UniversalEnvelopingAlgebra k (Matrix m m k)) :=
  (l.map fun v => UniversalEnvelopingAlgebra.ι k (Matrix.stdBasis k m m v)).prod

/-- The value of a product with an elementary matrix on the left. -/
theorem glValue_stdBasis_mul (v : m × m) (u : UniversalEnvelopingAlgebra k (Matrix m m k)) :
    glValue k m (UniversalEnvelopingAlgebra.ι k (Matrix.stdBasis k m m v) * u) =
      entryDerivation (Matrix.stdBasis k m m v) (glValue k m u) + X v * glValue k m u := by
  rw [glValue_mul, glRep_ι, Matrix.stdBasis_eq_single, entryForm_single, one_smul]

/-- A word acts on `1` by its monomial up to lower degree. -/
theorem glValue_matrixWord_sub_mem (l : List (m × m)) :
    glValue k m (matrixWord l) - (l.map X).prod ∈ degreeBelow k (m × m) l.length ∧
      ((l.map X).prod : MvPolynomial (m × m) k) ∈ degreeBelow k (m × m) (l.length + 1) := by
  induction l with
  | nil =>
    refine ⟨by simp [matrixWord, glValue_one], ?_⟩
    exact monomial_mem_degreeBelow (a := (0 : m × m →₀ ℕ)) (by simp) (1 : k)
  | cons v l ih =>
    obtain ⟨h₁, h₂⟩ := ih
    have hw : matrixWord (k := k) (v :: l) =
        UniversalEnvelopingAlgebra.ι k (Matrix.stdBasis k m m v) * matrixWord l := by
      simp [matrixWord]
    have hval : glValue k m (matrixWord l) ∈ degreeBelow k (m × m) (l.length + 1) := by
      simpa using add_mem (degreeBelow_mono (Nat.le_succ _) h₁) h₂
    refine ⟨?_, ?_⟩
    · rw [hw, glValue_stdBasis_mul, List.map_cons, List.prod_cons, List.length_cons,
        add_sub_assoc, ← mul_sub]
      refine add_mem (entryDerivation_mem_degreeBelow _ hval) ?_
      rw [add_comm]
      exact mul_mem_degreeBelow (X_mem_degreeBelow v) h₁
    · rw [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm l.length 1,
        Nat.add_assoc]
      exact mul_mem_degreeBelow (X_mem_degreeBelow v) h₂

/-- The words of exponents span the enveloping algebra. -/
theorem span_exponentWord_matrix :
    Submodule.span k (Set.range (DerivationPairing.exponentWord (Matrix.stdBasis k m m))) = ⊤ := by
  classical
  let S : Submodule k (UniversalEnvelopingAlgebra k (Matrix m m k)) := Submodule.span k
      (Set.range (matrixWord (k := k) (m := m)))
  suffices hS : S = ⊤ by
    refine eq_top_iff.2 (hS ▸ Submodule.span_le.2 ?_)
    rintro _ ⟨l, rfl⟩
    exact DerivationPairing.prod_mem_span_exponentWord _ l
  let A : Subalgebra k (UniversalEnvelopingAlgebra k (Matrix m m k)) := S.toSubalgebra
      (Submodule.subset_span ⟨[], rfl⟩) fun a b ha hb => by
    have := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨l, rfl⟩, _, ⟨l', rfl⟩, rfl⟩
    exact ⟨l ++ l', by simp [matrixWord]⟩
  have hι : ∀ X : Matrix m m k, UniversalEnvelopingAlgebra.ι k X ∈ S := fun X => by
    rw [← (Matrix.stdBasis k m m).sum_repr X, map_sum]
    refine sum_mem fun v _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[v], by simp [matrixWord]⟩)
  refine eq_top_iff.2 fun u _ => ?_
  obtain ⟨t, rfl⟩ := RingCon.mk'_surjective _ u
  have ht : t ∈ Algebra.adjoin k (Set.range (TensorAlgebra.ι k (M := Matrix m m k))) := by
    rw [TensorAlgebra.adjoin_range_ι]
    trivial
  exact (Algebra.adjoin_le (S := A.comap (UniversalEnvelopingAlgebra.mkAlgHom k (Matrix m m k)))
    (by rintro _ ⟨X, rfl⟩; exact hι X) ht :)

omit [Fintype m] [DecidableEq m] in
/-- A monomial is the product of its variables. -/
theorem monomial_eq_prod_toList (a : m × m →₀ ℕ) :
    (monomial a 1 : MvPolynomial (m × m) k) = ((Finsupp.toMultiset a).toList.map X).prod := by
  rw [Multiset.prod_map_toList, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index pow_zero pow_add, monomial_eq, map_one, one_mul]

/-- The values of the ordered words form a basis. -/
theorem bijective_glValue_comp_exponentWord :
    Function.Bijective ((glValue k m).comp ((basisMonomials (m × m) k).constr k
      (DerivationPairing.exponentWord (Matrix.stdBasis k m m)))) := by
  refine bijective_of_sub_mem_degreeBelow _ fun a => ?_
  rw [LinearMap.comp_apply, show (monomial a (1 : k)) = basisMonomials (m × m) k a from
    (congrFun (coe_basisMonomials (m × m) k) a).symm, Module.Basis.constr_basis,
    congrFun (coe_basisMonomials (m × m) k) a, monomial_eq_prod_toList]
  have h := (glValue_matrixWord_sub_mem (k := k) (Finsupp.toMultiset a).toList).1
  rw [Multiset.length_toList, Finsupp.card_toMultiset] at h
  exact h

/-- The action on `1` is bijective. -/
theorem glValue_bijective : Function.Bijective (glValue k m) := by
  have h := bijective_glValue_comp_exponentWord (k := k) (m := m)
  have hsurj : Function.Surjective ((basisMonomials (m × m) k).constr k
      (DerivationPairing.exponentWord (Matrix.stdBasis k m m))) := by
    rw [← LinearMap.range_eq_top, Module.Basis.constr_range, span_exponentWord_matrix]
  refine ⟨fun u v huv => ?_, fun f => ?_⟩
  · obtain ⟨f, rfl⟩ := hsurj u
    obtain ⟨g, rfl⟩ := hsurj v
    rw [h.1 huv]
  · obtain ⟨g, hg⟩ := h.2 f
    exact ⟨_, hg⟩

variable (k m) in
/-- The enveloping algebra is, as a vector space, the polynomials in the entries. -/
def glValueEquiv : UniversalEnvelopingAlgebra k (Matrix m m k) ≃ₗ[k] (MvPolynomial (m × m) k) :=
  LinearEquiv.ofBijective (glValue k m) glValue_bijective

/-- The equivalence is the value. -/
@[simp]
theorem glValueEquiv_apply (u : UniversalEnvelopingAlgebra k (Matrix m m k)) : glValueEquiv k m u =
    glValue k m u :=
  rfl

/-- The action on `1` is multiplicative in top degree. -/
theorem glValue_mul_sub_mem {u v : UniversalEnvelopingAlgebra k (Matrix m m k)} {d e : ℕ}
    (hu : glValue k m u ∈ degreeBelow k (m × m) (d + 1))
    (hv : glValue k m v ∈ degreeBelow k (m × m) (e + 1)) :
    glValue k m (u * v) - glValue k m u * glValue k m v ∈ degreeBelow k (m × m) (d + e) := by
  classical
  let Z : Submodule k (UniversalEnvelopingAlgebra k (Matrix m m k)) :=
    { carrier := {u | ∀ g ∈ degreeBelow k (m × m) (e + 1),
        glRep k m u g - glValue k m u * g ∈ degreeBelow k (m × m) (d + e)}
      add_mem' := fun {a b} ha hb g hg => by
        have := add_mem (ha g hg) (hb g hg)
        rw [map_add, LinearMap.add_apply, map_add, add_mul]
        convert this using 1
        abel
      zero_mem' := fun g _ => by simp
      smul_mem' := fun c a ha g hg => by
        have := Submodule.smul_mem _ c (ha g hg)
        rw [map_smul, LinearMap.smul_apply, map_smul, smul_mul_assoc]
        rwa [smul_sub] at this }
  suffices h : u ∈ Z by
    rw [glValue_mul]
    exact h _ hv
  have hwords : ∀ l : List (m × m), l.length ≤ d → matrixWord l ∈ Z := by
    intro l hl g hg
    suffices key : glRep k m (matrixWord l) g - glValue k m (matrixWord l) * g ∈
        degreeBelow k (m × m) (l.length + e) from degreeBelow_mono (by omega) key
    clear hl
    induction l with
    | nil => simp [matrixWord, glValue_one]
    | cons w l ih =>
      have hcons : matrixWord (k := k) (w :: l) =
          UniversalEnvelopingAlgebra.ι k (Matrix.stdBasis k m m w) * matrixWord l := by
        simp [matrixWord]
      obtain ⟨h₁, h₂⟩ := glValue_matrixWord_sub_mem (k := k) l
      have hval : glValue k m (matrixWord l) ∈ degreeBelow k (m × m) (l.length + 1) := by
        simpa using add_mem (degreeBelow_mono (Nat.le_succ _) h₁) h₂
      have hval' : glValue k m (matrixWord l) * g ∈ degreeBelow k (m × m) (l.length + e + 1) :=
        mul_mem_degreeBelow (d := l.length) (e := e + 1) hval hg
      have hrep : glRep k m (matrixWord l) g ∈ degreeBelow k (m × m) (l.length + e + 1) := by
        simpa using add_mem (degreeBelow_mono (Nat.le_succ _) ih) hval'
      rw [hcons, map_mul, Module.End.mul_apply, glRep_ι, glValue_stdBasis_mul,
        Matrix.stdBasis_eq_single, entryForm_single, one_smul, List.length_cons,
        show l.length + 1 + e = 1 + (l.length + e) by omega]
      have e₁ := mul_mem_degreeBelow (X_mem_degreeBelow w) ih
      have e₂ := degreeBelow_mono (show l.length + e + 1 ≤ 1 + (l.length + e) by omega)
        (entryDerivation_mem_degreeBelow (Matrix.single w.1 w.2 (1 : k)) hrep)
      have e₃ : entryDerivation (Matrix.single w.1 w.2 (1 : k)) (glValue k m (matrixWord l)) * g ∈
          degreeBelow k (m × m) (1 + (l.length + e)) :=
        degreeBelow_mono (by omega)
          (mul_mem_degreeBelow (entryDerivation_mem_degreeBelow _ hval) hg)
      have := sub_mem (add_mem e₂ e₁) e₃
      convert this using 1
      ring
  let T : Submodule k (UniversalEnvelopingAlgebra k (Matrix m m k)) := Submodule.span k
      (matrixWord '' {l | l.length ≤ d})
  suffices hT : ∀ f ∈ degreeBelow k (m × m) (d + 1), ∃ t ∈ T, glValue k m t = f by
    obtain ⟨t, ht, htu⟩ := hT _ hu
    rw [← glValue_bijective.1 htu]
    exact Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hwords l hl) ht
  intro f hf
  suffices key : ∀ n, n ≤ d + 1 → degreeBelow k (m × m) n ≤ T.map (glValue k m) from
    key _ le_rfl hf
  intro n
  induction n with
  | zero =>
    intro _ f hf
    rw [show f = 0 from support_eq_empty.1
      (Finset.eq_empty_iff_forall_notMem.2 fun a ha => Nat.not_lt_zero _ (hf ha))]
    exact zero_mem _
  | succ n ih =>
    intro hn f hf
    rw [f.as_sum]
    refine sum_mem fun a ha => ?_
    have had : a.degree < n + 1 := hf ha
    rw [← mul_one (coeff a f), ← smul_eq_mul, ← smul_monomial]
    refine Submodule.smul_mem _ _ ?_
    obtain hlt | heq := (Nat.le_of_lt_succ had).lt_or_eq
    · exact ih (by omega) (monomial_mem_degreeBelow hlt 1)
    · have h := (glValue_matrixWord_sub_mem (k := k) (Finsupp.toMultiset a).toList).1
      rw [Multiset.length_toList, Finsupp.card_toMultiset, ← monomial_eq_prod_toList,
        show (a.sum fun _ => id) = a.degree from rfl] at h
      have hw : glValue k m (matrixWord (Finsupp.toMultiset a).toList) ∈ T.map (glValue k m) :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, by
          simp only [Set.mem_ofPred_eq, Multiset.length_toList, Finsupp.card_toMultiset]
          show a.degree ≤ d
          omega, rfl⟩)
      have := sub_mem hw (ih (by omega) (heq ▸ h))
      simpa using this

end GarsideBaxter.FiniteGeneration

end
