/-
The ordered monomials in the elementary matrices and the enveloping algebra of `gl`.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.HeightOne.PowerFamily
import Canon.Published3.Algebra.PBWBasis

/-!
# Ordered monomials in the enveloping algebra of the matrices

The proofs identify the enveloping algebra of the Lie algebra of matrices with the polynomials in
the entries, by an action on `1`.  The ordered monomials in the elementary matrices go to the
monomials up to terms of lower degree, so they are a PBW basis.  The element of the proofs that goes
to a monomial exactly is the ordered monomial up to ordered monomials of lower degree.

## Main results

* `Published3.Links.GlMonomial.isPBWBasis_glValueEquiv`
* `Published3.Links.GlMonomial.glMonomial_sub_mem`, `Published3.Links.GlMonomial.glMonomial_ne`
-/

noncomputable section

universe u

open MvPolynomial GarsideBaxter.FiniteGeneration

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published3.Links.GlMonomial

variable (k : Type u) [Field k] {m : Type} [Fintype m] [DecidableEq m] {ι : Type*} [Fintype ι]
  [LinearOrder ι] (e : ι ≃ m × m)

/-- The elementary matrices in the enveloping algebra, in an order of the entries. -/
def elementary (i : ι) : UniversalEnvelopingAlgebra k (Matrix m m k) :=
  UniversalEnvelopingAlgebra.ι k (Matrix.stdBasis k m m (e i))

omit [Fintype ι] [LinearOrder ι] in
/-- A product over a word with repetitions is a product of powers. -/
theorem prod_map_flatMap {A β : Type*} [Monoid A] (l : List ι) (n : ι → ℕ) (f : ι → β) (g : β → A) :
    ((l.flatMap fun i => List.replicate (n i) (f i)).map g).prod =
      (l.map fun i => g (f i) ^ n i).prod := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih]

/-- An ordered monomial in the elementary matrices is a word in them. -/
theorem exists_matrixWord (a : m × m →₀ ℕ) : ∃ l : List (m × m),
    orderedMonomial (elementary k e) (a ∘ e) = matrixWord l ∧ l.length = a.degree ∧
      (∀ v ∈ l, a v ≠ 0) ∧ (l.map fun v => (X v : MvPolynomial (m × m) k)).prod = monomial a 1 := by
  refine ⟨Finset.univ.sort.flatMap fun i : ι => List.replicate (a (e i)) (e i), ?_, ?_, ?_, ?_⟩
  · exact (prod_map_flatMap _ (fun i => a (e i)) e fun v =>
      UniversalEnvelopingAlgebra.ι k (Matrix.stdBasis k m m v)).symm
  · rw [Finsupp.degree_eq_sum, ← Equiv.sum_comp e, List.length_flatMap]
    simp only [List.length_replicate]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
    rfl
  · intro v hv
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hv
    obtain ⟨h, rfl⟩ := List.mem_replicate.1 hi
    exact h
  · rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
      ← Equiv.prod_comp e, prod_map_flatMap, ← Multiset.prod_coe, ← Multiset.map_coe,
      Finset.sort_eq]
    rfl

/-- An ordered monomial in the elementary matrices goes to the monomial in the entries, up to terms
of lower degree. -/
theorem glValue_orderedMonomial_sub_mem (a : m × m →₀ ℕ) :
    glValue k m (orderedMonomial (elementary k e) (a ∘ e)) - monomial a 1 ∈
      degreeBelow k (m × m) a.degree := by
  obtain ⟨l, h1, h2, -, h3⟩ := exists_matrixWord k e a
  rw [h1, ← h2, ← h3]
  exact (glValue_matrixWord_sub_mem l).1

/-- **The ordered monomials in the elementary matrices are a PBW basis**, and the identification
with the polynomials in the entries sends them to the monomials up to terms of lower degree. -/
theorem isPBWBasis_glValueEquiv : IsPBWBasis k (elementary k e) (fun _ => ⊤) ∧
    ∀ a : m × m →₀ ℕ, glValueEquiv k m (orderedMonomial (elementary k e) (a ∘ e)) - monomial a 1 ∈
      degreeBelow k (m × m) a.degree := by
  refine ⟨?_, glValue_orderedMonomial_sub_mem k e⟩
  let b := basisMonomials (m × m) k
  let F := b.constr k fun a => glValue k m (orderedMonomial (elementary k e) (a ∘ e))
  have hF (a) : F (monomial a 1) = glValue k m (orderedMonomial (elementary k e) (a ∘ e)) := by
    rw [show monomial a (1 : k) = b a from (congrFun (coe_basisMonomials (m × m) k) a).symm]
    exact b.constr_basis k _ a
  let Φ := LinearEquiv.ofBijective F (bijective_of_sub_mem_degreeBelow F fun a => by
    rw [hF]
    exact glValue_orderedMonomial_sub_mem k e a)
  let s : (m × m →₀ ℕ) ≃ {a : ι → ℕ // ∀ i, (a i : ℕ∞) < ⊤} :=
    (Finsupp.equivFunOnFinite.trans (e.symm.arrowCongr (Equiv.refl ℕ))).trans
      (Equiv.subtypeUnivEquiv fun a i => ENat.natCast_lt_top _).symm
  refine ⟨((b.map Φ).map (glValueEquiv k m).symm).reindex s, fun a => ?_⟩
  obtain ⟨a, rfl⟩ := s.surjective a
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
    Module.Basis.map_apply, LinearEquiv.symm_apply_eq]
  exact (congrArg F (congrFun (coe_basisMonomials (m × m) k) a)).trans (hF a)

/-- The polynomials of degree below a bound are the values of the combinations of ordered monomials
of degree below it. -/
theorem degreeBelow_le (d : ℕ) : degreeBelow k (m × m) d ≤
    (Submodule.span k (orderedMonomial (elementary k e) '' {b | ∑ i, b i < d})).map
      (glValue k m) := by
  induction d with
  | zero =>
    intro f hf
    rw [show f = 0 from support_eq_empty.1
      (Finset.eq_empty_iff_forall_notMem.2 fun a ha => Nat.not_lt_zero _ (hf ha))]
    exact zero_mem _
  | succ d ih =>
    intro f hf
    rw [f.as_sum]
    refine sum_mem fun a ha => ?_
    have had : a.degree < d + 1 := hf ha
    have hdeg : ∑ i, (a ∘ e) i = a.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Equiv.sum_comp e a
    have hmono : Submodule.span k (orderedMonomial (elementary k e) '' {b | ∑ i, b i < d}) ≤
        Submodule.span k (orderedMonomial (elementary k e) '' {b | ∑ i, b i < d + 1}) :=
      Submodule.span_mono (Set.image_mono fun b (hb : _ < d) => Nat.lt_succ_of_lt hb)
    rw [← mul_one (coeff a f), ← smul_eq_mul, ← smul_monomial]
    refine Submodule.smul_mem _ _ ?_
    have h := Submodule.map_mono hmono
      (ih (degreeBelow_mono (Nat.le_of_lt_succ had) (glValue_orderedMonomial_sub_mem k e a)))
    have h' : glValue k m (orderedMonomial (elementary k e) (a ∘ e)) ∈ (Submodule.span k
        (orderedMonomial (elementary k e) '' {b | ∑ i, b i < d + 1})).map (glValue k m) :=
      ⟨_, Submodule.subset_span ⟨_, hdeg.trans_lt had, rfl⟩, rfl⟩
    simpa using sub_mem h' h

/-- **The element of the proofs for an exponent** is the ordered monomial in the elementary
matrices, up to ordered monomials of lower degree. -/
theorem glMonomial_sub_mem (a : m × m →₀ ℕ) :
    glMonomial k m a - orderedMonomial (elementary k e) (a ∘ e) ∈
      Submodule.span k (orderedMonomial (elementary k e) '' {b | ∑ i, b i < a.degree}) := by
  have h : glValue k m (glMonomial k m a - orderedMonomial (elementary k e) (a ∘ e)) ∈
      degreeBelow k (m × m) a.degree := by
    rw [map_sub, ← glValueEquiv_apply (glMonomial k m a), glMonomial,
      LinearEquiv.apply_symm_apply, ← neg_sub]
    exact neg_mem (glValue_orderedMonomial_sub_mem k e a)
  obtain ⟨u, hu, h⟩ := degreeBelow_le k e _ h
  exact glValue_bijective.1 h ▸ hu

/-- The lower terms do occur: for the square of a diagonal elementary matrix the two differ. -/
theorem glMonomial_ne (i : m) : glMonomial k m (Finsupp.single (i, i) 2) ≠
    orderedMonomial (elementary k e) (Finsupp.single (i, i) 2 ∘ e) := by
  intro h
  obtain ⟨l, h1, h2, h3, -⟩ := exists_matrixWord k e (Finsupp.single (i, i) 2)
  have hl : l = List.replicate 2 (i, i) := List.eq_replicate_iff.2
    ⟨by simpa using h2, fun v hv => by_contra fun hne => h3 v hv (Finsupp.single_eq_of_ne hne)⟩
  have h4 : glValue k m (UniversalEnvelopingAlgebra.ι k (Matrix.stdBasis k m m (i, i))) =
      X (i, i) := by
    rw [glValue_ι, Matrix.stdBasis_eq_single]
    exact (entryForm_single (i, i) 1).trans (one_smul _ _)
  have h5 : (monomial (Finsupp.single (i, i) 2) 1 : MvPolynomial (m × m) k) =
      X (i, i) + X (i, i) * X (i, i) := by
    calc _ = glValueEquiv k m (glMonomial k m (Finsupp.single (i, i) 2)) :=
          (LinearEquiv.apply_symm_apply _ _).symm
      _ = glValue k m (UniversalEnvelopingAlgebra.ι k (Matrix.stdBasis k m m (i, i)) *
          UniversalEnvelopingAlgebra.ι k (Matrix.stdBasis k m m (i, i))) := by
        rw [h, h1, hl]
        simp [matrixWord, List.replicate_succ]
      _ = _ := by
        rw [glValue_stdBasis_mul, h4, entryDerivation_X]
        simp [Matrix.stdBasis_eq_single, Matrix.single_apply]
  rw [← X_pow_eq_monomial, pow_two, right_eq_add] at h5
  exact X_ne_zero _ h5

end Published3.Links.GlMonomial

end
