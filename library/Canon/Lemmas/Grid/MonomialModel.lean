/-
The two models of the associated graded grid complex, and the summands of minus grid homology.
-/
import Canon.Grid.MinusHomology
import Canon.Lemmas.Grid.BlockedBoundary
import Canon.Lemmas.Grid.BlockedSq
import Canon.Lemmas.Grid.ComplexFiltered
import Canon.Lemmas.Grid.CountOp
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span

/-!
# Monomial generators and the polynomial ring

The associated graded grid complex of a grid diagram of grid number `n` is written in two ways:
as the free `k`-module on the pairs `(x, m)` of a grid state and an exponent vector, and as the
free module on the grid states over the polynomial ring `k[U_0, …, U_(n-1)]`.  The pair `(x, m)`
corresponds to `U^m x`.  This file identifies the two models, shows that the identification
carries the differential counting the empty rectangles without `X` of the first model to that of
the second and matches the bidegrees, and deduces that the summand of bidegree `(d, s)` of the
minus homology module is the homology in bidegree `(d, s)` of the first model.

The second half of the file treats the minus homology module: multiplication by the variable of
the column `i` maps the summand of bidegree `(d, s)` into the summand of bidegree
`(d - 2, s - e)`, where `e` is the basis vector of the component of the column `i`; and for the
grid diagram of the unknot of grid number two the differential of the associated graded complex
is computed, and with it the minus homology module: the quotient of the polynomial ring in two
variables by a linear form.  For a sign assignment the linear form is `U_0 - U_1`: a sign
assignment on the grid of size two takes opposite values on the two rectangles that leave the
identity state (`Grid.Diagram.sign_ofCols_one_fin_two`).

The last part compares the second model with the grid complex and its Alexander filtration: the
differential counting the empty rectangles without `X` is the differential of the associated
graded object of the grid complex, that is, the only endomorphism that lowers the Maslov grading
by one, keeps the Alexander multi-grading and differs from the differential of the grid complex by
terms of lower filtration level (`Grid.Diagram.differential_sub_gradedDifferential_mem`,
`Grid.Diagram.eq_gradedDifferential_of_sub_mem`).  The homology of a graded complex is graded
(`Grid.isInternal_endHomologyClasses`), so the minus homology module is the direct sum of its
summands (`Grid.Diagram.minusHomologyPiece_isInternal`).
-/

open Module

namespace Grid

variable (n : ℕ) (k : Type*) [CommRing k]

/-- The basis, over `k`, of the free module over the polynomial ring on the grid states formed by
the elements `U^m x`, for `x` a grid state and `m` an exponent vector. -/
noncomputable def monomialBasis :
    Basis (Equiv.Perm (Fin n) × (Fin n → ℕ)) k (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :=
  (Finsupp.basis fun _ : Equiv.Perm (Fin n) => MvPolynomial.basisMonomials (Fin n) k).reindex
    ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodCongr (Equiv.refl _) Finsupp.equivFunOnFinite))

/-- The basis vector of the pair `(x, m)` is `U^m x`. -/
theorem monomialBasis_apply (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    monomialBasis n k (x, m) =
      Finsupp.single x (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1) := by
  simp [monomialBasis]

/-- The identification, linear over `k`, of the free `k`-module on the pairs `(x, m)` with the
free module over the polynomial ring on the grid states: it sends `(x, m)` to `U^m x`. -/
noncomputable def monomialEquiv :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) ≃ₗ[k]
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :=
  (monomialBasis n k).repr.symm

/-- The identification of the two models sends `a · (x, m)` to `a U^m x`. -/
theorem monomialEquiv_single (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) (a : k) :
    monomialEquiv n k (Finsupp.single (x, m) a) =
      Finsupp.single x (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) a) := by
  unfold monomialEquiv
  rw [Basis.repr_symm_single, monomialBasis_apply, Finsupp.smul_single, MvPolynomial.smul_monomial,
    smul_eq_mul, mul_one]

variable {n}

/-- The product of the powers of the variables with the exponents `e` is the monomial of
exponent vector `e`. -/
theorem prod_X_pow_eq_monomial_fun (e : Fin n → ℕ) :
    ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ e i =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rfl

/-- A linear map induces an additive isomorphism from the quotient by its kernel onto its
range. -/
theorem nonempty_quotient_addEquiv_of_ker_of_range {R V W : Type*} [Ring R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] (ψ : V →ₗ[R] W) (N : Submodule R V)
    (H : AddSubgroup W) (hker : LinearMap.ker ψ = N)
    (hrange : (LinearMap.range ψ).toAddSubgroup = H) : Nonempty ((V ⧸ N) ≃+ ↥H) := by
  subst hker
  exact ⟨ψ.quotKerEquivRange.toAddEquiv.trans (AddEquiv.addSubgroupCongr hrange)⟩

namespace Diagram

variable (G : Diagram n)

/-- For signs that can serve over `k`, the differential of the associated graded object of the
grid complex is the signed count of rectangles. -/
theorem minusDifferential_eq (S : EmptyRectB n → ℤˣ) (hS : IsSignFunction k S) :
    G.minusDifferential k S = G.gradedDifferential k S := by
  unfold minusDifferential
  exact if_pos hS

/-- For signs that cannot serve over `k`, the differential of the associated graded object of the
grid complex is zero. -/
theorem minusDifferential_eq_zero (S : EmptyRectB n → ℤˣ) (hS : ¬ IsSignFunction k S) :
    G.minusDifferential k S = 0 := by
  unfold minusDifferential
  exact if_neg hS

/-- For signs that cannot serve over `k`, the minus homology module is the whole module of
chains. -/
theorem nonempty_minusHomology_linearEquiv_chains (S : EmptyRectB n → ℤˣ)
    (hS : ¬ IsSignFunction k S) :
    Nonempty (G.minusHomology k S ≃ₗ[MvPolynomial (Fin n) k]
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k)) := by
  unfold minusHomology
  rw [G.minusDifferential_eq_zero k S hS]
  have h2 : (LinearMap.range (0 : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[
      MvPolynomial (Fin n) k] (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k))).comap
      (LinearMap.ker (0 : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[
        MvPolynomial (Fin n) k] (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k))).subtype = ⊥ := by
    rw [LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype]
  exact ⟨(Submodule.quotEquivOfEqBot _ h2).trans
    ((LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans Submodule.topEquiv)⟩

/-- The homology of the signed count of rectangles `G.gradedDifferential k S`, for arbitrary
signs `S`: its kernel modulo the elements of the kernel that lie in its range.  For signs that
can serve over `k` this is the minus homology module `G.minusHomology k S`. -/
noncomputable def gradedHomology (S : EmptyRectB n → ℤˣ) : ModuleCat (MvPolynomial (Fin n) k) :=
  ModuleCat.of (MvPolynomial (Fin n) k) (endHomology (G.gradedDifferential k S))

/-- The classes, in the homology of the signed count of rectangles, of the cycles that are
combinations of generators of bidegree `(d, s)`.  For signs that can serve over `k` this is the
summand `G.minusHomologyPiece k S d s` of the minus homology module. -/
noncomputable def gradedHomologyPiece (S : EmptyRectB n → ℤˣ) (d : ℤ) (s : G.Component → ℚ) :
    AddSubgroup (G.gradedHomology k S) :=
  endHomologyClasses (G.gradedDifferential k S) (G.bigradedPiece k d s).toAddSubgroup

/-- The identification of the two models carries the blocked differential without blocked
columns to the differential of the associated graded grid complex over the polynomial ring. -/
theorem monomialEquiv_blockedBoundary (S : EmptyRectB n → ℤˣ)
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    monomialEquiv n k (G.blockedBoundary k S ∅ v) =
      G.gradedDifferential k S (monomialEquiv n k v) := by
  have h : (monomialEquiv n k).toLinearMap ∘ₗ G.blockedBoundary k S ∅ =
      ((G.gradedDifferential k S).restrictScalars k) ∘ₗ (monomialEquiv n k).toLinearMap := by
    refine Finsupp.lhom_ext fun g a => ?_
    obtain ⟨x, m⟩ := g
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.restrictScalars_apply]
    rw [G.blockedBoundary_single, map_sum, monomialEquiv_single]
    unfold gradedDifferential
    rw [Finsupp.linearCombination_single, Finset.smul_sum]
    have hfilter : Finset.univ.filter (fun r : EmptyRectB n =>
        r.src = ((x, m) : Equiv.Perm (Fin n) × (Fin n → ℕ)).1 ∧
          (∀ i, r.rect.chain (i, G.X i) = 0) ∧
            ∀ i ∈ (∅ : Finset (Fin n)), r.rect.chain (i, G.O i) = 0) =
        Finset.univ.filter (fun r : EmptyRectB n =>
          r.src = x ∧ ∀ i, r.rect.chain (i, G.X i) = 0) := by
      ext r
      simp
    rw [hfilter]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [monomialEquiv_single, Finsupp.smul_single, smul_eq_mul]
    congr 1
    have h1 : ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^
        (r.rect.chain (i, G.O i)).toNat =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (G.rectExponent r.rect)) 1 :=
      prod_X_pow_eq_monomial_fun k (G.rectExponent r.rect)
    have h2 : (((S r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) = MvPolynomial.C (((S r : ℤˣ) : ℤ) : k) :=
      (map_intCast (MvPolynomial.C : k →+* MvPolynomial (Fin n) k) _).symm
    have h3 : (Finsupp.equivFunOnFinite.symm (m + G.rectExponent r.rect) : Fin n →₀ ℕ) =
        Finsupp.equivFunOnFinite.symm m +
          Finsupp.equivFunOnFinite.symm (G.rectExponent r.rect) := by
      ext i
      simp
    rw [h1, h2, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul, mul_one, h3]
  exact LinearMap.congr_fun h v

/-- The identification of the two models matches the spans of the generators of each bidegree. -/
theorem map_monomialEquiv_gradedPiece (d : ℤ) (s : G.Component → ℚ) :
    (G.gradedPiece k ∅ d s).map (monomialEquiv n k).toLinearMap = G.bigradedPiece k d s := by
  unfold gradedPiece bigradedPiece
  rw [Finsupp.supported_eq_span_single, Submodule.map_span]
  congr 1
  ext c
  constructor
  · rintro ⟨_, ⟨g, ⟨-, hg⟩, rfl⟩, rfl⟩
    refine ⟨g.1, Finsupp.equivFunOnFinite.symm g.2, hg, ?_⟩
    exact monomialEquiv_single n k g.1 g.2 1
  · rintro ⟨x, m, hdeg, rfl⟩
    refine ⟨_, ⟨(x, fun i => m i), ⟨by simp, hdeg⟩, rfl⟩, ?_⟩
    have h := monomialEquiv_single n k x (fun i => m i) 1
    rw [show (Finsupp.equivFunOnFinite.symm (fun i => m i) : Fin n →₀ ℕ) = m from
      Finsupp.equivFunOnFinite.symm_apply_apply m] at h
    exact h

/-- An element of the first model has bidegree `(d, s)` exactly when its image in the second
model has. -/
theorem mem_gradedPiece_iff_monomialEquiv_mem (d : ℤ) (s : G.Component → ℚ)
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    v ∈ G.gradedPiece k ∅ d s ↔ monomialEquiv n k v ∈ G.bigradedPiece k d s := by
  rw [← map_monomialEquiv_gradedPiece]
  constructor
  · exact fun h => Submodule.mem_map_of_mem h
  · rintro ⟨v', hv', h⟩
    rwa [← (monomialEquiv n k).injective h]

variable (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n))

/-- The blocked differential lowers the Maslov grading of every generator by one and keeps its
Alexander multi-grading: it maps the span of the generators whose bidegree lies in a set `D`
into the span of the generators whose bidegree, raised by `(1, 0)`, lies in `D`. -/
theorem blockedBoundary_mem_supported_degree (D : Set (ℤ × (G.Component → ℚ)))
    {v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k}
    (hv : v ∈ Finsupp.supported k k
      {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | G.generatorDegree g ∈ D}) :
    G.blockedBoundary k S Z v ∈ Finsupp.supported k k
      {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | G.generatorDegree g + (1, 0) ∈ D} := by
  rw [Finsupp.supported_eq_span_single] at hv
  refine Submodule.span_induction (p := fun v _ => G.blockedBoundary k S Z v ∈ _) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨g, hg, rfl⟩
    rw [blockedBoundary_single]
    refine Submodule.sum_mem _ fun r hr => ?_
    obtain ⟨hsrc, hX, -⟩ := (Finset.mem_filter.1 hr).2
    refine Finsupp.single_mem_supported k _ ?_
    have h : G.generatorDegree (r.tgt, g.2 + G.rectExponent r.rect) + (1, 0) =
        G.generatorDegree g := by
      rw [G.generatorDegree_tgt r hX, hsrc]
      ext <;> simp
    simpa [h] using hg
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ a hx

/-- A boundary of the blocked complex that lies in the bidegree `(d, s)` is the boundary of an
element of bidegree `(d + 1, s)`. -/
theorem exists_mem_gradedPiece_blockedBoundary_eq {d : ℤ} {s : G.Component → ℚ}
    {z w : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k} (hz : z ∈ G.gradedPiece k Z d s)
    (hwZ : w ∈ Finsupp.supported k k
      {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | ∀ i ∈ Z, g.2 i = 0})
    (hw : G.blockedBoundary k S Z w = z) :
    ∃ w' ∈ G.gradedPiece k Z (d + 1) s, G.blockedBoundary k S Z w' = z := by
  classical
  have hsum : w.filter (fun g => G.generatorDegree g = (d + 1, s)) +
      w.filter (fun g => ¬ G.generatorDegree g = (d + 1, s)) = w :=
    Finsupp.filter_add_filter_not w _
  have h1 : w.filter (fun g => G.generatorDegree g = (d + 1, s)) ∈
      G.gradedPiece k Z (d + 1) s := by
    unfold gradedPiece
    rw [Finsupp.mem_supported]
    intro g hg
    rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hg
    exact ⟨(Finsupp.mem_supported k w).1 hwZ (Finset.mem_coe.2 hg.1), hg.2⟩
  have h2 : G.blockedBoundary k S Z (w.filter (fun g => ¬ G.generatorDegree g = (d + 1, s))) ∈
      Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) |
        G.generatorDegree g + (1, 0) ∈ {γ : ℤ × (G.Component → ℚ) | γ ≠ (d + 1, s)}} := by
    refine G.blockedBoundary_mem_supported_degree k S Z _ ?_
    rw [Finsupp.mem_supported]
    intro g hg
    rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hg
    exact hg.2
  have h3 := G.blockedBoundary_mem_gradedPiece k S Z h1
  have h4 : z - G.blockedBoundary k S Z (w.filter (fun g => G.generatorDegree g = (d + 1, s))) =
      G.blockedBoundary k S Z (w.filter (fun g => ¬ G.generatorDegree g = (d + 1, s))) := by
    have h : G.blockedBoundary k S Z w =
        G.blockedBoundary k S Z (w.filter (fun g => G.generatorDegree g = (d + 1, s))) +
          G.blockedBoundary k S Z (w.filter (fun g => ¬ G.generatorDegree g = (d + 1, s))) := by
      rw [← map_add, hsum]
    rw [← hw, h]
    abel
  have h5 : z - G.blockedBoundary k S Z (w.filter (fun g => G.generatorDegree g = (d + 1, s))) ∈
      G.gradedPiece k Z d s := Submodule.sub_mem _ hz h3
  have hdisj : Disjoint
      {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | (∀ i ∈ Z, g.2 i = 0) ∧ G.generatorDegree g = (d, s)}
      {g : Equiv.Perm (Fin n) × (Fin n → ℕ) |
        G.generatorDegree g + (1, 0) ∈ {γ : ℤ × (G.Component → ℚ) | γ ≠ (d + 1, s)}} := by
    rw [Set.disjoint_left]
    rintro g ⟨-, hg⟩ hg'
    apply hg'
    rw [hg]
    ext <;> simp
  have h6 := Submodule.disjoint_def.1 (Finsupp.disjoint_supported_supported (M := k) (R := k) hdisj)
    _ h5 (h4 ▸ h2)
  exact ⟨_, h1, (sub_eq_zero.1 h6).symm⟩

/-- The class, in the minus homology module, of a cycle of the blocked complex without blocked
columns that lies in the bidegree `(d, s)`. -/
noncomputable def toMinusHomology (d : ℤ) (s : G.Component → ℚ) :
    ↥(LinearMap.ker (G.blockedBoundary k S ∅) ⊓ G.gradedPiece k ∅ d s) →ₗ[k]
      endHomology (G.gradedDifferential k S) where
  toFun z := Submodule.Quotient.mk ⟨monomialEquiv n k z.1, by
    rw [LinearMap.mem_ker, ← G.monomialEquiv_blockedBoundary k S, LinearMap.mem_ker.1 z.2.1,
      map_zero]⟩
  map_add' z z' := by
    rw [← Submodule.Quotient.mk_add]
    congr 1
    ext1
    simp
  map_smul' a z := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    congr 1
    ext1
    simp

/-- The class of a cycle under `Grid.Diagram.toMinusHomology`. -/
theorem toMinusHomology_apply (d : ℤ) (s : G.Component → ℚ)
    (z : ↥(LinearMap.ker (G.blockedBoundary k S ∅) ⊓ G.gradedPiece k ∅ d s)) (hz) :
    G.toMinusHomology k S d s z =
      Submodule.Quotient.mk (⟨monomialEquiv n k z.1, hz⟩ :
        ↥(LinearMap.ker (G.gradedDifferential k S))) := rfl

/-- A cycle of bidegree `(d, s)` of the first model is zero in the minus homology module exactly
when it is the boundary of an element of bidegree `(d + 1, s)`. -/
theorem ker_toMinusHomology (d : ℤ) (s : G.Component → ℚ) :
    LinearMap.ker (G.toMinusHomology k S d s) =
      ((G.gradedPiece k ∅ (d + 1) s).map (G.blockedBoundary k S ∅)).comap
        (LinearMap.ker (G.blockedBoundary k S ∅) ⊓ G.gradedPiece k ∅ d s).subtype := by
  ext z
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_map]
  have hz : monomialEquiv n k z.1 ∈ LinearMap.ker (G.gradedDifferential k S) := by
    rw [LinearMap.mem_ker, ← G.monomialEquiv_blockedBoundary k S, LinearMap.mem_ker.1 z.2.1,
      map_zero]
  rw [G.toMinusHomology_apply k S d s z hz, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.subtype_apply, LinearMap.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    have hw : G.blockedBoundary k S ∅ ((monomialEquiv n k).symm y) = z.1 := by
      apply (monomialEquiv n k).injective
      rw [G.monomialEquiv_blockedBoundary k S, LinearEquiv.apply_symm_apply, hy]
    refine G.exists_mem_gradedPiece_blockedBoundary_eq k S ∅ z.2.2 ?_ hw
    rw [Finsupp.mem_supported]
    intro g _
    simp
  · rintro ⟨w, -, hw⟩
    exact ⟨monomialEquiv n k w, by rw [← G.monomialEquiv_blockedBoundary k S, hw]⟩

/-- The classes of the cycles of bidegree `(d, s)` of the first model form the summand of bidegree
`(d, s)` of the minus homology module. -/
theorem range_toMinusHomology (d : ℤ) (s : G.Component → ℚ) :
    (LinearMap.range (G.toMinusHomology k S d s)).toAddSubgroup =
      G.gradedHomologyPiece k S d s := by
  ext h
  unfold gradedHomologyPiece endHomologyClasses
  rw [Submodule.mem_toAddSubgroup, LinearMap.mem_range, AddSubgroup.mem_map]
  constructor
  · rintro ⟨z, rfl⟩
    have hz : monomialEquiv n k z.1 ∈ LinearMap.ker (G.gradedDifferential k S) := by
      rw [LinearMap.mem_ker, ← G.monomialEquiv_blockedBoundary k S, LinearMap.mem_ker.1 z.2.1,
        map_zero]
    refine ⟨⟨monomialEquiv n k z.1, hz⟩, ?_, rfl⟩
    rw [AddSubgroup.mem_comap]
    exact (G.mem_gradedPiece_iff_monomialEquiv_mem k d s z.1).1 z.2.2
  · rintro ⟨c, hc, rfl⟩
    rw [AddSubgroup.mem_comap] at hc
    have hc' : monomialEquiv n k ((monomialEquiv n k).symm c.1) ∈ G.bigradedPiece k d s := by
      rw [LinearEquiv.apply_symm_apply]
      exact hc
    have hker : (monomialEquiv n k).symm c.1 ∈ LinearMap.ker (G.blockedBoundary k S ∅) := by
      rw [LinearMap.mem_ker]
      apply (monomialEquiv n k).injective
      rw [G.monomialEquiv_blockedBoundary k S, LinearEquiv.apply_symm_apply, map_zero]
      exact LinearMap.mem_ker.1 c.2
    refine ⟨⟨(monomialEquiv n k).symm c.1,
      hker, (G.mem_gradedPiece_iff_monomialEquiv_mem k d s _).2 hc'⟩, ?_⟩
    have hz : monomialEquiv n k ((monomialEquiv n k).symm c.1) ∈
        LinearMap.ker (G.gradedDifferential k S) := by
      rw [LinearEquiv.apply_symm_apply]
      exact c.2
    have hmk : (⟨monomialEquiv n k ((monomialEquiv n k).symm c.1), hz⟩ :
        ↥(LinearMap.ker (G.gradedDifferential k S))) = c :=
      Subtype.ext (LinearEquiv.apply_symm_apply _ _)
    exact congrArg Submodule.Quotient.mk hmk

/-- The summand of bidegree `(d, s)` of the minus homology module is the homology in bidegree
`(d, s)` of the blocked complex without blocked columns: the two descriptions of `HL⁻_d(G, s)`
agree. -/
theorem nonempty_blockedHomology_empty_addEquiv_gradedHomologyPiece (d : ℤ)
    (s : G.Component → ℚ) :
    Nonempty (G.blockedHomology k S ∅ d s ≃+ ↥(G.gradedHomologyPiece k S d s)) := by
  exact nonempty_quotient_addEquiv_of_ker_of_range
    (W := endHomology (G.gradedDifferential k S)) (G.toMinusHomology k S d s) _ _
    (G.ker_toMinusHomology k S d s) (G.range_toMinusHomology k S d s)

end Diagram

end Grid

namespace Grid
/-- If a scalar maps a subgroup `P` into a subgroup `P'`, it maps the homology classes of the
cycles in `P` to homology classes of cycles in `P'`. -/
theorem smul_mem_endHomologyClasses {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (d : V →ₗ[R] V) (P P' : AddSubgroup V) (r : R) (hr : ∀ v ∈ P, r • v ∈ P')
    {h : endHomology d} (hh : h ∈ endHomologyClasses d P) : r • h ∈ endHomologyClasses d P' := by
  unfold endHomologyClasses at hh ⊢
  rw [AddSubgroup.mem_map] at hh ⊢
  obtain ⟨c, hc, rfl⟩ := hh
  rw [AddSubgroup.mem_comap] at hc
  exact ⟨r • c, by rw [AddSubgroup.mem_comap]; exact hr _ hc, map_smul (Submodule.mkQ _) r c⟩

namespace Diagram

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)

/-- Multiplication by the variable of the column `i` maps the generators of bidegree `(d, s)` to
generators of bidegree `(d - 2, s - e)`, with `e` the basis vector of the component of `i`. -/
theorem X_smul_mem_bigradedPiece (i : Fin n) {d : ℤ} {s : G.Component → ℚ}
    {v : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k} (hv : v ∈ G.bigradedPiece k d s) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) • v ∈
      G.bigradedPiece k (d - 2) (s - Pi.single (G.comp i) 1) := by
  unfold bigradedPiece at hv ⊢
  refine Submodule.span_induction
    (p := fun v _ => (MvPolynomial.X i : MvPolynomial (Fin n) k) • v ∈ _) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨x, m, hdeg, rfl⟩
    refine Submodule.subset_span ⟨x, m + Finsupp.single i 1, ?_, ?_⟩
    · have h := G.generatorDegree_add_single i (x, fun j => m j)
      rw [hdeg] at h
      have hfun : (fun j => (m + Finsupp.single i 1 : Fin n →₀ ℕ) j) =
          (fun j => m j) + Pi.single i 1 := by
        ext j
        simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
      rw [hfun, h]
      ext <;> simp [sub_eq_add_neg]
    · rw [Finsupp.smul_single, smul_eq_mul, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one,
        add_comm]
  · simp
  · intro x y _ _ hx hy
    rw [smul_add]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [smul_comm]
    exact Submodule.smul_mem _ a hx

/-- The variable of the column `i` maps the summand of bidegree `(d, s)` of the minus homology
module into the summand of bidegree `(d - 2, s - e)`, with `e` the basis vector of the component
of `i`. -/
theorem X_smul_mem_minusHomologyPiece (i : Fin n) {d : ℤ} {s : G.Component → ℚ}
    {h : G.minusHomology k S} (hh : h ∈ G.minusHomologyPiece k S d s) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) • h ∈
      G.minusHomologyPiece k S (d - 2) (s - Pi.single (G.comp i) 1) :=
  smul_mem_endHomologyClasses (G.minusDifferential k S) _ _ _
    (fun _ hv => G.X_smul_mem_bigradedPiece k i hv) hh

end Diagram
end Grid

namespace Grid

/-- The class of a cycle lying in the subgroup `P` belongs to the subgroup of the homology
formed by the classes of the cycles in `P`. -/
theorem mk_mem_endHomologyClasses {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (d : V →ₗ[R] V) (P : AddSubgroup V) (z : ↥(LinearMap.ker d)) (hz : z.1 ∈ P) :
    (Submodule.Quotient.mk z : endHomology d) ∈ endHomologyClasses d P :=
  AddSubgroup.mem_map.2 ⟨z, AddSubgroup.mem_comap.2 hz, rfl⟩

/-- The classes of the cycles in the zero subgroup form the zero subgroup. -/
theorem endHomologyClasses_bot {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (d : V →ₗ[R] V) : endHomologyClasses d ⊥ = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨z, hz, rfl⟩
  have hz' : (z : V) ∈ (⊥ : AddSubgroup V) := hz
  have hz0 : z = 0 := Subtype.ext (AddSubgroup.mem_bot.1 hz')
  rw [hz0, map_zero]
  exact AddSubgroup.mem_bot.2 rfl

/-- **The homology of a graded complex is graded.**  Let the module `V` be the internal direct sum
of subgroups `P g`, and let the endomorphism `D` map each `P g` into `P (σ g)`, for an injective
map `σ` of the index set.  Then the homology of `D` is the internal direct sum of the subgroups
formed by the classes of the cycles in the `P g`. -/
theorem isInternal_endHomologyClasses {R V Γ : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [DecidableEq Γ] (D : V →ₗ[R] V) (P : Γ → AddSubgroup V) (σ : Γ → Γ)
    (hσ : Function.Injective σ) (hP : DirectSum.IsInternal P)
    (hD : ∀ g, ∀ c ∈ P g, D c ∈ P (σ g)) :
    DirectSum.IsInternal fun g => endHomologyClasses D (P g) := by
  classical
  let e : (DirectSum Γ fun g => ↥(P g)) ≃+ V :=
    AddEquiv.ofBijective (DirectSum.coeAddMonoidHom P) hP
  have he : ∀ x, e x = DirectSum.coeAddMonoidHom P x := fun x => rfl
  let π : Γ → V → V := fun g v => ((e.symm v) g : V)
  have hπadd : ∀ g v w, π g (v + w) = π g v + π g w := by
    intro g v w
    change ((e.symm (v + w)) g : V) = _
    rw [map_add, DirectSum.add_apply]
    rfl
  have hπzero : ∀ g, π g 0 = 0 := by
    intro g
    change ((e.symm 0) g : V) = 0
    rw [map_zero]
    rfl
  have hπsum : ∀ g (s : Finset Γ) (f : Γ → V), π g (∑ h ∈ s, f h) = ∑ h ∈ s, π g (f h) := by
    intro g s f
    induction s using Finset.induction_on with
    | empty => simp [hπzero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hπadd, ih]
  have hmem : ∀ g v, π g v ∈ P g := fun g v => ((e.symm v) g).2
  have hof : ∀ g (v : V) (hv : v ∈ P g),
      e.symm v = DirectSum.of (fun g => P g) g ⟨v, hv⟩ := by
    intro g v hv
    rw [AddEquiv.symm_apply_eq, he, DirectSum.coeAddMonoidHom_of]
  have hsame : ∀ g, ∀ v ∈ P g, π g v = v := by
    intro g v hv
    change ((e.symm v) g : V) = v
    rw [hof g v hv, DirectSum.of_eq_same]
  have hne : ∀ g h, g ≠ h → ∀ v ∈ P g, π h v = 0 := by
    intro g h hgh v hv
    change ((e.symm v) h : V) = 0
    rw [hof g v hv, DirectSum.of_eq_of_ne _ _ _ hgh.symm]
    rfl
  have hsum : ∀ v, ∑ g ∈ (e.symm v).support, π g v = v := by
    intro v
    have h2 := congrArg e (DirectSum.sum_support_of (e.symm v))
    rw [map_sum, AddEquiv.apply_symm_apply] at h2
    calc ∑ g ∈ (e.symm v).support, π g v
        = ∑ g ∈ (e.symm v).support, e (DirectSum.of (fun g => P g) g ((e.symm v) g)) :=
          Finset.sum_congr rfl fun g _ => by rw [he, DirectSum.coeAddMonoidHom_of]
      _ = v := h2
  have hDπ : ∀ g' v, π g' (D v) = ∑ h ∈ (e.symm v).support, π g' (D (π h v)) := by
    intro g' v
    have h1 : D v = ∑ h ∈ (e.symm v).support, D (π h v) := by
      rw [← map_sum, hsum v]
    rw [h1, hπsum]
  have hDπ1 : ∀ g v, π (σ g) (D v) = D (π g v) := by
    intro g v
    rw [hDπ]
    by_cases hg : g ∈ (e.symm v).support
    · rw [Finset.sum_eq_single_of_mem g hg fun h _ hhg =>
        hne (σ h) (σ g) (fun heq => hhg (hσ heq)) _ (hD h _ (hmem h v))]
      exact hsame (σ g) _ (hD g _ (hmem g v))
    · have h0 : π g v = 0 := by
        change ((e.symm v) g : V) = 0
        rw [DFinsupp.notMem_support_iff.1 hg]
        rfl
      rw [h0, map_zero]
      exact Finset.sum_eq_zero fun h hh =>
        hne (σ h) (σ g) (fun heq => hg (hσ heq ▸ hh)) _ (hD h _ (hmem h v))
  have hDπ0 : ∀ g', (∀ g, σ g ≠ g') → ∀ v, π g' (D v) = 0 := by
    intro g' hg' v
    rw [hDπ]
    exact Finset.sum_eq_zero fun h _ => hne (σ h) g' (hg' h) _ (hD h _ (hmem h v))
  have hrange : ∀ g' v, π g' (D v) ∈ LinearMap.range D := by
    intro g' v
    by_cases h : ∃ g, σ g = g'
    · obtain ⟨g, rfl⟩ := h
      rw [hDπ1]
      exact ⟨_, rfl⟩
    · rw [hDπ0 g' (fun g hg => h ⟨g, hg⟩)]
      exact zero_mem _
  have hker : ∀ g z, z ∈ LinearMap.ker D → π g z ∈ LinearMap.ker D := by
    intro g z hz
    rw [LinearMap.mem_ker, ← hDπ1, LinearMap.mem_ker.1 hz, hπzero]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    have hrep : ∀ g, ∃ z : ↥(LinearMap.ker D), (z : V) ∈ P g ∧
        (Submodule.mkQ ((LinearMap.range D).comap (LinearMap.ker D).subtype) z : endHomology D) =
          (y g : endHomology D) := by
      intro g
      obtain ⟨z, hz, hzy⟩ := AddSubgroup.mem_map.1 (y g).2
      exact ⟨z, AddSubgroup.mem_comap.1 hz, hzy⟩
    choose z hzP hzy using hrep
    have hy' : Submodule.mkQ ((LinearMap.range D).comap (LinearMap.ker D).subtype)
        (∑ g ∈ y.support, z g) = 0 := by
      rw [map_sum, ← hy, DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
      exact Finset.sum_congr rfl fun g _ => hzy g
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hy'
    obtain ⟨w, hw⟩ := hy'
    have hw' : D w = ∑ g ∈ y.support, (z g : V) := by
      rw [hw]
      simp
    ext g₀
    by_cases hg₀ : g₀ ∈ y.support
    · have h1 : π g₀ (D w) = (z g₀ : V) := by
        rw [hw', hπsum, Finset.sum_eq_single_of_mem g₀ hg₀ fun h _ hhg =>
          hne h g₀ hhg _ (hzP h)]
        exact hsame g₀ _ (hzP g₀)
      have h2 : (z g₀ : V) ∈ LinearMap.range D := h1 ▸ hrange g₀ w
      have h3 : (y g₀ : endHomology D) = 0 := by
        rw [← hzy g₀, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        exact h2
      rw [h3]
      rfl
    · rw [DFinsupp.notMem_support_iff.1 hg₀]
      rfl
  · intro ξ
    induction ξ using Submodule.Quotient.induction_on with
    | _ z =>
      obtain ⟨z, hz⟩ := z
      refine ⟨∑ g ∈ (e.symm z).support, DirectSum.of (fun g => endHomologyClasses D (P g)) g
        ⟨Submodule.Quotient.mk ⟨π g z, hker g z hz⟩,
          mk_mem_endHomologyClasses D (P g) ⟨π g z, hker g z hz⟩ (hmem g z)⟩, ?_⟩
      rw [map_sum]
      simp only [DirectSum.coeAddMonoidHom_of]
      change ∑ g ∈ (e.symm z).support,
          Submodule.mkQ ((LinearMap.range D).comap (LinearMap.ker D).subtype)
            (⟨π g z, hker g z hz⟩ : ↥(LinearMap.ker D)) =
        Submodule.mkQ ((LinearMap.range D).comap (LinearMap.ker D).subtype) ⟨z, hz⟩
      rw [← map_sum]
      congr 1
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact hsum z

namespace Diagram

section UnknotTwo

variable (k : Type*) [CommRing k] (S : EmptyRectB 2 → ℤˣ)

/-- The differential of the associated graded grid complex of `Grid.Diagram.unknotTwo`, with the
signs `S` of the two rectangles leaving the identity state, the cells of the two `O`s: a chain
`c` is sent to `c(1) · (S(r₀) U_0 + S(r₁) U_1)` times the transposition. -/
theorem unknotTwo_gradedDifferential_eq (h01 : (0 : Fin 2) ≠ 1) (h10 : (1 : Fin 2) ≠ 0)
    (he01 : EmptyAt (1 : Equiv.Perm (Fin 2)) 0 1) (he10 : EmptyAt (1 : Equiv.Perm (Fin 2)) 1 0)
    (c : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) k) :
    unknotTwo.gradedDifferential k S c =
      Finsupp.single (Equiv.swap 0 1)
        (c 1 * ((((S (EmptyRectB.ofCols 1 0 1 h01 he01) : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) *
            MvPolynomial.X 0 +
          (((S (EmptyRectB.ofCols 1 1 0 h10 he10) : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) *
            MvPolynomial.X 1)) := by
  rw [← colSign_ofCols (MvPolynomial (Fin 2) k) S 1 0 1 h01 he01,
    ← colSign_ofCols (MvPolynomial (Fin 2) k) S 1 1 0 h10 he10]
  exact linearMap_perm_fin_two_apply (unknotTwo.gradedDifferential k S) _
    (unknotTwo_linearCombination_poly_one k S) (unknotTwo_linearCombination_poly_swap k S) c

/-- The differential of the associated graded grid complex of `Grid.Diagram.unknotTwo`: there are
signs `ε₀`, `ε₁`, the values of `S` on the two rectangles leaving the identity state, such that
every chain `c` is sent to `c(1) · (ε₀ U_0 + ε₁ U_1)` times the transposition. -/
theorem unknotTwo_exists_gradedDifferential_eq :
    ∃ ε₀ ε₁ : ℤˣ, ∀ c : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) k,
      unknotTwo.gradedDifferential k S c =
        Finsupp.single (Equiv.swap 0 1)
          (c 1 * ((((ε₀ : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) * MvPolynomial.X 0 +
            (((ε₁ : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) * MvPolynomial.X 1)) := by
  have he : ∀ a b : Fin 2, a ≠ b → EmptyAt (1 : Equiv.Perm (Fin 2)) a b := by
    unfold EmptyAt
    decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  exact ⟨S (EmptyRectB.ofCols 1 0 1 h01 (he 0 1 h01)), S (EmptyRectB.ofCols 1 1 0 h10 (he 1 0 h10)),
    unknotTwo_gradedDifferential_eq k S h01 h10 (he 0 1 h01) (he 1 0 h10)⟩

/-- In the associated graded grid complex of `Grid.Diagram.unknotTwo` over a non-zero ring, no
power of the variable `U_0` times the transposition is a boundary. -/
theorem unknotTwo_gradedDifferential_ne_single_swap_pow [Nontrivial k] (j : ℕ)
    (c : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) k) :
    unknotTwo.gradedDifferential k S c ≠
      Finsupp.single (Equiv.swap 0 1) ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ j) := by
  obtain ⟨ε₀, ε₁, h⟩ := unknotTwo_exists_gradedDifferential_eq k S
  intro hc
  rw [h c] at hc
  have h1 := Finsupp.single_injective _ hc
  have hsq : (((ε₁ : ℤˣ) : ℤ) : k) * (((ε₁ : ℤˣ) : ℤ) : k) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have h2 := congrArg (MvPolynomial.eval
    (fun i : Fin 2 =>
      if i = 0 then (1 : k) else -((((ε₀ : ℤˣ) : ℤ) : k) * (((ε₁ : ℤˣ) : ℤ) : k)))) h1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [map_mul, map_add, map_pow, map_intCast, MvPolynomial.eval_X, if_true, if_neg h10,
    one_pow, mul_one] at h2
  have h3 : (((ε₀ : ℤˣ) : ℤ) : k) + (((ε₁ : ℤˣ) : ℤ) : k) *
      -((((ε₀ : ℤˣ) : ℤ) : k) * (((ε₁ : ℤˣ) : ℤ) : k)) = 0 := by
    linear_combination (-(((ε₀ : ℤˣ) : ℤ) : k)) * hsq
  rw [h3, mul_zero] at h2
  exact zero_ne_one h2

/-- Over a domain, if the differential of the associated graded grid complex of
`Grid.Diagram.unknotTwo` sends every chain `c` to `c(1) · f` times the transposition, for a
non-zero polynomial `f`, then its homology is the quotient of the polynomial ring by `f`. -/
theorem unknotTwo_gradedHomology_linearEquiv_of_differential [IsDomain k]
    (f : MvPolynomial (Fin 2) k) (hf0 : f ≠ 0)
    (h : ∀ c : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) k,
      unknotTwo.gradedDifferential k S c = Finsupp.single (Equiv.swap 0 1) (c 1 * f)) :
    Nonempty (unknotTwo.gradedHomology k S ≃ₗ[MvPolynomial (Fin 2) k]
      (MvPolynomial (Fin 2) k ⧸ Ideal.span {f})) := by
  have hcycle : ∀ p : MvPolynomial (Fin 2) k,
      Finsupp.single (Equiv.swap 0 1) p ∈ LinearMap.ker (unknotTwo.gradedDifferential k S) := by
    intro p
    have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
    rw [LinearMap.mem_ker, h, Finsupp.single_eq_of_ne hne.symm, zero_mul, Finsupp.single_zero]
  let ψ : MvPolynomial (Fin 2) k →ₗ[MvPolynomial (Fin 2) k]
      endHomology (unknotTwo.gradedDifferential k S) :=
    (Submodule.mkQ _).comp
      ((Finsupp.lsingle (Equiv.swap 0 1)).codRestrict
        (LinearMap.ker (unknotTwo.gradedDifferential k S)) hcycle)
  have hψ : ∀ p, ψ p = Submodule.Quotient.mk
      (⟨Finsupp.single (Equiv.swap 0 1) p, hcycle p⟩ :
        ↥(LinearMap.ker (unknotTwo.gradedDifferential k S))) := fun p => rfl
  have hsurj : Function.Surjective ψ := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | _ z =>
      obtain ⟨c, hc⟩ := z
      have hc' := hc
      rw [LinearMap.mem_ker, h, Finsupp.single_eq_zero] at hc'
      have hc1 : c 1 = 0 := (mul_eq_zero.1 hc').resolve_right hf0
      refine ⟨c (Equiv.swap 0 1), ?_⟩
      rw [hψ]
      congr 1
      apply Subtype.ext
      ext x
      rcases perm_fin_two x with rfl | rfl
      · have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
        rw [Finsupp.single_eq_of_ne hne.symm, hc1]
      · rw [Finsupp.single_eq_same]
  have hker : LinearMap.ker ψ = Ideal.span {f} := by
    ext p
    rw [LinearMap.mem_ker, hψ, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.subtype_apply, LinearMap.mem_range, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨c, hc⟩
      rw [h] at hc
      exact ⟨c 1, Finsupp.single_injective _ hc⟩
    · rintro ⟨a, ha⟩
      refine ⟨Finsupp.single 1 a, ?_⟩
      rw [h, Finsupp.single_eq_same, ha]
  exact ⟨((Submodule.quotEquivOfEq _ _ hker).symm.trans
    (ψ.quotKerEquivOfSurjective hsurj)).symm⟩

/-- **The minus grid homology of the unknot.**  Over a domain `k`, the minus homology module of
`Grid.Diagram.unknotTwo` is the quotient of the polynomial ring in `U_0`, `U_1` by a linear form
`ε₀ U_0 + ε₁ U_1` with signs `ε₀`, `ε₁`: a polynomial ring in one variable, on which `U_0` and
`U_1` act in the same way up to sign. -/
theorem unknotTwo_exists_gradedHomology_linearEquiv [IsDomain k] :
    ∃ ε₀ ε₁ : ℤˣ, Nonempty (unknotTwo.gradedHomology k S ≃ₗ[MvPolynomial (Fin 2) k]
      (MvPolynomial (Fin 2) k ⧸ Ideal.span
        {(((ε₀ : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) * MvPolynomial.X 0 +
          (((ε₁ : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) * MvPolynomial.X 1})) := by
  obtain ⟨ε₀, ε₁, h⟩ := unknotTwo_exists_gradedDifferential_eq k S
  refine ⟨ε₀, ε₁, ?_⟩
  set f : MvPolynomial (Fin 2) k := (((ε₀ : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) * MvPolynomial.X 0 +
    (((ε₁ : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) * MvPolynomial.X 1 with hf
  have hf0 : f ≠ 0 := by
    intro h0
    have hsq : (((ε₀ : ℤˣ) : ℤ) : k) * (((ε₀ : ℤˣ) : ℤ) : k) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    have h2 := congrArg (MvPolynomial.eval
      (fun i : Fin 2 => if i = 0 then (((ε₀ : ℤˣ) : ℤ) : k) else 0)) h0
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [hf, map_mul, map_add, map_intCast, MvPolynomial.eval_X, if_true, if_neg h10,
      mul_zero, add_zero, map_zero] at h2
    rw [hsq] at h2
    exact one_ne_zero h2
  exact unknotTwo_gradedHomology_linearEquiv_of_differential k S f hf0 h

/-- Over a non-zero ring, the summand of bidegree `(0, 0)` of the minus homology module of
`Grid.Diagram.unknotTwo` is not zero: it contains the class of the transposition. -/
theorem unknotTwo_gradedHomologyPiece_ne_bot [Nontrivial k] :
    unknotTwo.gradedHomologyPiece k S 0 (fun _ => 0) ≠ ⊥ := by
  intro hbot
  have hbot' : endHomologyClasses (unknotTwo.gradedDifferential k S)
      (unknotTwo.bigradedPiece k 0 fun _ => 0).toAddSubgroup = ⊥ := hbot
  obtain ⟨ε₀, ε₁, h⟩ := unknotTwo_exists_gradedDifferential_eq k S
  have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
  have hcycle : (Finsupp.single (Equiv.swap 0 1) 1 : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) k) ∈
      LinearMap.ker (unknotTwo.gradedDifferential k S) := by
    rw [LinearMap.mem_ker, h, Finsupp.single_eq_of_ne hne.symm, zero_mul, Finsupp.single_zero]
  have hdeg : unknotTwo.generatorDegree (Equiv.swap 0 1, fun i => (0 : Fin 2 →₀ ℕ) i) =
      (0, fun _ => 0) := by
    have h0 := unknotTwo.generatorDegree_zero (Equiv.swap 0 1)
    rw [unknotTwo_maslov_swap] at h0
    rw [show (fun i => (0 : Fin 2 →₀ ℕ) i) = (0 : Fin 2 → ℕ) from rfl, h0]
    exact Prod.ext rfl (funext fun c => unknotTwo_alexander_swap c)
  have hmem := mk_mem_endHomologyClasses (unknotTwo.gradedDifferential k S)
    (unknotTwo.bigradedPiece k 0 fun _ => 0).toAddSubgroup
    ⟨Finsupp.single (Equiv.swap 0 1) 1, hcycle⟩
    (Submodule.subset_span ⟨Equiv.swap 0 1, 0, hdeg, by simp⟩)
  rw [hbot', AddSubgroup.mem_bot, Submodule.Quotient.mk_eq_zero] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact unknotTwo_gradedDifferential_ne_single_swap_pow k S 0 c (by rw [pow_zero]; exact hc)

end UnknotTwo

section Piece

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)

/-- If no generator `U^m x` has bidegree `(d, s)`, then for every endomorphism `D` of the free
module on the grid states over the polynomial ring, the classes in the homology of `D` of the
cycles that are combinations of generators of bidegree `(d, s)` form the zero subgroup. -/
theorem endHomologyClasses_bigradedPiece_eq_bot
    (D : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k)) (d : ℤ) (s : G.Component → ℚ)
    (h : ∀ (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ), G.generatorDegree (x, m) ≠ (d, s)) :
    endHomologyClasses D (G.bigradedPiece k d s).toAddSubgroup = ⊥ := by
  have hbot : G.bigradedPiece k d s = ⊥ := by
    unfold bigradedPiece
    rw [Submodule.span_eq_bot]
    rintro _ ⟨x, m, hm, -⟩
    exact absurd hm (h x _)
  rw [hbot, Submodule.bot_toAddSubgroup]
  exact endHomologyClasses_bot _

/-- If no generator `U^m x` has bidegree `(d, s)`, the summand of bidegree `(d, s)` of the minus
homology module is zero. -/
theorem minusHomologyPiece_eq_bot_of_forall_ne (d : ℤ) (s : G.Component → ℚ)
    (h : ∀ (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ), G.generatorDegree (x, m) ≠ (d, s)) :
    G.minusHomologyPiece k S d s = ⊥ :=
  G.endHomologyClasses_bigradedPiece_eq_bot k (G.minusDifferential k S) d s h

/-- For signs that can serve over `k`, the summand of bidegree `(d, s)` of the minus homology
module is the grid homology in bidegree `(d, s)` with no variable set to zero: the two
descriptions of `HL⁻_d(G, s)` agree. -/
theorem nonempty_gridHomology_empty_addEquiv_minusHomologyPiece (hS : IsSignFunction k S) (d : ℤ)
    (s : G.Component → ℚ) :
    Nonempty (G.gridHomology k S ∅ d s ≃+ ↥(G.minusHomologyPiece k S d s)) := by
  unfold minusHomologyPiece minusHomology
  rw [G.minusDifferential_eq k S hS, G.gridHomology_eq k S ∅ hS]
  exact G.nonempty_blockedHomology_empty_addEquiv_gradedHomologyPiece k S d s

end Piece

section UnknotTwoMinus

variable (k : Type*) [CommRing k] (S : EmptyRectB 2 → ℤˣ)

/-- The minus homology module of `Grid.Diagram.unknotTwo`, for signs that can serve over a domain
`k`: the quotient of the polynomial ring in two variables by a linear form `ε₀ U_0 + ε₁ U_1` with
signs `ε₀`, `ε₁`. -/
theorem unknotTwo_exists_minusHomology_linearEquiv [IsDomain k] (hS : IsSignFunction k S) :
    ∃ ε₀ ε₁ : ℤˣ, Nonempty (unknotTwo.minusHomology k S ≃ₗ[MvPolynomial (Fin 2) k]
      (MvPolynomial (Fin 2) k ⧸ Ideal.span {(((ε₀ : ℤ) : MvPolynomial (Fin 2) k) *
        MvPolynomial.X 0 + ((ε₁ : ℤ) : MvPolynomial (Fin 2) k) * MvPolynomial.X 1)})) := by
  unfold minusHomology
  rw [unknotTwo.minusDifferential_eq k S hS]
  exact unknotTwo_exists_gradedHomology_linearEquiv k S

/-- The summand of bidegree `(0, 0)` of the minus homology module of `Grid.Diagram.unknotTwo` is
not zero, for signs that can serve over a non-zero ring `k`. -/
theorem unknotTwo_minusHomologyPiece_ne_bot [Nontrivial k] (hS : IsSignFunction k S) :
    unknotTwo.minusHomologyPiece k S 0 (fun _ => 0) ≠ ⊥ := by
  unfold minusHomologyPiece minusHomology
  rw [unknotTwo.minusDifferential_eq k S hS]
  exact unknotTwo_gradedHomologyPiece_ne_bot k S

end UnknotTwoMinus

section UnknotTwoSign

/-- On the toroidal grid of size two, a sign assignment takes opposite values on the two
rectangles that leave the identity state: each of them forms a horizontal annulus with one
rectangle leaving the transposition and a vertical annulus with the other. -/
theorem sign_ofCols_one_fin_two (S : SignAssignment 2) (h01 : (0 : Fin 2) ≠ 1)
    (h10 : (1 : Fin 2) ≠ 0) (he01 : EmptyAt (1 : Equiv.Perm (Fin 2)) 0 1)
    (he10 : EmptyAt (1 : Equiv.Perm (Fin 2)) 1 0) :
    S.sign (EmptyRectB.ofCols 1 1 0 h10 he10) = -S.sign (EmptyRectB.ofCols 1 0 1 h01 he01) := by
  have hs10 : EmptyAt (Equiv.swap (0 : Fin 2) 1) 1 0 := by
    unfold EmptyAt
    decide
  have h1 := S.horiz (EmptyRectB.ofCols 1 0 1 h01 he01)
    (EmptyRectB.ofCols (Equiv.swap 0 1) 1 0 h10 hs10) (one_mul _)
    ⟨0, 1, h01, by
      funext p
      obtain ⟨i, j⟩ := p
      fin_cases i <;> fin_cases j <;>
        simp [juxt, hAnnulus, RectB.chain, EmptyRectB.ofCols, InArc]⟩
  have h2 := S.vert (EmptyRectB.ofCols (Equiv.swap 0 1) 1 0 h10 hs10)
    (EmptyRectB.ofCols 1 1 0 h10 he10)
    (show Equiv.swap (0 : Fin 2) 1 * Equiv.swap 1 0 = 1 by decide)
    ⟨1, 0, h10, by
      funext p
      obtain ⟨i, j⟩ := p
      fin_cases i <;> fin_cases j <;>
        simp [juxt, vAnnulus, RectB.chain, EmptyRectB.ofCols, InArc]⟩
  rcases Int.units_eq_one_or (S.sign (EmptyRectB.ofCols 1 0 1 h01 he01)) with ha | ha <;>
    rcases Int.units_eq_one_or (S.sign (EmptyRectB.ofCols (Equiv.swap 0 1) 1 0 h10 hs10))
      with hd | hd <;>
    rcases Int.units_eq_one_or (S.sign (EmptyRectB.ofCols 1 1 0 h10 he10)) with hb | hb <;>
    rw [ha, hd] at h1 <;> rw [hd, hb] at h2 <;> rw [ha, hb] <;> revert h1 h2 <;> decide

variable (k : Type*) [CommRing k]

/-- For a sign assignment, the differential of the associated graded grid complex of
`Grid.Diagram.unknotTwo` sends a chain `c` to `± c(1) · (U_0 - U_1)` times the transposition:
the two rectangles leaving the identity state have opposite signs. -/
theorem unknotTwo_exists_gradedDifferential_eq_of_signAssignment (S : SignAssignment 2) :
    ∃ ε : ℤˣ, ∀ c : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) k,
      unknotTwo.gradedDifferential k S.sign c =
        Finsupp.single (Equiv.swap 0 1)
          (c 1 * ((((ε : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) *
            (MvPolynomial.X 0 - MvPolynomial.X 1))) := by
  have he : ∀ a b : Fin 2, a ≠ b → EmptyAt (1 : Equiv.Perm (Fin 2)) a b := by
    unfold EmptyAt
    decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨S.sign (EmptyRectB.ofCols 1 0 1 h01 (he 0 1 h01)), fun c => ?_⟩
  rw [unknotTwo_gradedDifferential_eq k S.sign h01 h10 (he 0 1 h01) (he 1 0 h10) c,
    sign_ofCols_one_fin_two S h01 h10 (he 0 1 h01) (he 1 0 h10)]
  congr 2
  push_cast
  ring

/-- **The minus grid homology of the unknot, for a sign assignment.**  Over a domain `k`, the
minus homology module of `Grid.Diagram.unknotTwo` is the quotient of the polynomial ring in
`U_0`, `U_1` by `U_0 - U_1`: a polynomial ring in one variable, on which both variables act in
the same way. -/
theorem unknotTwo_minusHomology_linearEquiv_of_signAssignment [IsDomain k]
    (S : SignAssignment 2) :
    Nonempty (unknotTwo.minusHomology k S.sign ≃ₗ[MvPolynomial (Fin 2) k]
      (MvPolynomial (Fin 2) k ⧸ Ideal.span
        {(MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) k)})) := by
  obtain ⟨ε, h⟩ := unknotTwo_exists_gradedDifferential_eq_of_signAssignment k S
  have hunit : IsUnit (((ε : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) := by
    simpa using ε.isUnit.map (Int.castRingHom (MvPolynomial (Fin 2) k))
  have hsub : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ≠ 0 := by
    intro h0
    have h1 := MvPolynomial.X_injective (sub_eq_zero.1 h0)
    exact absurd h1 (by decide)
  obtain ⟨e⟩ := unknotTwo_gradedHomology_linearEquiv_of_differential k S.sign _
    (mul_ne_zero hunit.ne_zero hsub) h
  rw [Ideal.span_singleton_mul_left_unit hunit] at e
  unfold minusHomology
  rw [unknotTwo.minusDifferential_eq k S.sign (S.isSignFunction k)]
  exact ⟨e⟩

end UnknotTwoSign

section AssociatedGraded

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)

/-- The generator reached from `U^m · x` through an empty rectangle from `x` that contains the
`X` of the column `i` lies one level lower in the Alexander filtration, in the direction of the
component of that column. -/
theorem single_tgt_mem_alexanderFiltration_sub (r : EmptyRectB n) (m : Fin n →₀ ℕ)
    {s : G.Component → ℚ}
    (hm : ∀ comp, G.alexander r.src comp - ∑ i ∈ G.columns comp, (m i : ℚ) ≤ s comp)
    (i : Fin n) (hi : r.rect.chain (i, G.X i) ≠ 0) :
    Finsupp.single r.tgt (MvPolynomial.monomial (m + G.oExponent r.rect) (1 : k)) ∈
      G.alexanderFiltration k (s - Pi.single (G.comp i) 1) := by
  refine Submodule.subset_span ⟨r.tgt, m + G.oExponent r.rect, fun comp => ?_, rfl⟩
  have h := G.alexander_src_sub_tgt r comp
  have h0 : ∀ j, (0 : ℤ) ≤ r.rect.chain (j, G.X j) := fun j => by
    unfold RectB.chain
    split_ifs <;> norm_num
  have hi1 : (1 : ℤ) ≤ r.rect.chain (i, G.X i) := by
    unfold RectB.chain at hi ⊢
    split_ifs at hi ⊢ <;> simp_all
  have hX : (Pi.single (G.comp i) (1 : ℚ) : G.Component → ℚ) comp ≤
      ((∑ j ∈ G.columns comp, r.rect.chain (j, G.X j) : ℤ) : ℚ) := by
    rw [Pi.single_apply]
    split_ifs with hc
    · have hmem : i ∈ G.columns comp := G.mem_columns.2 hc.symm
      exact_mod_cast hi1.trans (Finset.single_le_sum (fun j _ => h0 j) hmem)
    · exact_mod_cast Finset.sum_nonneg fun j _ => h0 j
  have h1 : ∑ j ∈ G.columns comp, ((m + G.oExponent r.rect) j : ℚ) =
      ∑ j ∈ G.columns comp, (m j : ℚ) +
        ((∑ j ∈ G.columns comp, r.rect.chain (j, G.O j) : ℤ) : ℚ) := by
    rw [Int.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.add_apply, Nat.cast_add, ← coe_oExponent, Int.cast_natCast]
  have h2 := hm comp
  rw [Finset.sum_sub_distrib, Int.cast_sub] at h
  rw [h1, Pi.sub_apply]
  linarith

/-- The term of a rectangle in the differential of `U^m · x`, as a multiple of a generator. -/
theorem single_monomial_mul_sign_chainMonomial (r : EmptyRectB n) (m : Fin n →₀ ℕ) :
    Finsupp.single r.tgt (MvPolynomial.monomial m (1 : k) *
        ((((S r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) * G.chainMonomial k r.rect.chain)) =
      (((S r : ℤˣ) : ℤ) : k) •
        Finsupp.single r.tgt (MvPolynomial.monomial (m + G.oExponent r.rect) (1 : k)) := by
  rw [chainMonomial_chain, Finsupp.smul_single, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
    ← mul_assoc, mul_comm (MvPolynomial.monomial m 1), mul_assoc, MvPolynomial.monomial_mul,
    mul_one]
  congr 1
  rw [show (((S r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) = MvPolynomial.C (((S r : ℤˣ) : ℤ) : k)
    by simp, MvPolynomial.C_mul_monomial, mul_one]

/-- **The differential of `CL⁻(G)` is the part of the differential of the grid complex that
keeps the Alexander filtration level.** The two differ, on the level `s` of the Alexander
filtration, by elements of the sum of the lower levels `s - e_c`, for `c` a component of the
link: these are the terms of the rectangles that contain an `X`. -/
theorem differential_sub_gradedDifferential_mem {s : G.Component → ℚ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k} (hc : c ∈ G.alexanderFiltration k s) :
    G.differential k S c - G.gradedDifferential k S c ∈
      ⨆ comp : G.Component, G.alexanderFiltration k (s - Pi.single comp 1) := by
  rw [← LinearMap.sub_apply]
  unfold alexanderFiltration at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, m, hm, rfl⟩ := hc
    rw [LinearMap.sub_apply, differential_single, gradedDifferential_single,
      ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun r hr => ?_
    have hx : r.src = x := (Finset.mem_filter.1 hr).2
    split_ifs with hcond
    · rw [sub_self]
      exact zero_mem _
    · rw [sub_zero]
      have hex : ∃ i, r.rect.chain (i, G.X i) ≠ 0 := by
        by_contra hne
        exact hcond ⟨funext fun i => not_not.1 fun h => hne ⟨i, h⟩,
          fun i hi => absurd hi (Finset.notMem_empty i)⟩
      obtain ⟨i, hi⟩ := hex
      rw [single_monomial_mul_sign_chainMonomial]
      refine Submodule.smul_of_tower_mem _ _ (Submodule.mem_iSup_of_mem (G.comp i) ?_)
      exact G.single_tgt_mem_alexanderFiltration_sub k r m (by rw [hx]; exact hm) i hi
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a c _ hc => rw [map_smul]; exact Submodule.smul_mem _ _ hc

/-- The differential of `CL⁻(G)` lowers the Maslov grading by one and keeps the Alexander
multi-grading. -/
theorem gradedDifferential_mem_bigradedPiece {d : ℤ} {s : G.Component → ℚ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k} (hc : c ∈ G.bigradedPiece k (d + 1) s) :
    G.gradedDifferential k S c ∈ G.bigradedPiece k d s := by
  rw [← map_monomialEquiv_gradedPiece] at hc ⊢
  obtain ⟨v, hv, rfl⟩ := hc
  rw [LinearEquiv.coe_coe, ← monomialEquiv_blockedBoundary]
  exact Submodule.mem_map_of_mem (G.blockedBoundary_mem_gradedPiece k S ∅ hv)

/-- Every monomial of an element of the sum of the levels `s - e_c` of the Alexander filtration
lies strictly below the level `s` in the direction of some component. -/
theorem exists_le_of_mem_iSup_alexanderFiltration {s : G.Component → ℚ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k}
    (hc : c ∈ ⨆ comp : G.Component, G.alexanderFiltration k (s - Pi.single comp 1))
    (x : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ) (hm : m ∈ (c x).support) :
    ∃ comp : G.Component, G.alexander x comp - ∑ i ∈ G.columns comp, (m i : ℚ) ≤ s comp - 1 := by
  classical
  revert x m
  refine Submodule.iSup_induction _ (motive := fun c => ∀ (x : Equiv.Perm (Fin n))
    (m : Fin n →₀ ℕ), m ∈ (c x).support → ∃ comp : G.Component,
      G.alexander x comp - ∑ i ∈ G.columns comp, (m i : ℚ) ≤ s comp - 1) hc ?_ ?_ ?_
  · intro comp c hc x m hm
    have h := (G.mem_alexanderFiltration_iff k).1 hc x m hm comp
    rw [Pi.sub_apply, Pi.single_eq_same] at h
    exact ⟨comp, h⟩
  · intro x m hm
    simp at hm
  · intro a b ha hb x m hm
    rw [Finsupp.add_apply] at hm
    rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
    · exact ha x m h
    · exact hb x m h

/-- Every monomial `U^m · x` of an element of the span of the generators of bidegree `(d, s)`
has bidegree `(d, s)`. -/
theorem generatorDegree_eq_of_mem_bigradedPiece {d : ℤ} {s : G.Component → ℚ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k} (hc : c ∈ G.bigradedPiece k d s)
    (x : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ) (hm : m ∈ (c x).support) :
    G.generatorDegree (x, fun i => m i) = (d, s) := by
  classical
  revert x m
  unfold bigradedPiece at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨y, m', hdeg, rfl⟩ := hc
    intro x m hm
    rw [Finsupp.single_apply] at hm
    split_ifs at hm with hxy
    · have h1 := MvPolynomial.support_monomial_subset hm
      rw [Finset.mem_singleton] at h1
      subst hxy
      rw [h1]
      exact hdeg
    · simp at hm
  | zero =>
    intro x m hm
    simp at hm
  | add a b _ _ ha hb =>
    intro x m hm
    rw [Finsupp.add_apply] at hm
    rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
    · exact ha x m h
    · exact hb x m h
  | smul a c _ hc =>
    intro x m hm
    rw [Finsupp.smul_apply] at hm
    exact hc x m (MvPolynomial.support_smul hm)

/-- An element of the span of the generators of bidegree `(d, s)` that lies in the sum of the
lower levels `s - e_c` of the Alexander filtration is zero. -/
theorem eq_zero_of_mem_bigradedPiece_of_mem_iSup {d : ℤ} {s : G.Component → ℚ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k} (h1 : c ∈ G.bigradedPiece k d s)
    (h2 : c ∈ ⨆ comp : G.Component, G.alexanderFiltration k (s - Pi.single comp 1)) : c = 0 := by
  classical
  ext x m
  by_contra hne
  have hm : m ∈ (c x).support := MvPolynomial.mem_support_iff.2 hne
  obtain ⟨comp, hcomp⟩ := G.exists_le_of_mem_iSup_alexanderFiltration k h2 x m hm
  have hdeg := G.generatorDegree_eq_of_mem_bigradedPiece k h1 x m hm
  have h3 : G.alexander x comp - ∑ i ∈ G.columns comp, (m i : ℚ) = s comp :=
    congrFun (congrArg Prod.snd hdeg) comp
  linarith

/-- **The differential of `CL⁻(G)` is the differential of the associated graded object of the
grid complex.** It is the only endomorphism of the grid complex, linear over the polynomial
ring, that lowers the Maslov grading by one, keeps the Alexander multi-grading, and differs from
the differential of the grid complex, on every level `s` of the Alexander filtration, by elements
of the sum of the lower levels `s - e_c`. -/
theorem eq_gradedDifferential_of_sub_mem
    (D : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k))
    (h1 : ∀ (d : ℤ) (s : G.Component → ℚ), ∀ c ∈ G.bigradedPiece k (d + 1) s,
      D c ∈ G.bigradedPiece k d s)
    (h2 : ∀ (s : G.Component → ℚ), ∀ c ∈ G.alexanderFiltration k s,
      G.differential k S c - D c ∈
        ⨆ comp : G.Component, G.alexanderFiltration k (s - Pi.single comp 1)) :
    D = G.gradedDifferential k S := by
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [← sub_eq_zero]
  have hx : (Finsupp.single x 1 : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) ∈
      G.bigradedPiece k (G.maslov x - 1 + 1) (G.alexander x) :=
    Submodule.subset_span ⟨x, 0, by simp [generatorDegree], by simp⟩
  have hxF : (Finsupp.single x 1 : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) ∈
      G.alexanderFiltration k (G.alexander x) :=
    Submodule.subset_span ⟨x, 0, by simp, by simp⟩
  refine G.eq_zero_of_mem_bigradedPiece_of_mem_iSup k
    (sub_mem (h1 _ _ _ hx) (G.gradedDifferential_mem_bigradedPiece k S hx)) ?_
  have h := sub_mem (G.differential_sub_gradedDifferential_mem k S hxF) (h2 _ _ hxF)
  rwa [sub_sub_sub_cancel_left] at h

/-- The free module on the grid states over the polynomial ring is the direct sum of its bigraded
pieces: every generator `U^m x` lies in exactly one bidegree. -/
theorem bigradedPiece_isInternal :
    DirectSum.IsInternal fun p : ℤ × (G.Component → ℚ) =>
      (G.bigradedPiece k p.1 p.2).toAddSubgroup := by
  have h := (Finsupp.basis fun _ : Equiv.Perm (Fin n) =>
    MvPolynomial.basisMonomials (Fin n) k).isInternal_span_image_fiber
      (fun p => G.generatorDegree (p.1, fun i => p.2 i))
  refine GradedModule.isInternal_of_coe_eq (fun p => ?_) h
  have h2 : ((Finsupp.basis fun _ : Equiv.Perm (Fin n) =>
      MvPolynomial.basisMonomials (Fin n) k) ''
        ((fun q : (_ : Equiv.Perm (Fin n)) × (Fin n →₀ ℕ) =>
          G.generatorDegree (q.1, fun i => q.2 i)) ⁻¹' {p})) =
      {c | ∃ (x : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ),
        G.generatorDegree (x, fun i => m i) = (p.1, p.2) ∧
          c = Finsupp.single x (MvPolynomial.monomial m 1)} := by
    ext c
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Finsupp.coe_basis,
      MvPolynomial.coe_basisMonomials, Sigma.exists, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, m, h1, h2⟩ => ⟨x, m, h1, h2.symm⟩, fun ⟨x, m, h1, h2⟩ => ⟨x, m, h1, h2.symm⟩⟩
  rw [h2]
  rfl

/-- **The minus version of grid homology is the direct sum of its summands**: every class is a
sum of classes of cycles of one bidegree, in one way only. -/
theorem minusHomologyPiece_isInternal :
    DirectSum.IsInternal fun p : ℤ × (G.Component → ℚ) => G.minusHomologyPiece k S p.1 p.2 := by
  refine isInternal_endHomologyClasses (G.minusDifferential k S)
    (fun p : ℤ × (G.Component → ℚ) => (G.bigradedPiece k p.1 p.2).toAddSubgroup)
    (fun p => (p.1 - 1, p.2)) (fun p q h => ?_) (G.bigradedPiece_isInternal k) (fun p c hc => ?_)
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (sub_left_injective h1) h2
  · by_cases hS : IsSignFunction k S
    · rw [G.minusDifferential_eq k S hS]
      have hc' : c ∈ G.bigradedPiece k (p.1 - 1 + 1) p.2 := by
        rw [sub_add_cancel]
        exact hc
      exact G.gradedDifferential_mem_bigradedPiece k S hc'
    · rw [G.minusDifferential_eq_zero k S hS]
      exact zero_mem _

end AssociatedGraded

end Diagram

end Grid
