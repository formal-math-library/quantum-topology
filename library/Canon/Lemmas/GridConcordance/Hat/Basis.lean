/-
The hat complex of a grid diagram as a vector space with a graded and filtered basis.
-/
import Canon.GridConcordance.HatComplex
import Canon.Lemmas.Grid.FilteredMonomial
import Canon.Lemmas.Grid.HatTau
import Canon.Lemmas.Grid.TotalAlexander
import Canon.Lemmas.LinearAlgebra.BasisFiber
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The hat complex `Ĉ(G)` over the field with two elements

For a grid diagram `G` and a column `i` the complex `Ĉ(G) = C⁻(G) / U_i C⁻(G)` is a vector space
over the field with two elements with a basis of classes of `U^a x`, the exponent `a` vanishing at
`i`.  Its Maslov pieces are the spans of the basis vectors of a given degree, and, for a knot, its
Alexander levels are the spans of the basis vectors of level at most a given integer.

## Main definitions

* `GridConcordance.hatBasis i`: the basis.
* `GridConcordance.hatDegree G`, `GridConcordance.hatLevel G`: degree and level of basis vectors.

## Main results

* `GridConcordance.hatGrading_eq_span`, `GridConcordance.level_eq_span_hatBasis`: pieces and
  levels by the basis.
* `GridConcordance.finite_setOf_hatDegree_eq`: finitely many basis vectors in each degree.
* `GridConcordance.hatGrading_isInternal`, `GridConcordance.level_le_iSup_inf_hatGrading`:
  the levels are graded.
* `GridConcordance.exists_forall_inf_hatGrading_eq_bot`: in each degree the levels are bounded
  below.
-/

open Module MvPolynomial Grid

namespace GridConcordance

variable {n : ℕ}

/-- The index set of the basis of `Ĉ(G)` with the variable of column `i` set to zero: a grid state
and an exponent vector vanishing at `i`. -/
abbrev HatIndex (i : Fin n) := {p : Equiv.Perm (Fin n) × (Fin n → ℕ) // p.2 i = 0}

/-- The coordinates on the monomials `U^a x` with `a` vanishing at `i`. -/
private noncomputable def hatCoord (i : Fin n) :
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →ₗ[ZMod 2] (HatIndex i →₀ ZMod 2) :=
  Finsupp.lcomapDomain Subtype.val Subtype.val_injective ∘ₗ
    (monomialBasis n (ZMod 2)).repr.toLinearMap

private theorem repr_apply (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
    (x : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ) :
    (monomialBasis n (ZMod 2)).repr c (x, ⇑a) = coeff a (c x) := by
  obtain ⟨v, rfl⟩ := (monomialEquiv n (ZMod 2)).surjective c
  rw [Diagram.coeff_monomialEquiv, monomialEquiv, LinearEquiv.apply_symm_apply]

private theorem hatCoord_apply (i : Fin n)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) (p : HatIndex i) :
    hatCoord i c p = coeff (Finsupp.equivFunOnFinite.symm p.1.2) (c p.1.1) :=
  repr_apply c p.1.1 (Finsupp.equivFunOnFinite.symm p.1.2)

/-- Membership in `U_i C⁻(G)`: no monomial free of `U_i` occurs. -/
theorem mem_varMultiples_iff_coeff (i : Fin n)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    c ∈ Diagram.IsHatTau.varMultiples n i ↔ ∀ x a, a i = 0 → coeff a (c x) = 0 := by
  constructor
  · rintro ⟨e, rfl⟩ x a ha
    rw [LinearMap.lsmul_apply, Finsupp.smul_apply, smul_eq_mul, coeff_X_mul']
    simp [ha]
  · intro h
    refine ⟨c.mapRange (fun p => p.divMonomial (Finsupp.single i 1)) (zero_divMonomial _), ?_⟩
    ext x : 1
    rw [LinearMap.lsmul_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
    have hmod : (c x).modMonomial (Finsupp.single i 1) = 0 := by
      ext a
      by_cases ha : a i = 0
      · rw [coeff_modMonomial_of_not_le _ (by simp [Finsupp.single_le_iff, ha]), h x a ha,
          coeff_zero]
      · rw [coeff_modMonomial_of_le _ (by
          simp only [Finsupp.single_le_iff]; omega), coeff_zero]
    simpa [hmod] using divMonomial_add_modMonomial_single (c x) i

private theorem ker_hatCoord (i : Fin n) :
    LinearMap.ker (hatCoord i) =
      (Diagram.IsHatTau.varMultiples n i).restrictScalars (ZMod 2) := by
  ext c
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_varMultiples_iff_coeff]
  constructor
  · intro h x a ha
    have := congrArg (fun v => v ⟨(x, ⇑a), ha⟩) h
    simpa [hatCoord_apply] using this
  · intro h
    ext p
    rw [hatCoord_apply, h _ _ p.2, Finsupp.zero_apply]

private theorem hatCoord_surjective (i : Fin n) : Function.Surjective (hatCoord i) := by
  intro v
  refine ⟨(monomialBasis n (ZMod 2)).repr.symm (v.mapDomain Subtype.val), ?_⟩
  rw [hatCoord, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact Finsupp.comapDomain_mapDomain _ Subtype.val_injective v

/-- The basis of `Ĉ(G) = C⁻(G) / U_i C⁻(G)` over the field with two elements: the classes of the
`U^a x` with `a i = 0`. -/
noncomputable def hatBasis (i : Fin n) :
    Basis (HatIndex i) (ZMod 2)
      ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸
        Diagram.IsHatTau.varMultiples n i) :=
  Basis.ofRepr
    ((Submodule.Quotient.restrictScalarsEquiv (ZMod 2) _).symm ≪≫ₗ
      (Submodule.quotEquivOfEq _ _ (ker_hatCoord i).symm ≪≫ₗ
        (hatCoord i).quotKerEquivOfSurjective (hatCoord_surjective i)))

/-- The coordinates of a class are the coefficients of a representative at the monomials free of
`U_i`. -/
theorem hatBasis_repr_mkQ (i : Fin n)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) (p : HatIndex i) :
    (hatBasis i).repr ((Diagram.IsHatTau.varMultiples n i).mkQ c) p =
      coeff (Finsupp.equivFunOnFinite.symm p.1.2) (c p.1.1) := by
  rw [← hatCoord_apply]
  rfl

/-- The basis vectors are the classes of monomials. -/
theorem hatBasis_apply (i : Fin n) (p : HatIndex i) :
    hatBasis i p = (Diagram.IsHatTau.varMultiples n i).mkQ
      (Finsupp.single p.1.1 (monomial (Finsupp.equivFunOnFinite.symm p.1.2) 1)) := by
  refine (hatBasis i).repr.injective ?_
  ext q
  rw [Basis.repr_self, hatBasis_repr_mkQ, ← monomialEquiv_single, Diagram.coeff_monomialEquiv]
  rw [Finsupp.single_apply, Finsupp.single_apply]
  refine if_congr ?_ rfl rfl
  rw [← Subtype.coe_injective.eq_iff]
  exact Iff.rfl

/-- The Maslov grading of `U^a x`. -/
noncomputable def hatDegree (G : Diagram n) (p : Equiv.Perm (Fin n) × (Fin n → ℕ)) : ℤ :=
  G.maslov p.1 - 2 * ∑ j, (p.2 j : ℤ)

/-- The level of `U^a x` in the filtration by the total Alexander function. -/
noncomputable def hatLevel (G : Diagram n) (p : Equiv.Perm (Fin n) × (Fin n → ℕ)) : ℤ :=
  G.totalAlexander p.1 - ∑ j, (p.2 j : ℤ)

variable (G : Diagram n) (i : Fin n)

/-- The Maslov pieces of `Ĉ(G)` are spanned by the basis vectors of that degree. -/
theorem hatGrading_eq_span (d : ℤ) :
    hatGrading G i d =
      Submodule.span (ZMod 2) (hatBasis i '' {p | hatDegree G p.1 = d}) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · unfold hatGrading Diagram.maslovPiece
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, a, hd, rfl⟩, rfl⟩
    by_cases ha : a i = 0
    · refine Submodule.subset_span ⟨⟨(x, ⇑a), ha⟩, hd, ?_⟩
      rw [hatBasis_apply]
      simp
    · rw [LinearMap.restrictScalars_apply]
      rw [Diagram.mkQ_single_monomial_eq_zero (i := i)
        (fun c => by simp [Diagram.IsHatTau.varMultiples, LinearMap.mem_range]) x ha]
      exact zero_mem _
  · rintro _ ⟨p, hp, rfl⟩
    refine Submodule.mem_map.2 ⟨_, Submodule.subset_span ⟨p.1.1, _, ?_, rfl⟩,
      (hatBasis_apply i p).symm⟩
    exact hp

/-- The levels of `Ĉ(G)` of a knot are spanned by the basis vectors of at most that level. -/
theorem level_eq_span_hatBasis (hG : ∀ j j', G.comp j = G.comp j') (m : ℤ) :
    hatFiltration G i m =
      Submodule.span (ZMod 2) (hatBasis i '' {p | hatLevel G p.1 ≤ m}) := by
  have key : ∀ x, G.alexander x (G.comp i) = ((G.totalAlexander x : ℤ) : ℚ) := fun x => by
    rw [G.totalAlexander_cast, Finset.sum_eq_single (G.comp i)
      (fun c _ hc => ?_) (by simp)]
    obtain ⟨j, rfl⟩ := G.comp_surjective c
    exact absurd (hG j i) hc
  unfold hatFiltration Diagram.IsHatTau.level
  rw [G.map_mkQ_alexanderFiltration_restrictScalars_eq_span_of_forall_comp_eq (i := i)
    (fun c => by simp [Diagram.IsHatTau.varMultiples, LinearMap.mem_range]) hG]
  congr 1
  ext q
  constructor
  · rintro ⟨x, a, ha, hle, rfl⟩
    refine ⟨⟨(x, ⇑a), ha⟩, ?_, ?_⟩
    · rw [key] at hle
      change G.totalAlexander x - ∑ j, (a j : ℤ) ≤ m
      exact_mod_cast hle
    · rw [hatBasis_apply]
      simp
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p.1.1, Finsupp.equivFunOnFinite.symm p.1.2, p.2, ?_, hatBasis_apply i p⟩
    rw [key]
    have hp' : G.totalAlexander p.1.1 - ∑ j, (p.1.2 j : ℤ) ≤ m := hp
    simpa using (Int.cast_le (R := ℚ)).2 hp'

/-- Each degree has finitely many basis vectors. -/
theorem finite_setOf_hatDegree_eq (d : ℤ) :
    {p : HatIndex i | hatDegree G p.1 = d}.Finite :=
  (G.finite_setOf_generatorDegree_fst_eq d).preimage Subtype.val_injective.injOn

/-- The levels of the basis vectors are bounded above. -/
theorem exists_hatLevel_le : ∃ B : ℤ, ∀ p : HatIndex i, hatLevel G p.1 ≤ B := by
  obtain ⟨B, hB⟩ := (Set.finite_range G.totalAlexander).bddAbove
  refine ⟨B, fun p => ?_⟩
  have h1 := hB ⟨p.1.1, rfl⟩
  have h2 : (0 : ℤ) ≤ ∑ j, (p.1.2 j : ℤ) := Finset.sum_nonneg fun j _ => Int.natCast_nonneg _
  unfold hatLevel
  omega

/-- In each degree the levels of the basis vectors are bounded below. -/
theorem exists_le_hatLevel (d : ℤ) :
    ∃ b : ℤ, ∀ p : HatIndex i, hatDegree G p.1 = d → b ≤ hatLevel G p.1 := by
  obtain ⟨b, hb⟩ := ((finite_setOf_hatDegree_eq G i d).image fun p => hatLevel G p.1).bddBelow
  exact ⟨b, fun p hp => hb ⟨p, hp, rfl⟩⟩

/-- `Ĉ(G)` is the direct sum of its Maslov pieces. -/
theorem hatGrading_isInternal : DirectSum.IsInternal fun d : ℤ => hatGrading G i d := by
  simp only [hatGrading_eq_span]
  exact (hatBasis i).isInternal_span_image_fiber fun p => hatDegree G p.1

/-- The Maslov pieces of `Ĉ(G)` are finite dimensional. -/
theorem finiteDimensional_hatGrading (d : ℤ) : FiniteDimensional (ZMod 2) (hatGrading G i d) := by
  rw [hatGrading_eq_span]
  exact FiniteDimensional.span_of_finite _ ((finite_setOf_hatDegree_eq G i d).image _)

/-- The levels of `Ĉ(G)` increase. -/
theorem level_mono {m m' : ℤ} (h : m ≤ m') :
    Diagram.IsHatTau.level G i m ≤ Diagram.IsHatTau.level G i m' :=
  Submodule.map_mono (G.alexanderFiltration_mono (ZMod 2) fun _ => Int.cast_le.2 h)

/-- Large levels of `Ĉ(G)` are everything. -/
theorem exists_level_eq_top (hG : ∀ j j', G.comp j = G.comp j') :
    ∃ B : ℤ, ∀ m, B ≤ m → Diagram.IsHatTau.level G i m = ⊤ := by
  obtain ⟨B, hB⟩ := exists_hatLevel_le G i
  refine ⟨B, fun m hm => ?_⟩
  rw [← Submodule.restrictScalars_eq_top_iff (S := ZMod 2), ← hatFiltration,
    level_eq_span_hatBasis G i hG, eq_top_iff, ← (hatBasis i).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨p, (hB p).trans hm, rfl⟩

/-- Every level of `Ĉ(G)` is the sum of its homogeneous parts. -/
theorem level_le_iSup_inf_hatGrading (hG : ∀ j j', G.comp j = G.comp j') (m : ℤ) :
    hatFiltration G i m ≤
      ⨆ d, hatFiltration G i m ⊓ hatGrading G i d := by
  rw [level_eq_span_hatBasis G i hG, Submodule.span_le]
  rintro _ ⟨p, hp, rfl⟩
  refine Submodule.mem_iSup_of_mem (hatDegree G p.1) ⟨Submodule.subset_span ⟨p, hp, rfl⟩, ?_⟩
  rw [hatGrading_eq_span]
  exact Submodule.subset_span ⟨p, rfl, rfl⟩

/-- The part of a level in one degree is spanned by the basis vectors of that degree and at most
that level. -/
theorem level_inf_hatGrading_eq_span (hG : ∀ j j', G.comp j = G.comp j') (m d : ℤ) :
    hatFiltration G i m ⊓ hatGrading G i d =
      Submodule.span (ZMod 2)
        (hatBasis i '' {p | hatLevel G p.1 ≤ m ∧ hatDegree G p.1 = d}) := by
  rw [level_eq_span_hatBasis G i hG, hatGrading_eq_span]
  ext q
  simp only [Submodule.mem_inf, Basis.mem_span_image, ← Set.subset_inter_iff]
  rfl

/-- In each degree the levels of `Ĉ(G)` of a knot are bounded below. -/
theorem exists_forall_inf_hatGrading_eq_bot (hG : ∀ j j', G.comp j = G.comp j') (d : ℤ) :
    ∃ b : ℤ, ∀ m < b,
      hatFiltration G i m ⊓ hatGrading G i d = ⊥ := by
  obtain ⟨b, hb⟩ := exists_le_hatLevel G i d
  refine ⟨b, fun m hm => ?_⟩
  rw [level_inf_hatGrading_eq_span G i hG, Submodule.span_eq_bot]
  rintro _ ⟨p, ⟨hpm, hpd⟩, rfl⟩
  have := hb p hpd
  omega

/-- The differential of `Ĉ(G)` on classes. -/
theorem differential_mkQ (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    Diagram.IsHatTau.differential G i ((Diagram.IsHatTau.varMultiples n i).mkQ c) =
      (Diagram.IsHatTau.varMultiples n i).mkQ (G.differential (ZMod 2) (fun _ => 1) c) :=
  rfl

/-- The differential of `Ĉ(G)` squares to zero. -/
theorem differential_differential
    (q : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸
      Diagram.IsHatTau.varMultiples n i) :
    Diagram.IsHatTau.differential G i (Diagram.IsHatTau.differential G i q) = 0 :=
  LinearMap.congr_fun (G.mapQ_differential_comp_self (N := Diagram.IsHatTau.varMultiples n i) _) q

/-- The differential of `Ĉ(G)` lowers the Maslov grading by one. -/
theorem differential_mem_hatGrading {d : ℤ}
    {q : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸
      Diagram.IsHatTau.varMultiples n i} (hq : q ∈ hatGrading G i d) :
    Diagram.IsHatTau.differential G i q ∈ hatGrading G i (d - 1) := by
  obtain ⟨c, hc, rfl⟩ := hq
  exact ⟨_, G.differential_mem_maslovPiece (ZMod 2) (fun _ => 1) hc, rfl⟩

/-- The differential of `Ĉ(G)` keeps every level. -/
theorem differential_mem_level {m : ℤ}
    {q : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸
      Diagram.IsHatTau.varMultiples n i} (hq : q ∈ Diagram.IsHatTau.level G i m) :
    Diagram.IsHatTau.differential G i q ∈ Diagram.IsHatTau.level G i m := by
  obtain ⟨c, hc, rfl⟩ := hq
  exact ⟨_, G.differential_mem_alexanderFiltration (ZMod 2) (fun _ => 1) hc, rfl⟩

end GridConcordance
