/-
The plus homology of a graded complex with one generator, and the module of a tower.
-/
import Canon.Lemmas.HeegaardFloer.FlavourValues
import Canon.Lemmas.HeegaardFloer.TowerImage
import Mathlib.Algebra.Polynomial.Laurent

/-!
# One generator and the tower

A graded complex with one generator has no differential, so its plus homology is the tower
`R[T, T⁻¹] / T R[T]`, with its bottom in the degree of the generator.  Conversely, when the plus
homology of a graded complex is this tower, every class is infinitely divisible by `U` and none but
zero is killed by a scalar, so the bottom of the tower is the least degree of a non-zero class.

## Main results

* `FloerTheory.exists_linearEquiv_tower`: one generator gives the tower.
* `FloerTheory.isLevelTowerBottom_of_unique`: its bottom is the degree of the generator.
* `FloerTheory.isLeast_degrees_of_tower`: in a tower the bottom is the least degree of a class.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
  FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels

noncomputable section

namespace FloerTheory

variable {R : Type*} [CommRing R]

variable (R) in
/-- The multiples of `T` by polynomials. -/
abbrev towerKernel : Submodule R[X] R[T;T⁻¹] :=
  Submodule.span R[X] {(LaurentPolynomial.T 1 : R[T;T⁻¹])}

/-- A Laurent polynomial is a multiple of `T` by a polynomial exactly when it has no coefficient
in a degree at most zero. -/
theorem mem_towerKernel_iff {p : R[T;T⁻¹]} :
    p ∈ towerKernel R ↔ ∀ n ≤ 0, p.coeff n = 0 := by
  constructor
  · intro hp n hn
    obtain ⟨P, rfl⟩ := Submodule.mem_span_singleton.1 hp
    rw [Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurent]
    clear hp
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp [add_mul, AddMonoidAlgebra.coeff_add, hp, hq]
    | monomial m r =>
      rw [← C_mul_X_pow_eq_monomial, toLaurent_C_mul_X_pow, mul_assoc,
        ← LaurentPolynomial.T_add, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by omega)]
  · intro hp
    rw [← AddMonoidAlgebra.sum_coeff_single p]
    refine Submodule.sum_mem _ fun n hn => ?_
    have hn0 : 0 < n := by
      by_contra hle
      exact Finsupp.mem_support_iff.1 hn (hp n (by omega))
    refine Submodule.mem_span_singleton.2 ⟨Polynomial.C (p.coeff n) * X ^ (n - 1).toNat, ?_⟩
    rw [Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurent, toLaurent_C_mul_X_pow,
      mul_assoc, ← LaurentPolynomial.T_add, ← LaurentPolynomial.single_eq_C_mul_T]
    congr 1
    omega

/-- No class of the tower but zero is killed by a scalar. -/
theorem C_smul_ne_zero_of_tower [_root_.IsDomain R] {q : R[T;T⁻¹] ⧸ towerKernel R} (hq : q ≠ 0)
    {r : R} (hr : r ≠ 0) : Polynomial.C r • q ≠ 0 := by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  intro h
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_towerKernel_iff] at h
  refine hq ((Submodule.Quotient.mk_eq_zero _).2 (mem_towerKernel_iff.2 fun n hn => ?_))
  have := h n hn
  rw [Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurent, toLaurent_C,
    ← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left hr

/-- Every class of the tower is divisible by every power of the variable. -/
theorem exists_pow_smul_eq (q : R[T;T⁻¹] ⧸ towerKernel R) (n : ℕ) :
    ∃ q', (X ^ n : R[X]) • q' = q := by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine ⟨Submodule.Quotient.mk (LaurentPolynomial.T (-n : ℤ) * p), ?_⟩
  rw [← Submodule.Quotient.mk_smul, Algebra.smul_def, LaurentPolynomial.algebraMap_X_pow,
    ← mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, one_mul]

variable {G : Type*} {c : G → G → ℤ → R} {M : G → ℤ}

/-- With one generator graded coefficients vanish: their degree would be one and even. -/
theorem eq_zero_of_subsingleton [Subsingleton G] (H : IsGradedBy c M) (x y : G) (n : ℤ) :
    c x y n = 0 := by
  by_contra hne
  have h := H.degree_eq x y n hne
  rw [Subsingleton.elim x y] at h
  omega

/-- A non-zero class of `+` lies no lower than some generator. -/
theorem exists_le_of_mem_piece [Finite G] (H : IsGradedBy c M) {k : ℤ}
    {g : levelHomology c Flavour.plus.levels} (hg : g ∈ levelPlusPiece c M k) (hne : g ≠ 0) :
    ∃ x, M x ≤ k := by
  obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.plus) hg
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra! h
    refine hne ((cycleClass_eq_zero _).2 ?_)
    rw [show v = 0 from Finsupp.ext h]
    exact zero_mem _
  have e : levelDegree M p = k := by
    by_contra e
    exact hp ((Finsupp.mem_supported' R _).1 hs p e)
  have : (0 : ℤ) ≤ p.2 := p.2.2
  refine ⟨p.1, ?_⟩
  simp only [levelDegree] at e
  omega

section Unique

variable [Unique G] (H : IsGradedBy c M)

include H

/-- One generator gives a free class in the image of `π` in its degree. -/
theorem exists_free_class [Nontrivial R] :
    ∃ g : levelHomology c Flavour.plus.levels, g ∈ levelPlusPiece c M (M default) ∧
      g ∈ levelInfinityImage c ∧ ∀ r : R, r ≠ 0 → Polynomial.C r • g ≠ 0 := by
  classical
  have hδ : ∀ L : Set ℤ, levelDifferential c L = 0 := fun L => by
    refine Finsupp.lhom_ext fun p r => ?_
    simp [levelDifferential, eq_zero_of_subsingleton H]
  let i₀ : Flavour.plus.levels := ⟨0, le_refl (0 : ℤ)⟩
  let v : G × Flavour.plus.levels →₀ R := Finsupp.single (default, i₀) 1
  have hv : levelDifferential c _ v = 0 := by rw [hδ, LinearMap.zero_apply]
  refine ⟨cycleClass (H.commute Flavour.plus) v hv,
    cycleClass_mem_piece _ (Finsupp.single_mem_supported R 1 (by simp [levelDegree, i₀])), ?_, ?_⟩
  · refine Submodule.subset_span ⟨_, (mapsToPlus_iff H
      (Finsupp.single (default, (⟨0, trivial⟩ : Flavour.infinity.levels)) (1 : R))
      (by rw [hδ, LinearMap.zero_apply]) _).2 (cycleClass_eq _ ?_)⟩
    convert Submodule.zero_mem _
    refine sub_eq_zero.2 (Finsupp.ext fun ⟨x, i⟩ => ?_)
    simp [v, i₀, projection_apply, Finsupp.single_apply, Subtype.ext_iff]
  · intro r hr h
    have e : Polynomial.C r • cycleClass (H.commute Flavour.plus) v hv =
        cycleClass (H.commute Flavour.plus) (r • v) (by rw [map_smul, hv, smul_zero]) :=
      congrArg Submodule.Quotient.mk (Subtype.ext (by simp))
    have h' := (cycleClass_eq_zero _).1 (e.symm.trans h)
    rw [hδ, LinearMap.range_zero, Submodule.mem_bot] at h'
    exact hr (by simpa [v] using congrArg (fun w => w (default, i₀)) h')

/-- **The bottom of the tower of one generator is the degree of the generator.** -/
theorem isLevelTowerBottom_of_unique [Nontrivial R] (a : ℚ) :
    IsLevelTowerBottom c M a (M default + a) := by
  obtain ⟨g, hg, hi, hr⟩ := exists_free_class H
  refine ⟨⟨M default, g, hg, hi, hr, rfl⟩, ?_⟩
  rintro q ⟨k, g', hg', -, hr', rfl⟩
  obtain ⟨x, hx⟩ := exists_le_of_mem_piece H hg'
    fun h => hr' 1 one_ne_zero (by rw [h, smul_zero])
  rw [Subsingleton.elim x default] at hx
  exact add_le_add_left (Int.cast_le.2 hx) a

/-- The least degree of a non-zero class of one generator is its degree. -/
theorem isLeast_degrees_of_unique [Nontrivial R] (a : ℚ) :
    IsLeast {q : ℚ | ∃ (k : ℤ) (g : levelHomology c Flavour.plus.levels),
      g ∈ levelPlusPiece c M k ∧ g ≠ 0 ∧ q = k + a} (M default + a) := by
  obtain ⟨g, hg, -, hr⟩ := exists_free_class H
  refine ⟨⟨M default, g, hg, fun h => hr 1 one_ne_zero (by rw [h, smul_zero]), rfl⟩, ?_⟩
  rintro q ⟨k, g', hg', hne, rfl⟩
  obtain ⟨x, hx⟩ := exists_le_of_mem_piece H hg' hne
  rw [Subsingleton.elim x default] at hx
  exact add_le_add_left (Int.cast_le.2 hx) a

/-- **The plus homology of one generator is the tower.** -/
theorem exists_linearEquiv_tower :
    Nonempty (levelHomology c Flavour.plus.levels ≃ₗ[R[X]] R[T;T⁻¹] ⧸ towerKernel R) := by
  classical
  obtain ⟨Φ, hC, hX⟩ :=
    FlavourValues.exists_addEquiv (L := Flavour.plus.levels) (eq_zero_of_subsingleton H)
  let ι : Flavour.plus.levels → ℤ := fun i => -(i : ℤ)
  have hι : Function.Injective ι := fun i j h => Subtype.ext (by simpa [ι] using h)
  let g₀ : R[T;T⁻¹] →+ levelHomology c Flavour.plus.levels :=
    Φ.symm.toAddMonoidHom.comp
      { toFun := fun p => p.coeff.comapDomain ι hι.injOn
        map_zero' := by ext i; simp
        map_add' := fun p q => by ext i; simp }
  have hg₀ : ∀ (p : R[T;T⁻¹]) (i : Flavour.plus.levels), Φ (g₀ p) i = p.coeff (-(i : ℤ)) :=
    fun p i => by simp [g₀, ι]
  have hlin : ∀ (P : R[X]) (p : R[T;T⁻¹]), g₀ (P • p) = P • g₀ p := by
    intro P
    induction P using Polynomial.induction_on with
    | C r =>
      intro p
      refine Φ.injective (Finsupp.ext fun i => ?_)
      rw [hC, Finsupp.smul_apply, hg₀, hg₀, Algebra.smul_def,
        LaurentPolynomial.algebraMap_eq_toLaurent, toLaurent_C, ← LaurentPolynomial.smul_eq_C_mul,
        AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
    | add P Q hP hQ =>
      intro p
      rw [add_smul, add_smul, map_add, hP, hQ]
    | monomial n r ih =>
      intro p
      rw [pow_succ, ← mul_assoc, mul_smul, ih, mul_smul (Polynomial.C r * X ^ n)]
      congr 1
      refine Φ.injective (Finsupp.ext fun i => ?_)
      have hi : (0 : ℤ) ≤ i := i.2
      rw [(hX _ i).1 (show (0 : ℤ) ≤ (i : ℤ) + 1 by omega), hg₀, hg₀, Algebra.smul_def,
        LaurentPolynomial.algebraMap_eq_toLaurent, toLaurent_X]
      rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
      congr 1
      ring
  let g : R[T;T⁻¹] →ₗ[R[X]] levelHomology c Flavour.plus.levels :=
    { g₀ with map_smul' := hlin }
  have hsurj : Function.Surjective g := fun v => by
    refine ⟨AddMonoidAlgebra.ofCoeff ((Φ v).mapDomain ι), Φ.injective (Finsupp.ext fun i => ?_)⟩
    exact (hg₀ _ i).trans (Finsupp.mapDomain_apply hι _ _)
  have hker : LinearMap.ker g = towerKernel R := by
    ext p
    rw [LinearMap.mem_ker, mem_towerKernel_iff, show g p = 0 ↔ Φ (g₀ p) = 0 from
      Φ.map_eq_zero_iff.symm]
    constructor
    · intro h n hn
      have := DFunLike.congr_fun h ⟨-n, show (0 : ℤ) ≤ -n by omega⟩
      rw [hg₀] at this
      simpa using this
    · intro h
      ext i
      rw [hg₀, Finsupp.zero_apply]
      exact h _ (by have : (0 : ℤ) ≤ i := i.2; omega)
  exact ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (g.quotKerEquivOfSurjective hsurj)).symm⟩

end Unique

/-- **In a tower the bottom is the least degree of a non-zero class.** -/
theorem isLeast_degrees_of_tower [_root_.IsDomain R] [Finite G] (H : IsGradedBy c M)
    (e : levelHomology c Flavour.plus.levels ≃ₗ[R[X]] R[T;T⁻¹] ⧸ towerKernel R) {a d : ℚ}
    (hd : IsLevelTowerBottom c M a d) :
    IsLeast {q : ℚ | ∃ (k : ℤ) (g : levelHomology c Flavour.plus.levels),
      g ∈ levelPlusPiece c M k ∧ g ≠ 0 ∧ q = k + a} d := by
  unfold IsLevelTowerBottom IsLeastFreeDegree at hd
  convert hd using 1
  ext q
  refine exists_congr fun k => exists_congr fun g => and_congr_right fun hg =>
    ⟨fun ⟨hne, hq⟩ => ⟨?_, fun r hr h => ?_, hq⟩,
      fun ⟨_, hr, hq⟩ => ⟨fun h => hr 1 one_ne_zero (by rw [h, smul_zero]), hq⟩⟩
  · refine (mem_infinityImage_iff_forall_pow_smul H hg).2 fun n => ?_
    obtain ⟨q', hq'⟩ := exists_pow_smul_eq (e g) n
    exact ⟨e.symm q', e.injective (by rw [map_smul, e.apply_symm_apply, hq'])⟩
  · exact C_smul_ne_zero_of_tower (fun h0 => hne (e.map_eq_zero_iff.1 h0)) hr
      (by rw [← map_smul, h, map_zero])

end FloerTheory

end
