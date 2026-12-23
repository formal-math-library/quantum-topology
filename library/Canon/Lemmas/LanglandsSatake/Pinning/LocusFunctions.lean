import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Canon.Lemmas.LanglandsSatake.Pinning.ConcentratedQuotient
import Canon.Lemmas.LanglandsSatake.Pinning.LogarithmicForm

/-!
# Functions on a coordinate subspace

Let `I` be the ideal of some of the coordinates of an algebra. When the coordinates are the
variables of a polynomial ring every function has, modulo `I`, antiderivatives along the other
coordinates. When the functions modulo `I` map into a localisation of a polynomial ring, its
partial derivatives lifting to derivations, a coordinate `g` which is a unit and restricts to a
non-constant polynomial has no logarithm there: a function killed modulo `I` by the other
derivatives and by `∂ g ∂` along `g` is a constant modulo `I`.

## Main results

* `LanglandsSatake.exists_antiderivative_of_variables`: antiderivatives.
* `LanglandsSatake.exists_sub_algebraMap_mem`: the solutions of the logarithmic equation.
-/

noncomputable section

open DerivedGeometry

namespace LanglandsSatake

section Variables

variable {k : Type*} [Field k] {d q : ℕ}

/-- A polynomial minus its restriction to the subspace lies in the ideal of the subspace. -/
theorem sub_rename_aeval_mem (p : MvPolynomial (Fin d ⊕ Fin q) k) :
    p - MvPolynomial.rename Sum.inl (MvPolynomial.aeval
      (Sum.elim (MvPolynomial.X : Fin d → MvPolynomial (Fin d) k) 0) p) ∈
      Ideal.span ((MvPolynomial.X : Fin d ⊕ Fin q → MvPolynomial (Fin d ⊕ Fin q) k) ''
        Set.range Sum.inr) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hp hr
  | mul_X p v hp =>
    cases v with
    | inl v =>
      simp only [map_mul, MvPolynomial.aeval_X, Sum.elim_inl, MvPolynomial.rename_X, ← sub_mul]
      exact Ideal.mul_mem_right _ _ hp
    | inr v =>
      simp only [map_mul, MvPolynomial.aeval_X, Sum.elim_inr, Pi.zero_apply, mul_zero, map_zero,
        sub_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ⟨v, rfl⟩, rfl⟩)

/-- Restriction to the subspace commutes with the derivatives along it. -/
theorem pderiv_aeval_sumElim (p : MvPolynomial (Fin d ⊕ Fin q) k) (v : Fin d) :
    MvPolynomial.pderiv v (MvPolynomial.aeval
        (Sum.elim (MvPolynomial.X : Fin d → MvPolynomial (Fin d) k) 0) p) =
      MvPolynomial.aeval (Sum.elim MvPolynomial.X 0) (MvPolynomial.pderiv (Sum.inl v) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p w hp =>
    cases w with
    | inl w => simp [MvPolynomial.pderiv_X, hp, Pi.single_apply, apply_ite]
    | inr w => simp [MvPolynomial.pderiv_X]

variable [CharZero k] {R : Type*} [CommRing R] [Algebra k R] {n : ℕ}
  (c : CoordinateSystem k R (Fin n)) (φ : MvPolynomial (Fin d ⊕ Fin q) k ≃ₐ[k] R)
  (ι : Fin d ⊕ Fin q ≃ Fin n) (hι : ∀ v, c.coord (ι v) = φ (MvPolynomial.X v))

include hι in
omit [CharZero k] in
/-- The coordinate derivations are the partial derivatives. -/
theorem deriv_coordinate_apply (v : Fin d ⊕ Fin q) (p : MvPolynomial (Fin d ⊕ Fin q) k) :
    c.deriv (ι v) (φ p) = φ (MvPolynomial.pderiv v p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Derivation.map_algebraMap]
    simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p w hp =>
    rw [map_mul, Derivation.leibniz, hp, ← hι, CoordinateSystem.deriv_coord,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
    rcases eq_or_ne v w with rfl | h
    · simp [hι, mul_comm, add_comm]
    · simp [hι, h, h.symm, mul_comm]

include hι in
/-- When the coordinates are variables, functions have antiderivatives modulo the ideal of some of
them along each of the others. -/
theorem exists_antiderivative_of_variables (e : Fin q ↪ Fin n) (he : ∀ j, e j = ι (Sum.inr j))
    {l : Fin n} (hl : l ∉ Set.range e) (a : R) :
    ∃ m, c.deriv l m - a ∈ Ideal.span (Set.range fun j => c.coord (e j)) ∧
      ∀ l', l' ∉ Set.range e → l' ≠ l →
        c.deriv l' a ∈ Ideal.span (Set.range fun j => c.coord (e j)) →
          c.deriv l' m ∈ Ideal.span (Set.range fun j => c.coord (e j)) := by
  classical
  let ρ : MvPolynomial (Fin d ⊕ Fin q) k →ₐ[k] MvPolynomial (Fin d) k :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X 0)
  let j₀ : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d ⊕ Fin q) k :=
    MvPolynomial.rename Sum.inl
  have hI : Ideal.span (Set.range fun j => c.coord (e j)) =
      (Ideal.span ((MvPolynomial.X : Fin d ⊕ Fin q → MvPolynomial (Fin d ⊕ Fin q) k) ''
        Set.range Sum.inr)).map φ := by
    rw [Ideal.map_span, ← Set.range_comp, ← Set.range_comp]
    simp only [Function.comp_def, he, hι]
  have hmem : ∀ p, φ p ∈ Ideal.span (Set.range fun j => c.coord (e j)) → ρ p = 0 := fun p hp => by
    have h : Ideal.span (Set.range fun j => c.coord (e j)) ≤
        RingHom.ker (ρ.comp φ.symm.toAlgHom) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      simp [RingHom.mem_ker, ρ, he, hι]
    simpa [RingHom.mem_ker] using h hp
  have hloc : ∀ l' : Fin n, l' ∉ Set.range e → ∃ v : Fin d, ι (Sum.inl v) = l' := fun l' h => by
    obtain ⟨v, rfl⟩ | ⟨j, rfl⟩ : (∃ v, ι (Sum.inl v) = l') ∨ ∃ j, ι (Sum.inr j) = l' := by
      obtain ⟨v | j, rfl⟩ := ι.surjective l'
      exacts [Or.inl ⟨v, rfl⟩, Or.inr ⟨j, rfl⟩]
    · exact ⟨v, rfl⟩
    · exact absurd ⟨j, he j⟩ h
  obtain ⟨v, rfl⟩ := hloc l hl
  obtain ⟨p, rfl⟩ := φ.surjective a
  obtain ⟨M, hM, hM'⟩ := exists_pderiv_eq v (ρ p)
  have hderiv : ∀ w, c.deriv (ι (Sum.inl w)) (φ (j₀ M)) = φ (j₀ (MvPolynomial.pderiv w M)) :=
    fun w => by
      rw [deriv_coordinate_apply c φ ι hι]
      exact congrArg φ (MvPolynomial.pderiv_rename Sum.inl_injective w M)
  refine ⟨φ (j₀ M), ?_, fun l' hl' hne ha => ?_⟩
  · rw [hderiv, hM, ← map_sub, hI, ← neg_mem_iff, ← map_neg, neg_sub]
    exact Ideal.mem_map_of_mem _ (sub_rename_aeval_mem p)
  · obtain ⟨w, rfl⟩ := hloc l' hl'
    rw [deriv_coordinate_apply c φ ι hι] at ha
    have h0 : MvPolynomial.pderiv w (ρ p) = 0 :=
      (pderiv_aeval_sumElim p w).trans (hmem _ ha)
    rw [hderiv, hM' w (fun h => hne (by rw [h])) h0, map_zero, map_zero]
    exact zero_mem _

end Variables

section Logarithm

variable {k : Type*} [Field k] [CharZero k] {R : Type*} [CommRing R] [Algebra k R] {n : ℕ}
  (c : CoordinateSystem k R (Fin n)) {S : Set (Fin n)}

omit [CharZero k] in
/-- A derivation along a coordinate outside `S` preserves the ideal of those in `S`. -/
theorem deriv_mem_span_coord {l : Fin n} (hl : l ∉ S) {a : R}
    (ha : a ∈ Ideal.span (c.coord '' S)) : c.deriv l a ∈ Ideal.span (c.coord '' S) := by
  classical
  induction ha using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, hi, rfl⟩ := hz
    rw [CoordinateSystem.deriv_coord, if_neg (by rintro rfl; exact hl hi)]
    exact zero_mem _
  | zero => simp
  | add z w _ _ hz hw => rw [map_add]; exact add_mem hz hw
  | smul b z hz' hz =>
    rw [smul_eq_mul, Derivation.leibniz]
    exact add_mem (Submodule.smul_mem _ b hz) (Ideal.mul_mem_right _ _ hz')

variable {σ : Type*} [Fintype σ] {F : MvPolynomial σ k} (hF : F ≠ 0) {A : Type*} [CommRing A]
  [Algebra (MvPolynomial σ k) A] [IsLocalization.Away F A] [Algebra k A]
  [IsScalarTower k (MvPolynomial σ k) A] (δ : σ → Derivation k A A)
  (hδ : ∀ v p, δ v (algebraMap (MvPolynomial σ k) A p) = algebraMap _ A (MvPolynomial.pderiv v p))
  (π : R →ₐ[k] A) (hπ : ∀ a, π a = 0 ↔ a ∈ Ideal.span (c.coord '' S))
  (D : σ → Derivation k R R) (hD : ∀ v a, π (D v a) = δ v (π a)) {l : Fin n} (hl : l ∉ S)

omit [CharZero k] [Fintype σ] [Algebra (MvPolynomial σ k) A] [IsLocalization.Away F A]
  [IsScalarTower k (MvPolynomial σ k) A] in
include hπ hD in
/-- Derivatives on the subspace of a function killed along the coordinates other than the `l`th. -/
theorem derivation_apply_of_deriv_mem {a : R}
    (ha : ∀ j, j ∉ S → j ≠ l → c.deriv j a ∈ Ideal.span (c.coord '' S)) (v : σ) :
    δ v (π a) = δ v (π (c.coord l)) * π (c.deriv l a) := by
  classical
  have h : D v a = ∑ j, D v (c.coord j) * c.deriv j a :=
    (Derivation.congr_fun (c.derivation_eq_sum (D v)) a).trans (by
      change Derivation.coeFnAddMonoidHom (∑ j, D v (c.coord j) • c.deriv j) a = _
      simp [Derivation.coeFnAddMonoidHom, smul_eq_mul])
  rw [← hD, h, map_sum, Finset.sum_eq_single l, map_mul, hD]
  · intro j _ hj
    rw [map_mul]
    by_cases hjS : j ∈ S
    · rw [hD, (hπ _).2 (Ideal.subset_span ⟨j, hjS, rfl⟩), map_zero, zero_mul]
    · rw [(hπ _).2 (ha j hjS hj), mul_zero]
  · simp

include hF hδ hπ hD hl in
/-- **The logarithmic equation on a coordinate subspace.** If the unit coordinate `g` restricts to
a non-constant polynomial, a function killed modulo the ideal by the other derivatives and by
`∂ g ∂` along `g` is a constant modulo it. -/
theorem exists_sub_algebraMap_mem {g : Rˣ} (hg : c.coord l = g) {G : MvPolynomial σ k}
    (hG : ∀ r, G ≠ MvPolynomial.C r) (hgG : π g = algebraMap (MvPolynomial σ k) A G) (a : R)
    (ha : ∀ j, j ∉ S → j ≠ l → c.deriv j a ∈ Ideal.span (c.coord '' S))
    (hla : c.deriv l (g * c.deriv l a) ∈ Ideal.span (c.coord '' S)) :
    ∃ r : k, a - algebraMap k R r ∈ Ideal.span (c.coord '' S) := by
  classical
  have hga : ∀ j, j ∉ S → j ≠ l →
      c.deriv j (g * c.deriv l a) ∈ Ideal.span (c.coord '' S) := fun j hjS hj => by
    rw [Derivation.leibniz, ← hg, CoordinateSystem.deriv_coord, if_neg hj, smul_zero, add_zero,
      smul_eq_mul, c.deriv_commute]
    exact Ideal.mul_mem_left _ _ (deriv_mem_span_coord c hl (ha j hjS hj))
  have hconst : ∀ v, δ v (π (g * c.deriv l a)) = 0 := fun v => by
    rw [derivation_apply_of_deriv_mem c δ π hπ D hD hga v, (hπ _).2 hla, mul_zero]
  obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_derivation_eq_zero hF δ hδ hconst
  have hlog : r = 0 := eq_zero_of_mul_derivation_eq hF δ hδ hG fun v => by
    rw [derivation_apply_of_deriv_mem c δ π hπ D hD ha v, hg, hgG, hδ, Algebra.smul_def, ← hr,
      map_mul, hgG]
    ring
  have hu : IsUnit (π (g : R)) := g.isUnit.map π
  rw [hlog, map_zero, map_mul, hu.mul_right_eq_zero] at hr
  obtain ⟨r', hr'⟩ := exists_algebraMap_eq_of_derivation_eq_zero hF δ hδ (a := π a) fun v => by
    rw [derivation_apply_of_deriv_mem c δ π hπ D hD ha v, hr, mul_zero]
  exact ⟨r', (hπ _).1 (by rw [map_sub, AlgHom.commutes, hr', sub_self])⟩

end Logarithm

end LanglandsSatake
