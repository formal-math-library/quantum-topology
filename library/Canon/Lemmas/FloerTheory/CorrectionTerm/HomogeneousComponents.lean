/-
Lemmas only: the homogeneous components of a class of a graded complex with levels.
-/
import Canon.Lemmas.HeegaardFloer.TowerImage

/-!
# Homogeneous components

For coefficients that lower the degree by one the homology of each flavour is the direct sum of
its pieces, so every class has a component in each degree.  Components are additive, commute with
scalars and move down by two under `U`.  When `U` acts bijectively, as on the flavour `∞`, every
homogeneous class is a power of `U` times a homogeneous one.

## Main definitions

* `FloerTheory.CorrectionTerm.component H f n`: the component of degree `n`.

## Main results

* `FloerTheory.CorrectionTerm.component_pow_smul`: components under the powers of `U`.
* `FloerTheory.CorrectionTerm.exists_sum_component`: a class is the sum of finitely many components.
* `FloerTheory.CorrectionTerm.exists_mem_piece_pow_smul_eq`: homogeneous division by `U` on `∞`.
-/

open scoped Polynomial DirectSum
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
open FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels

noncomputable section

namespace FloerTheory.CorrectionTerm

variable {R : Type*} [CommRing R] {G : Type*} [Finite G] {c : G → G → ℤ → R} {M : G → ℤ}

/-- The classes of degree `n` of a flavour. -/
abbrev piece (c : G → G → ℤ → R) (M : G → ℤ) (f : Flavour) (n : ℤ) :
    AddSubgroup (levelHomology c f.levels) :=
  homologyPiece (lowerLevel R G f.levels) (levelDifferential c f.levels) (levelDegree M) n

variable (H : IsGradedBy c M)

/-- A class as the family of its homogeneous parts. -/
def decomposition (f : Flavour) :
    (⨁ k, piece c M f k) ≃+ levelHomology c f.levels :=
  AddEquiv.ofBijective (DirectSum.coeAddMonoidHom (piece c M f)) (isInternal_piece H f)

/-- The component of degree `n` of a class. -/
def component (f : Flavour) (n : ℤ) :
    levelHomology c f.levels →+ levelHomology c f.levels :=
  (piece c M f n).subtype.comp <|
    (DFinsupp.evalAddMonoidHom n : (⨁ k, piece c M f k) →+ piece c M f n).comp
      (decomposition H f).symm.toAddMonoidHom

/-- A component has its degree. -/
theorem component_mem (f : Flavour) (n : ℤ) (z : levelHomology c f.levels) :
    component H f n z ∈ piece c M f n :=
  SetLike.coe_mem _

/-- The components of a homogeneous class. -/
theorem component_of_mem (f : Flavour) {m n : ℤ} {z : levelHomology c f.levels}
    (hz : z ∈ piece c M f m) : component H f n z = if m = n then z else 0 := by
  classical
  have e : (decomposition H f).symm z = DirectSum.of (fun k => piece c M f k) m ⟨z, hz⟩ :=
    (AddEquiv.symm_apply_eq _).2 (DirectSum.coeAddMonoidHom_of (piece c M f) m ⟨z, hz⟩).symm
  simp only [component, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, e]
  by_cases h : m = n
  · subst h
    rw [if_pos rfl]
    exact congrArg Subtype.val (DirectSum.of_eq_same (β := fun k => piece c M f k) m ⟨z, hz⟩)
  · rw [if_neg h]
    exact congrArg Subtype.val
      (DirectSum.of_eq_of_ne (β := fun k => piece c M f k) m n ⟨z, hz⟩ (Ne.symm h))

include H in
/-- A class is a sum of finitely many homogeneous classes. -/
theorem exists_sum_piece (f : Flavour) (z : levelHomology c f.levels) :
    ∃ (s : Finset ℤ) (y : ℤ → levelHomology c f.levels),
      (∀ j, y j ∈ piece c M f j) ∧ ∑ j ∈ s, y j = z :=
  exists_sum_homogeneous (H.commute f) (H.lowersByOne f.levels) z

include H in
/-- Two additive maps on a flavour that agree on homogeneous classes are equal. -/
theorem ext_homogeneous (f : Flavour) {N : Type*} [AddCommGroup N]
    {φ ψ : levelHomology c f.levels →+ N} (h : ∀ m, ∀ z ∈ piece c M f m, φ z = ψ z) :
    φ = ψ := by
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨s, y, hy, rfl⟩ := exists_sum_piece H f z
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => h j _ (hy j)

include H in
/-- A power of `U` lowers the degree by twice the exponent. -/
theorem pow_smul_mem_piece (f : Flavour) {k : ℤ} {z : levelHomology c f.levels}
    (hz : z ∈ piece c M f k) (i : ℕ) :
    (X ^ i : R[X]) • z ∈ piece c M f (k - 2 * i) := by
  induction i with
  | zero => simpa using hz
  | succ i ih =>
    rw [pow_succ', mul_smul, show k - 2 * ((i + 1 : ℕ) : ℤ) = k - 2 * i - 2 by push_cast; ring]
    exact X_smul_mem_piece H f ih

include H in
/-- A monomial lowers the degree by twice the exponent. -/
theorem monomial_smul_mem_piece (f : Flavour) {k : ℤ} {z : levelHomology c f.levels}
    (hz : z ∈ piece c M f k) (r : R) (i : ℕ) :
    (C r * X ^ i : R[X]) • z ∈ piece c M f (k - 2 * i) := by
  rw [mul_smul]
  exact C_smul_mem_piece (H.commute f) r (pow_smul_mem_piece H f hz i)

/-- Monomials move the components. -/
theorem component_monomial_smul (f : Flavour) (r : R) (i : ℕ) (n : ℤ)
    (z : levelHomology c f.levels) :
    component H f n ((C r * X ^ i : R[X]) • z) =
      (C r * X ^ i : R[X]) • component H f (n + 2 * i) z := by
  refine DFunLike.congr_fun (ext_homogeneous H f
    (φ := (component H f n).comp (DistribSMul.toAddMonoidHom _ (C r * X ^ i : R[X])))
    (ψ := (DistribSMul.toAddMonoidHom _ (C r * X ^ i : R[X])).comp
      (component H f (n + 2 * i))) fun m y hy => ?_) z
  simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply]
  rw [component_of_mem H f (monomial_smul_mem_piece H f hy r i), component_of_mem H f hy]
  split_ifs with h₁ h₂ h₂
  · rfl
  · omega
  · omega
  · rw [smul_zero]

/-- Powers of `U` move the components. -/
theorem component_pow_smul (f : Flavour) (i : ℕ) (n : ℤ) (z : levelHomology c f.levels) :
    component H f n ((X ^ i : R[X]) • z) = (X ^ i : R[X]) • component H f (n + 2 * i) z := by
  simpa using component_monomial_smul H f 1 i n z

/-- A class is the sum of finitely many of its components. -/
theorem exists_sum_component (f : Flavour) (z : levelHomology c f.levels) :
    ∃ s : Finset ℤ, ∑ n ∈ s, component H f n z = z := by
  classical
  obtain ⟨s, y, hy, rfl⟩ := exists_sum_piece H f z
  refine ⟨s, Finset.sum_congr rfl fun n hn => ?_⟩
  rw [map_sum, Finset.sum_eq_single_of_mem n hn fun j _ hj => ?_]
  · rw [component_of_mem H f (hy n), if_pos rfl]
  · rw [component_of_mem H f (hy j), if_neg hj]

include H in
/-- **Homogeneous division by `U` on `∞`.** -/
theorem exists_mem_piece_pow_smul_eq {k : ℤ} {h : levelHomology c Flavour.infinity.levels}
    (hh : h ∈ piece c M .infinity k) (i : ℕ) :
    ∃ h' ∈ piece c M .infinity (k + 2 * i), (X ^ i : R[X]) • h' = h := by
  have hsurj : ∀ i : ℕ, ∀ z : levelHomology c Flavour.infinity.levels,
      ∃ z', (X ^ i : R[X]) • z' = z := fun i => by
    induction i with
    | zero => exact fun z => ⟨z, by rw [pow_zero, one_smul]⟩
    | succ i ih =>
      intro z
      obtain ⟨z₁, hz₁⟩ := ih z
      obtain ⟨z₂, hz₂⟩ := (X_smul_bijective_infinity H.finite H.eq_zero_of_neg).2 z₁
      exact ⟨z₂, by rw [pow_succ, mul_smul, ← hz₁]; exact congrArg _ hz₂⟩
  obtain ⟨z, hz⟩ := hsurj i h
  refine ⟨component H .infinity (k + 2 * i) z, component_mem H _ _ _, ?_⟩
  rw [← component_pow_smul, hz, component_of_mem H _ hh, if_pos rfl]

end FloerTheory.CorrectionTerm

end
