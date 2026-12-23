import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Morphism
import Canon.Lemmas.ClassicalLanglands.LocalFrame.FrameLocalization
import Canon.Lemmas.ClassicalLanglands.VectorField.Frame
import Canon.Lemmas.LanglandsStatement.Semipurity.ChartBasicOpen
import Canon.Lemmas.LanglandsStatement.Semipurity.ChartBound
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lattices and minors of vector fields on a smaller open

Vector fields have order at most one in every coordinate system. Lattices stable under vector
fields on an affine open restrict to lattices on its basic opens, and where some functions show
the fields to be independent, the maximal minors of their matrix in any coordinates generate the
unit ideal.

## Main results

* `Semipurity.span_minors_eq_top`
* `Semipurity.isLatticeModule_basicOpen`
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry ClassicalLanglands
  LanglandsStatement

noncomputable section

namespace Semipurity

/-- If a matrix times another has unit determinant, its maximal minors generate the unit ideal. -/
theorem span_minors_eq_top {A : Type*} [CommRing A] {d n : ℕ} (M : Matrix (Fin d) (Fin n) A)
    (N : Matrix (Fin n) (Fin d) A) (h : IsUnit (M * N).det) :
    Ideal.span (Set.range fun S : Fin d ↪ Fin n => (M.submatrix id S).det) = ⊤ := by
  classical
  by_contra hne
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
  let : Field (A ⧸ p) := Ideal.Quotient.field p
  let φ := Ideal.Quotient.mk p
  let M' := M.map φ
  have hsurj : Function.Surjective M'.mulVec := by
    intro y
    have hu : IsUnit (M' * N.map φ).det := by
      rw [show M' * N.map φ = (M * N).map φ from Matrix.map_mul.symm]
      exact (RingHom.map_det φ (M * N)) ▸ h.map φ
    exact ⟨(N.map φ).mulVec ((M' * N.map φ)⁻¹.mulVec y), by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
        Matrix.one_mulVec]⟩
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' (A ⧸ p) M'.col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have htop : Submodule.span (A ⧸ p) (Set.range (M'.col ∘ a)) = ⊤ := by
    rw [hsp, ← Matrix.range_mulVecLin]
    exact LinearMap.range_eq_top.2 hsurj
  have hcard : Fintype.card κ = d := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk hli htop.ge)
    simpa using this.symm
  let e : Fin d ≃ κ := ((Fintype.equivFinOfCardEq hcard).symm)
  let S : Fin d ↪ Fin n := e.toEmbedding.trans ⟨a, ha⟩
  have hu : IsUnit ((M.submatrix id S).map φ) :=
    Matrix.linearIndependent_cols_iff_isUnit.1 (hli.comp e e.injective)
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hu
  exact hu.ne_zero (Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨S, rfl⟩)))

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens}

omit [CharZero k] in
/-- A vector field has order at most one on every open. -/
theorem isDifferentialOperatorLE_vectorField (P : vectorFields X U)
    (V : {V : X.left.Opens // V ≤ U}) : IsDifferentialOperatorLE Γ(X.left, V.1) 1 (P.1.1 V) := by
  intro a b m
  simp only [scalarCommutator_apply, smul_eq_mul]
  rw [vectorFields_leibniz P V a (b * m), vectorFields_leibniz P V a m]
  ring

/-- A vector field has order less than two in every frame of coordinates. -/
theorem vectorField_mem_orderLT (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (P : vectorFields X U) :
    P.1 ∈ (differentialFrameOn X hU c).orderLT 2 := by
  rw [show P.1 = (AlgEquiv.ofBijective (evalOperators X hU.isCompact)
    (evalOperators_bijective X hU c)).symm.toRingEquiv (evalOperators X hU.isCompact P.1) from
      ((AlgEquiv.ofBijective (evalOperators X hU.isCompact)
        (evalOperators_bijective X hU c)).symm_apply_apply P.1).symm]
  refine (DifferentialFrame.map_mem_orderLT_iff (Φ := c.differentialFrame)
    (Ψ := differentialFrameOn X hU c) _ (fun _ => rfl) fun _ => rfl).2 ?_
  exact c.mem_orderLT_differentialFrame_iff.2 (isDifferentialOperatorLE_vectorField P ⟨U, le_rfl⟩)

omit [CharZero k] in
/-- The derivation of a restricted vector field on a restricted function. -/
theorem vectorFieldDerivation_restrict {V : X.left.Opens} (h : V ≤ U) (P : vectorFields X U)
    (a : Γ(X.left, U)) :
    vectorFieldDerivation (restrictVectorField h P) (restrictSections X h a) =
      restrictSections X h (vectorFieldDerivation P a) :=
  (P.1.2.1 ⟨U, le_rfl⟩ ⟨V, h⟩ h a).symm

omit [CharZero k] in
/-- Lattices stable under vector fields restrict to basic opens. -/
theorem isLatticeModule_basicOpen {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsChartModule U M) (hU : IsAffineOpen U) {d : ℕ}
    {v : Fin d → vectorFields X U}
    (hlat : IsLatticeModule (functionOperators X U) (fun a => (v a).1) ((sectionsAt U).obj M))
    {W : X.left.Opens} (g : Γ(X.left, U)) (hW : W = X.left.basicOpen g) (hWU : W ≤ U) :
    IsLatticeModule (functionOperators X W) (fun a => (restrictVectorField hWU (v a)).1)
      ((sectionsAt W).obj M) := by
  classical
  subst hW
  let W := X.left.basicOpen g
  refine ⟨(hM.basicOpen hU g).2, fun s => ?_⟩
  choose j t ht using exists_lift_of_isLocalizingOn U hM.1 g
  choose inv hinv using exists_mul_pow_restrictSections_eq_one hU g
  obtain ⟨r, m, hs, hm⟩ := hlat.2 (s.image t)
  let res : (sectionsAt U).obj M →+ (sectionsAt W).obj M := restrictModule X M hWU
  let m' : Fin r → (sectionsAt W).obj M := fun a => res (m a)
  have key : ∀ y ∈ (combination (functionOperators X U) m).range,
      res y ∈ (combination (functionOperators X W) m').range := by
    rintro _ ⟨c, rfl⟩
    refine ⟨fun a => restrictSections X hWU (c a), ?_⟩
    rw [combination_apply, combination_apply]
    refine Eq.trans ?_ (map_sum res _ _).symm
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Eq.trans (congrArg (· • res (m a)) (restrictOperators_mulOn hWU (c a)).symm)
      (restrictModule_smul X M hWU (mulOn X U (c a)) (m a)).symm
  refine ⟨r, m', fun y hy => ?_, fun a b => ?_⟩
  · have h := smul_mem_range_combination (functionOperators X W) (inv (j y))
      (key _ (hs _ (Finset.mem_image_of_mem t hy)))
    have e : functionOperators X W (inv (j y)) • res (t y) = y := by
      refine (congrArg (mulOn X W (inv (j y)) • ·) (ht y)).trans ?_
      refine (mulOn_smul_smul W _ _ y).trans ?_
      rw [hinv, map_one]
      exact one_smul _ (show sectionsModule X M W from y)
    exact e ▸ h
  · exact (restrictModule_smul X M hWU (v a).1 (m b)) ▸ key _ (hm a b)

end Semipurity
