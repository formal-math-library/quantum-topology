import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.MooreEquivalence
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MoorePoints.Points
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.SphereClasses

/-!
# Classes of cycles without faces

A degree-zero cycle of `R ⊗ Ω(Δⁿ)` without faces is, up to one that is Moore null, a cycle of
degree `n` of `R` times the class of the simplex relative to its boundary, and such a multiple is
Moore null only when its coefficient is a boundary.

## Main results

* `LanglandsSpectral.exists_class_sub_isMooreNull`
* `LanglandsSpectral.exists_primitive_of_isMooreNull`
-/

universe u

open CategoryTheory Simplicial Opposite DirectSum DerivedGeometry
open DerivedGeometry.PolynomialForm (formsTensor relativeClass relativeLift)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- A degree-zero cycle as an element of the forms. -/
abbrev cycleElt {d : SimplexCategoryᵒᵖ} (x : (additiveGroups (cycleAlgebra R)).obj d) :
    (formsAlg R d).carrier :=
  Subtype.val (x : CommDGAlgCat.zeroCycles ((tensorForms R).obj d))

/-- An element of degree zero without differential, as a cycle. -/
abbrev cycleOfElt {d : SimplexCategoryᵒᵖ} (x : (formsAlg R d).carrier)
    (hx : x ∈ (formsAlg R d).deg 0) (hdx : (formsAlg R d).d x = 0) :
    (additiveGroups (cycleAlgebra R)).obj d :=
  (⟨x, hx, hdx⟩ : CommDGAlgCat.zeroCycles ((tensorForms R).obj d))

/-- A cycle has degree zero. -/
theorem cycleElt_mem {d : SimplexCategoryᵒᵖ} (x : (additiveGroups (cycleAlgebra R)).obj d) :
    cycleElt x ∈ (formsAlg R d).deg 0 :=
  (Subtype.property (x : CommDGAlgCat.zeroCycles ((tensorForms R).obj d))).1

/-- A cycle has no differential. -/
theorem d_cycleElt {d : SimplexCategoryᵒᵖ} (x : (additiveGroups (cycleAlgebra R)).obj d) :
    (formsAlg R d).d (cycleElt x) = 0 :=
  (Subtype.property (x : CommDGAlgCat.zeroCycles ((tensorForms R).obj d))).2

/-- A cycle is determined by its form. -/
theorem cycleElt_injective {d : SimplexCategoryᵒᵖ} :
    Function.Injective (cycleElt : (additiveGroups (cycleAlgebra R)).obj d → _) :=
  fun _ _ h => Subtype.ext (p := fun z => z ∈ CommDGAlgCat.zeroCycles ((tensorForms R).obj d)) h

/-- Faces of cycles are pullbacks of forms. -/
theorem cycleElt_δ {n : ℕ} (j : Fin (n + 2))
    (x : (additiveGroups (cycleAlgebra R)) _⦋n + 1⦌) :
    cycleElt ((additiveGroups (cycleAlgebra R)).δ j x) =
      (formsAlgMap R (SimplexCategory.δ j).op).toAlgHom (cycleElt x) :=
  rfl

variable [Algebra ℚ k]

/-- **A cycle without faces is a multiple of the class, up to a null one.** -/
theorem exists_class_sub_isMooreNull {n : ℕ} (z : (additiveGroups (cycleAlgebra R)) _⦋n⦌)
    (hz : HasNoFaces z) :
    ∃ c ∈ R.obj.deg (n : ℤ), R.obj.d c = 0 ∧
      ∀ z' : (additiveGroups (cycleAlgebra R)) _⦋n⦌,
        cycleElt z' = formTerm R n c (relativeClass k n) → IsMooreNull (z - z') := by
  have hno : HasNoFaces (A := formsTensor k R.obj.carrier)
      (formsCoefficients R n (cycleElt z)) := by
    cases n with
    | zero => trivial
    | succ m =>
      refine (hasNoFaces_formsCoefficients_iff (cycleElt z)).2 fun l => ?_
      rw [← cycleElt_δ, hz l]
      rfl
  obtain ⟨c, w, hdc, hw, e⟩ := PolynomialForm.exists_class_add_boundary
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d R.obj.d_d hno
    (by rw [← formsCoefficients_d, d_cycleElt, map_zero])
  have hc : R.obj.d (decompose R.obj.deg c (n : ℤ) : R.obj.carrier) = 0 := by
    rw [CommDGAlgCat.d_decompose, hdc, decompose_zero]; rfl
  have er : cycleElt z = formTerm R n c (relativeClass k n) +
      (formsAlg R (op ⦋n⦌)).d ((formsCoefficients R n).symm w) := by
    refine (formsCoefficients R n).injective ?_
    rw [e, map_add, formsCoefficients_formTerm, formsCoefficients_d, LinearEquiv.apply_symm_apply]
  obtain ⟨v, hv, hv₀, hvj⟩ := exists_faceZero_preimage_degreeOne hw
  refine ⟨_, (decompose R.obj.deg c (n : ℤ)).2, hc, fun z' hz' => ?_⟩
  refine ⟨cycleOfElt ((formsAlg R (op ⦋n + 1⦌)).d v)
    (by simpa using (formsAlg R (op ⦋n + 1⦌)).d_mem hv) ((formsAlg R _).d_d v),
    cycleElt_injective ?_, fun j hj => cycleElt_injective ?_⟩
  · rw [cycleElt_δ]
    show (formsAlgMap R _).toAlgHom ((formsAlg R _).d v) = cycleElt z - cycleElt z'
    rw [(formsAlgMap R _).map_d, hv₀, hz', eq_formTerm_relativeClass_add (cycleElt_mem z) er]
    exact (add_sub_cancel_left _ _).symm
  · rw [cycleElt_δ]
    show (formsAlgMap R _).toAlgHom ((formsAlg R _).d v) = 0
    rw [(formsAlgMap R _).map_d, hvj j hj, map_zero]

/-- **A multiple of the class is null only when the coefficient is a boundary.** -/
theorem exists_primitive_of_isMooreNull {n : ℕ} {c : R.obj.carrier} (hc : c ∈ R.obj.deg (n : ℤ))
    (hdc : R.obj.d c = 0) {z : (additiveGroups (cycleAlgebra R)) _⦋n⦌}
    (hz : cycleElt z = formTerm R n c (relativeClass k n)) (h : IsMooreNull z) :
    ∃ b ∈ R.obj.deg ((n : ℤ) + 1), R.obj.d b = c := by
  obtain ⟨y, hy₀, hy⟩ := h
  let D := formTerm R (n + 1) c (relativeLift k n) - cycleElt y
  have hD : HasNoFaces (A := formsTensor k R.obj.carrier) (formsCoefficients R (n + 1) D) := by
    refine (hasNoFaces_formsCoefficients_iff D).2 fun l => ?_
    rw [map_sub, formsAlgMap_δ_formTerm, ← cycleElt_δ]
    by_cases hl : l = 0
    · subst hl
      rw [PolynomialForm.pullback_zero_relativeLift, hy₀, hz, sub_self]
    · rw [PolynomialForm.pullback_relativeLift_of_ne k hl, hy l hl, formTerm_zero]
      exact sub_self _
  have hp : R.obj.d (CommDGAlgCat.degreeSign R c) = 0 := by
    rw [← neg_eq_zero, ← CommDGAlgCat.degreeSign_d, hdc, map_zero]
  obtain ⟨b, hb⟩ := PolynomialForm.exists_primitive_of_class
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d R.obj.d_d hp hD (by
      rw [← formsCoefficients_d, map_sub, d_cycleElt, sub_zero, d_formTerm, hdc,
        PolynomialForm.d_relativeLift, map_add, formsCoefficients_formTerm,
        formsCoefficients_formTerm, TensorProduct.zero_tmul, zero_add])
  refine ⟨(decompose R.obj.deg (-CommDGAlgCat.degreeSign R b) ((n : ℤ) + 1) : R.obj.carrier),
    Subtype.prop _, ?_⟩
  rw [CommDGAlgCat.d_decompose, map_neg, ← CommDGAlgCat.degreeSign_d, ← hb,
    CommDGAlgCat.degreeSign_degreeSign, add_sub_cancel_right, decompose_of_mem_same _ hc]

end LanglandsSpectral

end
