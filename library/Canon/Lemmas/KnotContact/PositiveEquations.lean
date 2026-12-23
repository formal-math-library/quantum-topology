/-
Capping operators and the equations that carry their orientations.
-/
import Canon.Lemmas.KnotContact.FramedCapping
import Canon.Lemmas.KnotContact.PositiveForms
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SolutionSpace
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Invariants

/-!
# Positive equations

Equations that carry the orientation of a capping operator frame it, and conversely equations that
frame an operator orient it.

## Main definition

* `KnotContact.CappingOperator.framed`: a capping operator with positive equations.

## Main results

* `KnotContact.CappingOperator.IsPositive.isFraming`: positive equations frame the operator.
* `KnotContact.FramedCapping.exists_framed_eq`: equations orient the operator.
-/

noncomputable section

namespace KnotContact

open SingularInstanton

variable {K : SpaceKnot}

variable {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec} {r : Vec}

/-- The solutions are the elements of the span. -/
theorem mem_halfPlaneSolutions {ξ : ℂ → Vec} : ξ ∈ halfPlaneSolutions F B r ↔
    ξ ∈ discSections (Fin.elim0 : Fin 0 → ℝ) F r ∧
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ = 0 := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem ξ h => exact h
  | zero => exact ⟨(discSectionSpace _ F r).zero_mem, dbarOperator_zero⟩
  | add ξ η _ _ hξ hη =>
    exact ⟨(discSectionSpace _ F r).add_mem hξ.1 hη.1,
      by rw [dbarOperator_add hξ.1.2.1 hη.1.2.1, hξ.2, hη.2, add_zero]⟩
  | smul a ξ _ hξ =>
    exact ⟨(discSectionSpace _ F r).smul_mem a hξ.1,
      by rw [dbarOperator_smul hξ.1.2.1, hξ.2, smul_zero]⟩

/-- Equations frame an operator with one end if it is onto and they are coordinates of the
solutions. -/
theorem isFraming_iff_bijective {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ}
    (hQ : ∀ i, Q i ∈ discForms (Fin.elim0 : Fin 0 → ℝ)) : Border.IsFraming
      (⟨0, n, Fin.elim0, fun ξ i => Q i ξ, 0⟩ : Border (ℂ → Vec) (ℂ → Vec))
      (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B) (discSections (Fin.elim0 : Fin 0 → ℝ) F r)
      (discTargets (Fin.elim0 : Fin 0 → ℝ)) (discForms (Fin.elim0 : Fin 0 → ℝ)) ↔
    (∀ f ∈ discTargets (Fin.elim0 : Fin 0 → ℝ), ∃ ξ ∈ discSections (Fin.elim0 : Fin 0 → ℝ) F r,
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ = f) ∧
      Function.Bijective fun (ξ : halfPlaneSolutions F B r) i => Q i ξ := by
  have hD : IsLinearMap ℝ fun ξ : discSectionSpace (Fin.elim0 : Fin 0 → ℝ) F r =>
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ :=
    ⟨fun ξ η => dbarOperator_add ξ.2.2.1 η.2.2.1, fun a ξ => dbarOperator_smul ξ.2.2.1 a⟩
  refine (isFraming_iff_isSpanning (T0 := discTargetSpace (Fin.elim0 : Fin 0 → ℝ)) hD
    (fun q => isLinearMap_discForm) hQ).trans (and_congr ⟨fun h f hf => ?_,
      fun h => ⟨fun j => j.elim0, fun f hf => ?_, fun p _ => Subsingleton.elim _ _⟩⟩ ?_)
  · obtain ⟨ξ, hξ, p, hp⟩ := h.exists_eq f hf
    exact ⟨ξ, hξ, by simpa using hp⟩
  · obtain ⟨ξ, hξ, hp⟩ := h f hf
    exact ⟨ξ, hξ, 0, by simpa using hp⟩
  · rw [Function.bijective_iff_existsUnique]
    refine forall_congr' fun y => ?_
    have h (ξ : ℂ → Vec) : ξ ∈ preimageSpan hD (Fin.elim0 : Fin 0 → ℂ → Vec) ↔
        ξ ∈ halfPlaneSolutions F B r := by
      rw [mem_preimageSpan, mem_halfPlaneSolutions]
      refine and_congr_right fun _ => ?_
      simp
    simp only [h]
    exact ⟨fun ⟨ξ, hξ, hu⟩ => ⟨⟨ξ, hξ.1⟩, hξ.2, fun η hη => Subtype.ext (hu η ⟨η.2, hη⟩)⟩,
      fun ⟨ξ, hξ, hu⟩ => ⟨ξ, ⟨ξ.2, hξ⟩, fun η hη => congrArg Subtype.val (hu ⟨η, hη.1⟩ hη.2)⟩⟩

variable {J : Phase → Phase →L[ℝ] Phase} {c : ReebChord K}

namespace CappingOperator

variable {C : CappingOperator J c} {Q : Fin (c.degree + 2) → (ℂ → Vec) → ℝ}

/-- The values of equations on the solutions. -/
private theorem apply_eq_mulVec (hQ : ∀ i, Q i ∈ discForms (Fin.elim0 : Fin 0 → ℝ))
    (b : Module.Basis (Fin (c.degree + 2)) ℝ
      (halfPlaneSolutions C.frame C.potential (radialVector J c)))
    (ξ : halfPlaneSolutions C.frame C.potential (radialVector J c)) :
    (fun i => Q i ξ) = (Matrix.of fun i j => Q i (b j)).mulVec (b.equivFun ξ) := by
  funext i
  let L : _ →ₗ[ℝ] ℝ := (isLinearMap_discForm (hQ i)).mk' _ ∘ₗ
    (halfPlaneSolutions C.frame C.potential (radialVector J c)).subtype
  calc L ξ = L (∑ k, b.equivFun ξ k • b k) := by rw [b.sum_equivFun]
    _ = ∑ k, L (b k) * b.equivFun ξ k := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- Equations are positive if they have a positive determinant on one oriented basis. -/
theorem isPositive_of_basis (hQ : ∀ i, Q i ∈ discForms (Fin.elim0 : Fin 0 → ℝ))
    {b : Module.Basis (Fin (c.degree + 2)) ℝ
      (halfPlaneSolutions C.frame C.potential (radialVector J c))}
    (hb : b.orientation = C.orientation) (h : 0 < (Matrix.of fun i j => Q i (b j)).det) :
    C.IsPositive Q := by
  refine ⟨hQ, fun b' hb' => ?_⟩
  rw [show (Matrix.of fun i j => Q i (b' j)) = (Matrix.of fun i j => Q i (b j)) * b.toMatrix b' from
    Matrix.ext fun i j => congrFun (apply_eq_mulVec hQ b (b' j)) i, Matrix.det_mul]
  exact mul_pos h ((b.orientation_eq_iff_det_pos b').1 (hb.trans hb'.symm))

/-- Positive equations frame the operator. -/
theorem IsPositive.isFraming (hQ : C.IsPositive Q) : Border.IsFraming
    (⟨0, c.degree + 2, Fin.elim0, fun ξ i => Q i ξ, 0⟩ : Border (ℂ → Vec) (ℂ → Vec))
    (dbarOperator (Fin.elim0 : Fin 0 → ℝ) C.potential)
    (discSections (Fin.elim0 : Fin 0 → ℝ) C.frame (radialVector J c))
    (discTargets (Fin.elim0 : Fin 0 → ℝ)) (discForms (Fin.elim0 : Fin 0 → ℝ)) := by
  obtain ⟨b, hb⟩ := C.exists_basis
  have hu : IsUnit (Matrix.of fun i j => Q i (b j)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hQ.2 b hb).ne')
  refine (isFraming_iff_bijective hQ.1).2 ⟨C.surjective, ?_⟩
  rw [funext (apply_eq_mulVec hQ.1 b)]
  exact ⟨(Matrix.mulVec_injective_iff_isUnit.2 hu).comp b.equivFun.injective,
    (Matrix.mulVec_surjective_iff_isUnit.2 hu).comp b.equivFun.surjective⟩

/-- A capping operator with positive equations. -/
def framed (C : CappingOperator J c) {Q : Fin (c.degree + 2) → (ℂ → Vec) → ℝ}
    (hQ : C.IsPositive Q) : FramedCapping J c where
  __ := C
  forms := Q
  isFraming := hQ.isFraming

end CappingOperator

/-- **Equations orient the operator.** -/
theorem FramedCapping.exists_framed_eq (E : FramedCapping J c) :
    ∃ (C : CappingOperator J c) (hQ : C.IsPositive E.forms), C.framed hQ = E := by
  have hQ := E.isFraming.2.1
  obtain ⟨h1, h2⟩ := (isFraming_iff_bijective hQ).1 E.isFraming
  let e := LinearEquiv.ofBijective (LinearMap.pi fun i => (isLinearMap_discForm (hQ i)).mk' _ ∘ₗ
    (halfPlaneSolutions E.frame E.potential (radialVector J c)).subtype) h2
  let b := Module.Basis.ofEquivFun e
  let C : CappingOperator J c := { E with
    orientation := b.orientation
    surjective := h1
    finrank_eq := by rw [e.finrank_eq, Module.finrank_fin_fun] }
  have hb : (Matrix.of fun i j => E.forms i (b j)) = 1 := by
    ext i j
    rw [Matrix.of_apply, Module.Basis.coe_ofEquivFun]
    refine (congrFun (e.apply_symm_apply (Pi.single j 1)) i).trans ?_
    simp [Matrix.one_apply, Pi.single_apply]
  exact ⟨C, CappingOperator.isPositive_of_basis (b := b) hQ rfl
    (by rw [hb, Matrix.det_one]; exact one_pos), rfl⟩

end KnotContact

end
