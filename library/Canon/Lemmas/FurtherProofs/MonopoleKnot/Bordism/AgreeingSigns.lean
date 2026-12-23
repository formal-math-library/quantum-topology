/-
The orientations of diffeomorphic bordisms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.BordismSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Diffeomorphism

/-!
# Orientations of diffeomorphic bordisms

A diffeomorphism of bordisms carries the orientation of the operators on one-forms to that of the
other bordism or to its negative.  With the same sign the orientations of the linearised monopole
equations correspond to each other, for all spin-c structures, metrics and perturbations.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.IsDiffeomorphism.exists_agreesAlong_signs`: **one sign** for
  each diffeomorphism.
* `FurtherProofs.MonopoleKnot.Bordism.agreesAlong_signs_refl`: the identity has the sign one.
-/

open scoped Manifold ContDiff
open Set Manifold

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot

/-- Homeomorphisms which agree at all points are equal. -/
private theorem eq_of_apply_eq {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {e e' : OpenPartialHomeomorph A B} (h : ∀ x, e x = e' x) (hs : e.source = univ)
    (hs' : e'.source = univ) (ht : e.target = univ) : e = e' := by
  refine OpenPartialHomeomorph.ext _ _ h (fun y => ?_) (hs.trans hs'.symm)
  have h1 : e' (e.symm y) = y := (h _).symm.trans (e.right_inv (ht ▸ mem_univ y))
  exact (e'.left_inv (hs' ▸ mem_univ _)).symm.trans (congrArg e'.symm h1)

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {X X' : Bordism Y Y'}
  {i : OpenPartialHomeomorph X.Space X'.Space}

namespace IsDiffeomorphism

/-- The orientations of the operators on forms agree up to a sign. -/
private theorem exists_agreesAlong_forms (h : X.IsDiffeomorphism X' i) :
    ∃ ε : ℤˣ, X'.forms.AgreesAlong X.forms i ε := by
  have hX (X : Bordism Y Y') : X.frame.IsIdentification X.frame (.refl X.Space) :=
    MetricFrame.isIdentification_refl_iff.2 rfl
  obtain ⟨K, hK⟩ := h.exists_isEquivalence (hX X) (hX X') ℝ
  obtain ⟨r, hr, h1, h2⟩ := h.exists_map_eq
  refine FormSigns.exists_agreesAlong_of_formClass X'.lateEnds.isEndSystem hK
    X.lateEnds.isEndSystem (σ := fun k => .refl _)
    (fun _ => MetricFrame.isIdentification_refl_iff.2 rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (R := r) ?_ operators_forms (operators_forms.trans (congrArg _ (funext fun k =>
      (MetricFrame.FormTerm.pull_refl _ _).symm)))
  rintro (k | k) p hp
  · refine (congrArg i (X.lateEnds_map_inl k p)).trans (Eq.trans ?_ (X'.lateEnds_map_inl k p).symm)
    exact h1 k _ (by linarith [hp.trans_eq (neg_one_mul p.1)])
  · refine (congrArg i (X.lateEnds_map_inr k p)).trans (Eq.trans ?_ (X'.lateEnds_map_inr k p).symm)
    exact h2 k _ (by linarith [hp.trans_eq (one_mul p.1)])

/-- The orientations of the operators on forms over two models agree up to a sign, along
diffeomorphisms which are the identity on the ends. -/
private theorem exists_agreesAlong_modelForms {N : ∀ i, (Y i).FloerData}
    {N' : ∀ i, (Y' i).FloerData} {X₁ X₂ : Bordism Y Y'}
    {i₁ : OpenPartialHomeomorph X₁.Space X.Space} {i₂ : OpenPartialHomeomorph X₂.Space X'.Space}
    {j : OpenPartialHomeomorph X₁.Space X₂.Space} (h : X₁.IsDiffeomorphism X₂ j)
    (h₁ : X₁.IsDiffeomorphism X i₁) (h₂ : X₂.IsDiffeomorphism X' i₂) (M₁ : X₁.Model N N')
    (M₂ : X₂.Model N N') (hj : ∀ k p, 0 < (Sum.elim (fun _ => -1) (fun _ => 1) k : ℝ) * p.1 →
      j (M₁.ends.map k p) = M₂.ends.map k p) :
    ∃ c : ℤˣ, (modelForms h₂ M₂).AgreesAlong (modelForms h₁ M₁) j c := by
  obtain ⟨K, hK⟩ := h.exists_isEquivalence M₁.isIdentification M₂.isIdentification ℝ
  exact FormSigns.exists_agreesAlong_of_formClass M₂.ends.isEndSystem hK M₁.ends.isEndSystem
    (σ := fun k => .refl _) (fun _ => MetricFrame.isIdentification_refl_iff.2 rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (R := 0) hj (operators_modelForms h₂ M₂)
    ((operators_modelForms h₁ M₁).trans (congrArg _ (funext fun k =>
      (MetricFrame.FormTerm.pull_refl _ _).symm)))

/-- **The orientations correspond** with the sign of the orientations of the operators on forms. -/
private theorem agreesAlong_signs (h : X.IsDiffeomorphism X' i) {ε : ℤˣ}
    (hε : X'.forms.AgreesAlong X.forms i ε) : X.signs.AgreesAlong X'.signs i ε := by
  intro X₁ X₂ i₁ i₂ h₁ h₂ N N' M₁ M₂ F η hF hi P₁ P₂ hP₁ hP₂ hc x
  have h3 := (h₁.trans h).trans h₂.symm
  have h4 : F.map = (i₁.trans i).trans i₂.symm := eq_of_apply_eq (fun x =>
    (i₂.left_inv (h₂.source_eq ▸ mem_univ _)).symm.trans (congrArg i₂.symm (hi x)))
      F.isGlobalIso.source_eq h3.source_eq F.isGlobalIso.target_eq
  rw [← h4] at h3
  have h5 : F.map.trans i₂ = i₁.trans i := eq_of_apply_eq hi (h3.trans h₂).source_eq
    (h₁.trans h).source_eq (h3.trans h₂).target_eq
  obtain ⟨c, h6⟩ := h3.exists_agreesAlong_modelForms h₁ h₂ M₁ M₂ hF.map_eq
  have hX : X'.frame.IsIdentification X'.frame (.refl X'.Space) :=
    MetricFrame.isIdentification_refl_iff.2 rfl
  have h7 := (agreesAlong_modelForms h₂ M₂).trans h6
    ((h3.trans h₂).exists_isEquivalence M₁.isIdentification hX ℝ)
  have h8 := hε.trans (agreesAlong_modelForms h₁ M₁)
    ((h₁.trans h).exists_isEquivalence M₁.isIdentification hX ℝ)
  rw [h5, mul_one] at h7
  rw [one_mul] at h8
  obtain rfl := h7.unique h8
  exact hF.isTurned_signs ((modelSigns h₂ M₂).areClassSigns isRegular_slices orientations degree_eq)
    ((modelSigns h₁ M₁).areClassSigns isRegular_slices orientations degree_eq) isRegular_slices hP₂
    hP₁ hc (fun B l => (modelSigns h₂ M₂).isMultiple isRegular_slices (modelSigns h₁ M₁) hF
      hc.transfer.isJet_iff (hc.transfer.coeFn_values l) (hc.metric_eq l) h6 fun k => .inl (B k)) x

/-- **One sign** for each diffeomorphism and all spin-c structures. -/
theorem exists_agreesAlong_signs (h : X.IsDiffeomorphism X' i) :
    ∃ ε : ℤˣ, X.signs.AgreesAlong X'.signs i ε :=
  h.exists_agreesAlong_forms.imp fun _ => h.agreesAlong_signs

end IsDiffeomorphism

/-- **The identity** has the sign one. -/
theorem agreesAlong_signs_refl (X : Bordism Y Y') :
    X.signs.AgreesAlong X.signs (.refl X.Space) 1 := by
  have h := X.isInnerDiffeomorphism_refl.toIsDiffeomorphism
  obtain ⟨ε, hε⟩ := h.exists_agreesAlong_forms
  obtain rfl := hε.eq_one
  have h1 : X.signs.AgreesAlong X.signs (.refl X.Space) (1 : ℤˣ) := h.agreesAlong_signs hε
  rwa [Units.val_one] at h1

end FurtherProofs.MonopoleKnot.Bordism
