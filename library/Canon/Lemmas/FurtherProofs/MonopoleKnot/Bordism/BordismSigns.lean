/-
One orientation of the linearised monopole equations for all spin-c structures on a bordism.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Equivalence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.LateEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.OfficialMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.UnionSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CarriedFormClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.OfficialCylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ZeroTame

/-!
# The orientation of a bordism

On a bordism the operators on one-forms with fixed complex linear limits at the ends are oriented
once for all.  For each spin-c structure, metric and perturbation the signs of the linearised
monopole equations have a normal form for this orientation.

## Main definitions

* `FurtherProofs.MonopoleKnot.FramedSlice.formLimit`: the limit of operators on forms.
* `FurtherProofs.MonopoleKnot.Bordism.forms X`: the orientation of the operators on forms.
* `FurtherProofs.MonopoleKnot.Bordism.modelForms`: the same over a model.
* `FurtherProofs.MonopoleKnot.Bordism.modelSigns`: the signs in normal form.
* `FurtherProofs.MonopoleKnot.Bordism.signs X`: **the orientations** for all spin-c structures.

## Main result

* `FurtherProofs.MonopoleKnot.Bordism.isOfficial_signs`: the signs are coherent with the
  orientations of the trajectories in monopole Floer homology.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace FramedSlice

variable (Y : FramedSlice)

/-- The metric of a datum is that of its slice.  Only the gauges are different. -/
theorem Datum.isIdentification_metric (N : Y.Datum) :
    N.toSliceDatum.metric.IsIdentification Y.metricSlice.frame (.refl Y.Slice) :=
  MetricFrame.isIdentification_refl_iff.2 rfl

instance : Nonempty Y.metricSlice.frame.FormTerm := by
  have h1 : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun y => (⟨y, Y.frame 0 y⟩ : TangentBundle (𝓡 3) Y.Slice) :=
    contMDiffOn_univ.1 (Y.isLocalFrameOn.contMDiffOn 0)
  have h2 (y : Y.Slice) : Y.frame 0 y ≠ 0 :=
    (Y.isLocalFrameOn.linearIndependent (mem_univ y)).ne_zero 0
  let D : Y.Datum := ⟨Y.frame 0, h1, h2, 0, isTame_zero h1 h2⟩
  obtain ⟨s⟩ := MetricFrame.nonempty_formTerm D.toSliceDatum.isComplexField_sliceForms
  exact ⟨s.pull (D.isIdentification_metric.symm) rfl rfl⟩

/-- The limit of the operators on forms at the ends with the slice `Y`. -/
def formLimit : Y.metricSlice.frame.FormTerm := Classical.arbitrary _

end FramedSlice

namespace Bordism

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}

/-- **The orientation of the operators on forms** over the bordism `X`. -/
def forms (X : Bordism Y Y') : FormSigns X.frame :=
  (X.lateEnds.isEndSystem.exists_formSigns fun k => (Sum.elim Y Y' k).formLimit).choose

variable {X X₁ : Bordism Y Y'} {i : OpenPartialHomeomorph X₁.Space X.Space}
  {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}

theorem operators_forms : X.forms.operators =
    X.lateEnds.isEndSystem.formClass fun k => (Sum.elim Y Y' k).formLimit :=
  (X.lateEnds.isEndSystem.exists_formSigns fun k => (Sum.elim Y Y' k).formLimit).choose_spec

variable (N N') in
/-- The limits of the operators on forms. -/
def formLimits : ∀ k, (slices N N' k).metric.FormTerm
  | .inl i => (Y i).formLimit.pull (N i).isIdentification_metric rfl rfl
  | .inr i => (Y' i).formLimit.pull (N' i).isIdentification_metric rfl rfl

/-- The orientation of the operators on forms over another metric. -/
theorem exists_modelForms (hi : X₁.IsDiffeomorphism X i) (M : X₁.Model N N') :
    ∃ o : FormSigns M.frame, o.operators = M.ends.isEndSystem.formClass (formLimits N N') ∧
      X.forms.AgreesAlong o i 1 := by
  obtain ⟨o, ho⟩ := M.ends.isEndSystem.exists_formSigns (formLimits N N')
  obtain ⟨K, h⟩ := hi.exists_isEquivalence M.isIdentification
    (MetricFrame.isIdentification_refl_iff.2 rfl) ℝ
  obtain ⟨r, hr, h1, h2⟩ := hi.exists_map_eq
  let σ : ∀ k, OpenPartialHomeomorph (slices N N' k).Slice
      (Sum.elim Y Y' k).metricSlice.Slice :=
    Sum.rec (fun i => .refl (Y i).Slice) fun i => .refl (Y' i).Slice
  have hσ (k) : (slices N N' k).metric.IsIdentification
      (Sum.elim Y Y' k).metricSlice.frame (σ k) := by
    rcases k with k | k
    exacts [(N k).isIdentification_metric, (N' k).isIdentification_metric]
  have hs (k) : (σ k).source = univ := by rcases k with k | k <;> rfl
  have ht (k) : (σ k).target = univ := by rcases k with k | k <;> rfl
  have h3 (k) : formLimits N N' k = (Sum.elim Y Y' k).formLimit.pull (hσ k) (hs k) (ht k) := by
    rcases k with k | k <;> rfl
  have h4 (k) (p : ℝ × (slices N N' k).Slice) : r < Sum.elim (fun _ => -1) (fun _ => 1) k * p.1 →
      i (M.ends.map k p) = X.lateEnds.map k (p.1, σ k p.2) := by
    rcases k with k | k
    · intro hp
      have hp : r < -1 * p.1 := hp
      rw [M.map_incoming k p (by linarith), h1 k _ (by linarith)]
      exact (X.lateEnds_map_inl k p).symm
    · intro hp
      have hp : r < 1 * p.1 := hp
      rw [M.map_outgoing k p (by linarith), h2 k _ (by linarith)]
      exact (X.lateEnds_map_inr k p).symm
  obtain ⟨c, hc⟩ := FormSigns.exists_agreesAlong_of_formClass X.lateEnds.isEndSystem h
    M.ends.isEndSystem hσ hs ht (fun _ => rfl) h4 operators_forms
    (ho.trans (congrArg _ (funext h3)))
  exact ⟨c • o, ho, Int.units_mul_self c ▸ hc.smul c⟩

/-- **The orientation of the operators on forms** over a model. -/
def modelForms (hi : X₁.IsDiffeomorphism X i) (M : X₁.Model N N') : FormSigns M.frame :=
  (exists_modelForms hi M).choose

theorem operators_modelForms (hi : X₁.IsDiffeomorphism X i) (M : X₁.Model N N') :
    (modelForms hi M).operators = M.ends.isEndSystem.formClass (formLimits N N') :=
  (exists_modelForms hi M).choose_spec.1

/-- It is that of the bordism. -/
theorem agreesAlong_modelForms (hi : X₁.IsDiffeomorphism X i) (M : X₁.Model N N') :
    X.forms.AgreesAlong (modelForms hi M) i 1 :=
  (exists_modelForms hi M).choose_spec.2

theorem isRegular_slices : ∀ k, (slices N N' k).IsRegular
  | .inl i => (N i).isRegular
  | .inr i => (N' i).isRegular

/-- The orientation data of the ends. -/
def orientations : ∀ k, (slices N N' k).OrientationData
  | .inl i => (N i).orientation
  | .inr i => (N' i).orientation

theorem degree_eq : ∀ k (a : (slices N N' k).CriticalClass), degree k a =
    (((orientations k).framing a.1).n + ((orientations k).framing a.1).m : ℕ)
  | .inl _, _ => rfl
  | .inr _, _ => rfl

/-- **The signs in normal form** over a model, for the orientation of the bordism. -/
def modelSigns (hi : X₁.IsDiffeomorphism X i) (M : X₁.Model N N') :
    M.ends.NormalSigns (Sum.elim Fin.val Fin.val) degree (sliceSigns fun N => N.normalSigns)
      (formLimits N N') (modelForms hi M) :=
  Classical.choice (SpincBundle.Ends.nonempty_normalSigns isRegular_slices orientations degree_eq
    (by
      rintro (j | j) (k | k) h h'
      · exact congrArg Sum.inl (Fin.ext h')
      · exact absurd (h : (-1 : ℝ) = 1) (by norm_num)
      · exact absurd (h : (1 : ℝ) = -1) (by norm_num)
      · exact congrArg Sum.inr (Fin.ext h'))
    (operators_modelForms hi M))

/-- **The orientations** of the linearised monopole equations over `X` for all spin-c structures. -/
def signs (X : Bordism Y Y') : X.SignSystem where
  sign hi _ _ M _ _ _ _ _ hP := ((modelSigns hi M).areClassSigns isRegular_slices orientations
    degree_eq).signs isRegular_slices hP

/-- **They are coherent** with the orientations of the trajectories. -/
theorem isOfficial_signs (X : Bordism Y Y') : X.signs.IsOfficial fun N => N.normalSigns.signs := by
  intro N N' X₁ i hi M
  have key {o₀ : ∀ k, (slices N N' k).Signs}
      (h : (fun k => (sliceSigns (N := N) (N' := N') (fun N => N.normalSigns) k).signs) = o₀) :
      ∃ τ : M.ends.SignSystem (Sum.elim Fin.val Fin.val) degree o₀,
        ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
          {P : M.bundle.Family Λ} (hP : P.IsCylindrical M.ends) (x),
            τ.signs hP x = X.signs.sign hi M hP x := by
    subst h
    exact ⟨((modelSigns hi M).areClassSigns isRegular_slices orientations
      degree_eq).signSystem isRegular_slices, fun _ _ => rfl⟩
  exact key (funext (by rintro (k | k) <;> rfl))

end Bordism

end FurtherProofs.MonopoleKnot
