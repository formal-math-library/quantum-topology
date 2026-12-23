/-
Continuation maps of monopole Floer theory.
-/
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Matrices
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CarriedFormClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CylinderOrientations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.LargestDatum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.NormalSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SectionSigns

/-!
# Continuation maps

A four-manifold with one incoming and one outgoing end leads from one datum of monopole Floer theory
to another one.  The signed numbers of its monopoles are the matrix of the continuation map.

## Main definitions

* `FurtherProofs.MonopoleKnot.CountedDatum`: regular data with orientations of the trajectories.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation S N N'`: the ends of such a four-manifold.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.map`: the continuation map.
-/

open scoped ContDiff
open Set
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A regular datum of monopole Floer theory with orientations of its trajectories. -/
structure CountedDatum extends SliceDatum where
  isRegular : toSliceDatum.IsRegular
  /-- Representatives and orientations of the critical classes. -/
  orientation : toSliceDatum.OrientationData

namespace CountedDatum

variable (N : CountedDatum)

/-- The degrees of the critical classes modulo two. -/
def parity (a : N.CriticalClass) : ZMod 2 :=
  ((N.orientation.framing a).n + (N.orientation.framing a).m : ℕ)

/-- The differential. -/
abbrev differential : Module.End ℤ (N.CriticalClass →₀ ℤ) :=
  N.toSliceDatum.differential N.orientation

private theorem exists_normalSigns : ∃ σ : N.toSliceDatum.NormalSigns,
    σ.line = SliceDatum.officialSigns N.orientation (N.isRegular.officialLine N.orientation) ∧
    SliceDatum.IsCoherent N.parity σ.signs ∧
    N.toSliceDatum.HasOfficialSigns N.orientation σ.signs ∧
    ∀ {p : N.Slice} {χ : (N.Slice → ℂ) → ℂ} {τ f g : MonopoleFloer.Field N.Slice → ℂ},
      N.toSliceDatum.IsBasepointFactor p χ τ → N.toSliceDatum.IsEquivariantFunction χ f →
        N.toSliceDatum.IsEquivariantFunction χ g → N.toSliceDatum.IsCutFunction f g 3 →
          N.toSliceDatum.HasOfficialCutSigns N.orientation σ.signs τ f g
            (frameSign Complex.basisOneI) := by
  have hσ := N.isRegular.isOfficialLine N.orientation
  have h1 := hσ.isNormalLine_officialSigns N.isRegular
  obtain ⟨o, ho, h2⟩ := SliceDatum.exists_isCoherent N.isRegular N.orientation (fun _ => rfl) h1
  exact ⟨⟨_, fun _ => h1, o, h2⟩, rfl, ho, hσ.hasOfficialSigns N.isRegular h2,
    fun hτ hf hg h => hσ.hasOfficialCutSigns N.isRegular h2 hτ hf hg h (by norm_num)⟩

/-- The signs over the cylinder over the datum. -/
def normalSigns : N.toSliceDatum.NormalSigns := N.exists_normalSigns.choose

/-- The signs of the operators do not depend on the allowed pairs. -/
theorem line_normalSigns : N.normalSigns.line =
    SliceDatum.officialSigns N.orientation (N.isRegular.officialLine N.orientation) :=
  N.exists_normalSigns.choose_spec.1

theorem isCoherent_normalSigns : SliceDatum.IsCoherent N.parity N.normalSigns.signs :=
  N.exists_normalSigns.choose_spec.2.1

/-- The signs are those of the differential. -/
theorem hasOfficialSigns_normalSigns :
    N.toSliceDatum.HasOfficialSigns N.orientation N.normalSigns.signs :=
  N.exists_normalSigns.choose_spec.2.2.1

/-- The signs are those of the map `U`. -/
theorem hasOfficialCutSigns {p : N.Slice} {χ : (N.Slice → ℂ) → ℂ}
    {τ f g : MonopoleFloer.Field N.Slice → ℂ} (hτ : N.toSliceDatum.IsBasepointFactor p χ τ)
    (hf : N.toSliceDatum.IsEquivariantFunction χ f) (hg : N.toSliceDatum.IsEquivariantFunction χ g)
    (h : N.toSliceDatum.IsCutFunction f g 3) :
    N.toSliceDatum.HasOfficialCutSigns N.orientation N.normalSigns.signs τ f g
      (frameSign Complex.basisOneI) :=
  N.exists_normalSigns.choose_spec.2.2.2 hτ hf hg h

end CountedDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum}

/-- The four-manifold leads from the datum `N` to the datum `N'`. -/
abbrev SpincBundle.Continuation (S : SpincBundle T) (N N' : CountedDatum) : Type _ :=
  S.Cobordism (fun _ : Unit => N.toSliceDatum) fun _ : Unit => N'.toSliceDatum

namespace SpincBundle.Continuation

/-- The data at the ends. -/
abbrev slices (N N' : CountedDatum) : Unit ⊕ Unit → SliceDatum :=
  Sum.elim (fun _ => N.toSliceDatum) fun _ => N'.toSliceDatum

/-- Critical classes as limits at the ends. -/
def limits (a : N.CriticalClass) (b : N'.CriticalClass) : ∀ k, (slices N N' k).CriticalClass
  | .inl _ => a
  | .inr _ => b

/-- The degrees of the critical classes. -/
def parity : ∀ k, (slices N N' k).CriticalClass → ZMod 2
  | .inl _ => N.parity
  | .inr _ => N'.parity

/-- The signs over the cylinders over the ends. -/
def endSigns (N N' : CountedDatum) : ∀ k, (slices N N' k).NormalSigns
  | .inl _ => N.normalSigns
  | .inr _ => N'.normalSigns

theorem isRegular_slices : ∀ k, (slices N N' k).IsRegular
  | .inl _ => N.isRegular
  | .inr _ => N'.isRegular

/-- The orientations of the trajectories of the ends. -/
def orientations (N N' : CountedDatum) : ∀ k, (slices N N' k).OrientationData
  | .inl _ => N.orientation
  | .inr _ => N'.orientation

theorem parity_eq : ∀ k (a : (slices N N' k).CriticalClass), parity k a =
    (((orientations N N' k).framing a).n + ((orientations N N' k).framing a).m : ℕ)
  | .inl _, _ => rfl
  | .inr _, _ => rfl

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] (W : S.Continuation N N')

private theorem exists_normalSigns : ∃ (ρ : ∀ k, (slices N N' k).metric.FormTerm) (o : FormSigns T),
    Nonempty (W.NormalSigns (fun _ => 0) parity (endSigns N N') ρ o) := by
  have h (D : SliceDatum) : Nonempty D.metric.FormTerm :=
    MetricFrame.nonempty_formTerm D.isComplexField_sliceForms
  obtain ⟨o, ho⟩ := W.isEndSystem.exists_formSigns fun k => (h (slices N N' k)).some
  exact ⟨_, o, SpincBundle.Ends.nonempty_normalSigns isRegular_slices (orientations N N') parity_eq
    (by
      rintro (j | j) (k | k) h h'
      · rfl
      · exact absurd (h : (-1 : ℝ) = 1) (by norm_num)
      · exact absurd (h : (1 : ℝ) = -1) (by norm_num)
      · rfl) ho⟩

/-- **Orientations of the linearised equations**, coherent with those of the trajectories. -/
def signs : W.SignSystem (fun _ => 0) parity fun k => (endSigns N N' k).signs :=
  (W.exists_normalSigns.choose_spec.choose_spec.some.areClassSigns isRegular_slices
    (orientations N N') parity_eq).signSystem isRegular_slices

/-- The matrix of the numbers of monopoles with parameters in `U`. -/
def entries {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    {P : S.Family Λ} (hP : P.IsCylindrical W) (U : Set Λ) (a : N.CriticalClass)
    (b : N'.CriticalClass) : ℤ :=
  W.signs.number hP U (limits a b)

/-- **The continuation map** of the equations `P`. -/
def map {P : S.Family Unit} (hP : P.IsCylindrical W) :
    (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ) :=
  mapOfMatrix (W.entries hP univ)

end SpincBundle.Continuation

end FurtherProofs.MonopoleKnot
