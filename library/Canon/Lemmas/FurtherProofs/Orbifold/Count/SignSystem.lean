/-
Signs for all families of metrics and perturbations on a four-manifold with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ParameterChange
import Canon.Lemmas.FurtherProofs.Orbifold.Count.GluedFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Subset
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FamilySigns

/-!
# Systems of signs

To compare the numbers of solutions of different families on a four-manifold with ends, the
linearised equations of all families are oriented together.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem W Q r d o₀`: coherent orientations
  for all families.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.number`: the numbers of solutions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open FurtherProofs.InstantonKnot (ImaginaryForm)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- **Coherent orientations for all families** over the ends `W` and the perturbation `Q`.  The
signs at a connection depend only on the metric and on the perturbation, not on the family. -/
structure SignSystem (W : F.Ends N ε) (Q : Perturbation F) (r : κ → ℕ)
    (d : ∀ k, (N k).CriticalClass → ZMod 2) (o₀ : ∀ k, (N k).Signs) where
  /-- The orientations. -/
  signs : ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    {P : Family F Λ}, P.IsOver W Q → ∀ x, P.Signs (W.withLimits x)
  isCoherent : ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    {P : Family F Λ} (hP : P.IsOver W Q), W.IsCoherent r d o₀ P (signs hP)
  sign_eq : ∀ {Λ Λ' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] {P : Family F Λ}
    {P' : Family F Λ'} (hP : P.IsOver W Q) (hP' : P'.IsOver W Q) {l : Λ} {l' : Λ'},
    P.AgreesAt l P' l' → ∀ x {A} (hA : A ∈ W.withLimits x) {p q : ℕ}
      (S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
        Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)),
      (signs hP x).sign ⟨(l, A), hA⟩ S = (signs hP' x).sign ⟨(l', A), hA⟩ S

namespace SignSystem

open FurtherProofs.InstantonKnot (ImaginaryForm)

variable {W : F.Ends N ε} {Q : Perturbation F} {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2}
  {o₀ : ∀ k, (N k).Signs} (σ : W.SignSystem Q r d o₀)

section

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} (hP : P.IsOver W Q)

/-- **The number of solutions** with the limits `x` and with parameters in `U`. -/
def number (U : Set Λ) (x : ∀ k, (N k).CriticalClass) : ℤ :=
  (P.problem fun _ _ => ()).number {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} (σ.signs hP x).sgn

omit [SigmaCompactSpace M] in
/-- The number depends only on the parameters of solutions of dimension zero. -/
theorem number_congr {U U' : Set Λ} {x : ∀ k, (N k).CriticalClass}
    (h : ∀ z ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x},
      (P.problem fun _ _ => ()).HasDimension z 0 → (z.1 ∈ U ↔ z.1 ∈ U')) :
    σ.number hP U x = σ.number hP U' x := by
  have hC : F.theory.IsCondition fun (_ : Λ) (_ : M → FormSpace) => () :=
    F.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const
  refine Problem.count_congr
    (fun z hz w hw h1 h2 => ((σ.isCoherent hP).isInvariant x).sgn_eq hC hz.1.isField hw.1.isField
      hz.2.1 hw.2.1 h1 h2)
    (fun z hz w hw h1 h2 => ((σ.isCoherent hP).isInvariant x).sgn_eq hC hz.1.isField hw.1.isField
      hz.2.1 hw.2.1 h1 h2) (fun z hz hr => ?_) fun z hz hr => ?_
  · exact ⟨z, ⟨hz.1, hz.2.1, (h z ⟨hz.1, hz.2.1⟩ hr.hasDimension).1 hz.2.2⟩, rfl,
      F.theory.equivalence.refl _, hr, rfl⟩
  · exact ⟨z, ⟨hz.1, hz.2.1, (h z ⟨hz.1, hz.2.1⟩ hr.hasDimension).2 hz.2.2⟩, rfl,
      F.theory.equivalence.refl _, hr⟩

end

end SignSystem

end FurtherProofs.Orbifold.QuaternionBundle.Ends
