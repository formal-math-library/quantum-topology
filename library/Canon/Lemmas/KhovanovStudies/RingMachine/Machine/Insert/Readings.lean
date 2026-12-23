/-
The lasagna machine over a commutative ring: readings (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Insert.Readings
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Reading.Standard

/-!
# Over a commutative ring: readings

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Insert.Readings`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `Reading.sphereValue_push_eq`: a reading followed by a map that moves nothing at a parameter has
  its value there.
* `InsertPlan.IsGood.sphereValue_outerReading`: **The outer reading has the standard value.**
* `InsertPlan.IsGood.sphereValue_innerPushed`: **The pushed inner reading has the standard
  value.**
* `InsertPlan.Model.sphereValue_pushed`: **The pushed reading of the whole has the standard
  value.**
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A reading followed by a map that moves nothing at a parameter has its value there. -/
theorem Reading.sphereValue_push_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink}
    {T : SphereLink} {D : Lasagna.Diagram L T} {k : Type} [CommRing k] {A : SpaceTheory k}
    (B : SphereTheory A) (Bp : BallProduct A) {d : ι → ℤ} {m : ℤ} (e : ∑ i, d i = m)
    {Ψ : Reading P D} {Q : P × E4 → E4} (hQ : Ψ.IsPushable Q) {p : P}
    (hp : ∀ y, Q (p, y) = y) :
    Reading.sphereValue (Reading.push hQ) B Bp p e = Reading.sphereValue Ψ B Bp p e :=
  Reading.sphereValue_congr (Ψ := Ψ) (Ψ' := Reading.push hQ) B Bp (fun _ => rfl)
    (fun z => by simp [hp]) (fun _ _ _ => Eventually.of_forall fun _ => hp _)
    (fun i => .refl_preimage_carrier (Ψ.input i p) (L i))
    (.refl_preimage_carrier (Ψ.output p) T) e

variable {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K T : SphereLink} {D₁ : Lasagna.Diagram L₁ K}
  {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T}

section Values

variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K T : SphereLink} {D₁ : Lasagna.Diagram L₁ K}
  {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T} {k : Type} [CommRing k] {A : SpaceTheory k}
  (B : SphereTheory A) (Bp : BallProduct A) {S : InsertPlan D₁ D₂ D} {ρ ε : ℝ}
  (hS : S.IsGood ρ ε)
include hS

namespace InsertPlan

open Lasagna.GlTwo.InsertPlan

/-- **The outer reading has the standard value.** -/
theorem IsGood.sphereValue_outerReading [LinearOrder (Option ι₂)] (hε : ε ≤ 1)
    {d : Option ι₂ → ℤ} {m : ℤ} (e : ∑ i, d i = m) (p : ℝ) :
    Reading.sphereValue (hS.outerReading hε) B Bp p e = standardValue D₂ B Bp e := by
  refine (BallFrame.sphereValue_toReading B Bp e hS.outerSetup (hS.fits_outer hε)
    (fun _ => hS.view_pole) p).trans ?_
  exact (BallFrame.frameValue_comap B Bp e contDiff_const p _).trans
    (frameValue_frameOf D₂ B Bp e S.view S.outerChange 0 hS.view_pole)

/-- **The pushed inner reading has the standard value.** -/
theorem IsGood.sphereValue_innerPushed [LinearOrder ι₁] {d : ι₁ → ℤ} {m : ℤ}
    (e : ∑ i, d i = m) (p : ℝ) : Reading.sphereValue hS.innerPushed B Bp p e = standardValue D₁ B
        Bp e := by
  rw [Reading.sphereValue_eq _ B Bp p 0 e, IsGood.innerPushed, Reading.sphereValue_push_eq B Bp e _
    (FlowData.chartPush_of_nonpos _ _ le_rfl), BallFrame.sphereValue_toReading]
  exact (BallFrame.frameValue_comap B Bp e contDiff_const (0 : ℝ) _).trans
    (frameValue_frameOf D₁ B Bp e (S.shrink.trans S.middle) (fun _ => BallChange.still) 0
      (hS.pole_inner 0))

/-- **The pushed reading of the whole has the standard value.** -/
theorem Model.sphereValue_pushed [LinearOrder (ι₁ ⊕ ι₂)] (M : S.Model ρ ε)
    (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) {d : ι₁ ⊕ ι₂ → ℤ} {m : ℤ}
    (e : ∑ i, d i = m) (p : ℝ) :
    Reading.sphereValue (M.pushed hS h) B Bp p e = standardValue D B Bp e := by
  rw [Reading.sphereValue_eq _ B Bp p 0 e, Model.pushed, Reading.sphereValue_push_eq B Bp e _
    (FlowData.chartPush_of_nonpos _ _ le_rfl), BallFrame.sphereValue_toReading]
  exact (BallFrame.frameValue_comap B Bp e contDiff_const (0 : ℝ) _).trans
    (frameValue_frameOf D B Bp e M.view S.transition 0 (M.pole_whole hS 0))

end InsertPlan

end Values

end KhovanovStudies.RingMachine

end
