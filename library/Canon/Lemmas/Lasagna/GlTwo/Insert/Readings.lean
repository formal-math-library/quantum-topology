/-
The readings of an insertion and of its two parts.
-/
import Canon.Lemmas.Lasagna.GlTwo.Insert.Seen
import Canon.Lemmas.Lasagna.GlTwo.Reading.Standard

/-!
# The readings of an insertion

A plan reads the outer diagram through its frame, and the inner diagram and the whole through
theirs followed by the flow in the collar of the middle ball.  Each has the standard value.

## Main definitions and results

* `InsertPlan.IsGood.outerReading`, `InsertPlan.IsGood.innerPushed`, `InsertPlan.Model.pushed`.
* `InsertPlan.IsGood.sphereValue_outerReading`, `InsertPlan.IsGood.sphereValue_innerPushed`,
  `InsertPlan.Model.sphereValue_pushed`: their values.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

namespace FlowData

variable (d : FlowData) (e : OpenPartialHomeomorph E4 E4)

/-- Up to time `0` the flow in a chart moves nothing. -/
theorem chartPush_of_nonpos {s : ℝ} (hs : s ≤ 0) (x : E4) : d.chartPush e (s, x) = x := by
  rw [chartPush]
  split_ifs with hc
  · rw [d.map_of_nonpos hs, e.right_inv hc.1]
  · rfl

end FlowData

/-- A reading followed by a map that moves nothing at a parameter has its value there. -/
theorem Reading.sphereValue_push_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink}
    {T : SphereLink} {D : Lasagna.Diagram L T} {k : Type} [Field k] {A : SpaceTheory k}
    (B : SphereTheory A) (Bp : BallProduct A) {d : ι → ℤ} {m : ℤ} (e : ∑ i, d i = m)
    {Ψ : Reading P D} {Q : P × E4 → E4} (hQ : Ψ.IsPushable Q) {p : P}
    (hp : ∀ y, Q (p, y) = y) :
    (Reading.push hQ).sphereValue B Bp p e = Ψ.sphereValue B Bp p e :=
  Reading.sphereValue_congr (Ψ := Ψ) (Ψ' := Reading.push hQ) B Bp (fun _ => rfl)
    (fun z => by simp [hp]) (fun _ _ _ => Eventually.of_forall fun _ => hp _)
    (fun i => .refl_preimage_carrier (Ψ.input i p) (L i))
    (.refl_preimage_carrier (Ψ.output p) T) e

variable {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K T : SphereLink} {D₁ : Lasagna.Diagram L₁ K}
  {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T}

namespace InsertPlan

variable {S : InsertPlan D₁ D₂ D} {ρ ε : ℝ}

/-- The view of the whole is that of the outer diagram on the sphere. -/
theorem IsWholeView.sphereDiffeo_eq {A : BallChange ℝ} {J : E4 → E4} (hA : S.IsWholeView A J)
    (hS : S.IsGood ρ ε) : A.sphereDiffeo 0 = S.view.sphereDiffeo 0 := by
  refine Diffeomorph.ext fun x => Subtype.ext (hA.apply_of_notMem _ ?_)
  rintro ⟨y, hy, e⟩
  have h := hS.norm_middleChart_lt (y := y)
    (by linarith [mem_closedBall_zero_iff.1 hy, hS.bound_lt, S.flow.width_pos])
  rw [e, S.view.norm_coord_eq_one 0 (mem_sphere_zero_iff_norm.1 x.2)] at h
  exact lt_irrefl _ h

namespace IsGood

variable (hS : S.IsGood ρ ε)

/-- The reading of the outer diagram. -/
def outerReading (hε : ε ≤ 1) : Reading ℝ D₂ :=
  hS.outerSetup.toReading (hS.fits_outer hε) fun _ => hS.view_pole

/-- The pushed reading of the inner diagram. -/
def innerPushed : Reading ℝ D₁ :=
  Reading.push (hS.isPushable_inner hS.fits_inner hS.pole_inner)

/-- The inner output is the outer input at the middle ball. -/
theorem output_eq_input (hε : ε ≤ 1) (p : ℝ) :
    hS.innerPushed.output p = (hS.outerReading hε).input none p := by
  show S.innerFrame.view.output p =
    ((Twist.const (0 : R3) 1 one_pos : Twist ℝ).gamma p).symm.trans (S.outerFrame.coneDir none p)
  rw [hS.coneDir_middle, hS.output_inner]
  refine Diffeomorph.ext fun x => ?_
  show _ = S.middle.sphereDiffeo 0 (((Twist.const (0 : R3) 1 one_pos : Twist ℝ).gamma p).symm x)
  congr 1
  conv_rhs => rw [← Twist.gamma_const_zero_one p x]
  exact (Diffeomorph.symm_apply_apply _ x).symm

end IsGood

namespace Model

variable (M : S.Model ρ ε)

/-- The pole of the whole is off the outer link. -/
theorem pole_whole (hS : S.IsGood ρ ε) (p : ℝ) :
    (S.wholeFrame M.view).view.output p Pole.pole ∉ T.carrier := by
  show M.view.sphereDiffeo 0 Pole.pole ∉ T.carrier
  rw [M.isWholeView.sphereDiffeo_eq hS]
  exact hS.view_pole

/-- The pushed reading of the whole. -/
def pushed (hS : S.IsGood ρ ε) (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) :
    Reading ℝ D :=
  Reading.push (hS.isPushable_whole h (M.setup hS) (M.fits hS) (M.pole_whole hS))

end Model

end InsertPlan

section Values

variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K T : SphereLink} {D₁ : Lasagna.Diagram L₁ K}
  {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T} {k : Type} [Field k] {A : SpaceTheory k}
  (B : SphereTheory A) (Bp : BallProduct A) {S : InsertPlan D₁ D₂ D} {ρ ε : ℝ}
  (hS : S.IsGood ρ ε)
include hS

namespace InsertPlan

/-- **The outer reading has the standard value.** -/
theorem IsGood.sphereValue_outerReading [LinearOrder (Option ι₂)] (hε : ε ≤ 1)
    {d : Option ι₂ → ℤ} {m : ℤ} (e : ∑ i, d i = m) (p : ℝ) :
    (hS.outerReading hε).sphereValue B Bp p e = standardValue D₂ B Bp e := by
  refine (BallFrame.sphereValue_toReading B Bp e hS.outerSetup (hS.fits_outer hε)
    (fun _ => hS.view_pole) p).trans ?_
  exact (BallFrame.frameValue_comap B Bp e contDiff_const p _).trans
    (frameValue_frameOf D₂ B Bp e S.view S.outerChange 0 hS.view_pole)

/-- **The pushed inner reading has the standard value.** -/
theorem IsGood.sphereValue_innerPushed [LinearOrder ι₁] {d : ι₁ → ℤ} {m : ℤ}
    (e : ∑ i, d i = m) (p : ℝ) : hS.innerPushed.sphereValue B Bp p e = standardValue D₁ B Bp e := by
  rw [Reading.sphereValue_eq _ B Bp p 0 e, IsGood.innerPushed, Reading.sphereValue_push_eq B Bp e _
    (FlowData.chartPush_of_nonpos _ _ le_rfl), BallFrame.sphereValue_toReading]
  exact (BallFrame.frameValue_comap B Bp e contDiff_const (0 : ℝ) _).trans
    (frameValue_frameOf D₁ B Bp e (S.shrink.trans S.middle) (fun _ => BallChange.still) 0
      (hS.pole_inner 0))

/-- **The pushed reading of the whole has the standard value.** -/
theorem Model.sphereValue_pushed [LinearOrder (ι₁ ⊕ ι₂)] (M : S.Model ρ ε)
    (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) {d : ι₁ ⊕ ι₂ → ℤ} {m : ℤ}
    (e : ∑ i, d i = m) (p : ℝ) :
    (M.pushed hS h).sphereValue B Bp p e = standardValue D B Bp e := by
  rw [Reading.sphereValue_eq _ B Bp p 0 e, Model.pushed, Reading.sphereValue_push_eq B Bp e _
    (FlowData.chartPush_of_nonpos _ _ le_rfl), BallFrame.sphereValue_toReading]
  exact (BallFrame.frameValue_comap B Bp e contDiff_const (0 : ℝ) _).trans
    (frameValue_frameOf D B Bp e M.view S.transition 0 (M.pole_whole hS 0))

end InsertPlan

end Values

end Lasagna.GlTwo

end
