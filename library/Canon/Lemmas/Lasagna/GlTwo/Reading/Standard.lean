/-
The standard value of a diagram.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Chain
import Canon.Lemmas.Lasagna.GlTwo.Reading.FrameValue

/-!
# The standard value

The standard frames of a diagram at the points off its output link have one value, the standard
value of the diagram.

## Main definitions and results

* `BallFrame.frameValue_eq_of_sameAt`: frames that are the same have one value.
* `Lasagna.GlTwo.standardValue D`: the value of a standard frame.
* `Lasagna.GlTwo.frameValue_standardFrame`: every standard frame has it.
* `Lasagna.GlTwo.frameValue_frameOf`: every frame of changes of the ball has it.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink}
  {D : Lasagna.Diagram L T}

namespace BallFrame

/-- Frames that are the same see the outer sphere alike. -/
theorem SameAt.output_eq {F : BallFrame P D} {F' : BallFrame P' D} {p : P} {p' : P'}
    (h : F.SameAt F' p p') : (F'.view.output p' : S3 → S3) = F.view.output p := by
  have key : ∀ x : S3, x ≠ Pole.pole → F'.view.output p' x = F.view.output p x := fun x hx => by
    have hsky : skyPoint (Knot.mirrorMap (Knot.stereoProj (x : E4))) = x := by
      have hm : Knot.mirrorMap (Knot.mirrorMap (Knot.stereoProj (x : E4))) =
          Knot.stereoProj (x : E4) := by
        simp only [Knot.mirrorMap_apply]
        ext j
        fin_cases j <;> simp
      rw [skyPoint, hm, Knot.stereoInv_stereoProj_of_ne_spherePole
        (spherePole_eq_pole.symm ▸ hx)]
    have e := h.view (Knot.mirrorMap (Knot.stereoProj (x : E4)), 0)
    rw [F'.view.top' p' _ le_rfl, F.view.top' p _ le_rfl, hsky] at e
    exact Subtype.ext e
  funext x
  by_cases hx : x = Pole.pole
  · subst hx
    obtain ⟨y, hy⟩ := (F.view.output p).surjective (F'.view.output p' Pole.pole)
    by_cases hy' : y = Pole.pole
    · rw [← hy, hy']
      rfl
    · exact absurd ((F'.view.output p').injective ((key y hy').trans hy)) hy'
  · exact key x hx

/-- Frames that are the same see the inner spheres alike. -/
theorem SameAt.sphereCoord_eq {F : BallFrame P D} {F' : BallFrame P' D} {p : P} {p' : P'}
    (h : F.SameAt F' p p') (i : ι) :
    (F'.sphereCoord i p' : S3 → S3) = F.sphereCoord i p := funext fun x => by
  obtain ⟨U, -, hUc, -, hinj, -, -⟩ := (D.ball i).exists_open'
  have e : (D.ball i).sphereMap (F'.sphereCoord i p' x) =
      (D.ball i).sphereMap (F.sphereCoord i p x) :=
    (F'.chart_sphere' i p' x).symm.trans
      ((h.coord i x (mem_sphere_zero_iff_norm.1 x.2).le).self_of_nhds.trans
        (F.chart_sphere' i p x))
  exact Subtype.ext (hinj (hUc (Metric.sphere_subset_closedBall (F'.sphereCoord i p' x).2))
    (hUc (Metric.sphere_subset_closedBall (F.sphereCoord i p x).2)) e)

end BallFrame

variable [LinearOrder ι] {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)
  (Bp : BallProduct A) {d : ι → ℤ} {m : ℤ} (e : ∑ i, d i = m)

/-- **Frames that are the same have one value.** -/
theorem BallFrame.frameValue_eq_of_sameAt {F : BallFrame P D} {F' : BallFrame P' D} {p : P}
    {p' : P'} (h : F.SameAt F' p p') (hp : F.view.output p Pole.pole ∉ T.carrier)
    (hp' : F'.view.output p' Pole.pole ∉ T.carrier) :
    F'.frameValue B Bp e p' hp' = F.frameValue B Bp e p hp := by
  refine BallFrame.frameValue_eq_of_agreesAt B Bp e h.agreesAt (fun i => ?_) ?_ hp hp'
  · rw [h.sphereCoord_eq i]
    exact .refl_preimage_carrier (F.sphereCoord i p) (L i)
  · rw [h.output_eq]
    exact .refl_preimage_carrier (F.view.output p) T

variable (D)

/-- A point off the output link. -/
def standardPoint : S3 := (exists_notMem_carrier_of_finite T finite_empty).choose

theorem standardPoint_notMem : standardPoint (T := T) ∉ T.carrier :=
  (exists_notMem_carrier_of_finite T finite_empty).choose_spec.1

omit [LinearOrder ι] in
theorem pole_standardFrame_notMem {q : S3} (hq : q ∉ T.carrier) :
    (standardFrame D (γ := fun _ : ℝ => q) contMDiff_const).view.output 0 Pole.pole ∉ T.carrier :=
  by rwa [show (standardFrame D (γ := fun _ : ℝ => q) contMDiff_const).view.output 0 Pole.pole = q
    from BallChange.sphereDiffeo_rotation_pole contMDiff_const 0]

/-- **The standard value of a diagram.** -/
def standardValue :
    MultilinearMap k (fun i => B.space (mirrorRound (L i)) (d i)) (B.space (mirrorRound T) m) :=
  (standardFrame D (γ := fun _ : ℝ => standardPoint (T := T)) contMDiff_const).frameValue B Bp e
    (0 : ℝ) (pole_standardFrame_notMem D standardPoint_notMem)

/-- **Every standard frame off the output link has the standard value.** -/
theorem frameValue_standardFrame {q : S3} (hq : q ∉ T.carrier) :
    (standardFrame D (γ := fun _ : ℝ => q) contMDiff_const).frameValue B Bp e (0 : ℝ)
      (pole_standardFrame_notMem D hq) = standardValue D B Bp e := by
  obtain ⟨Γ, ho, h₀, h₁⟩ := exists_standardFrame_path D hq (standardPoint_notMem (T := T))
  rw [standardValue, ← BallFrame.frameValue_eq_of_sameAt B Bp e h₀ _ (ho 0),
    ← BallFrame.frameValue_eq_of_sameAt B Bp e h₁ _ (ho 1)]
  exact (BallFrame.frameValue_path B Bp e ho).symm

/-- **Every frame of changes of the ball has the standard value.** -/
theorem frameValue_frameOf (A : BallChange P) (c : ι → BallChange P) (p : P)
    (hp : (frameOf D A c).view.output p Pole.pole ∉ T.carrier) :
    (frameOf D A c).frameValue B Bp e p hp = standardValue D B Bp e := by
  have hq : A.sphereDiffeo p Pole.pole ∉ T.carrier := hp
  obtain ⟨Γ, h0, ho, hag, hrc, hro⟩ := exists_path_standardFrame D A c p
  have hoff : ∀ s, Γ.view.output s Pole.pole ∉ T.carrier := fun s => by rw [ho s]; exact hq
  rw [← frameValue_standardFrame D B Bp e hq,
    BallFrame.frameValue_eq_of_agreesAt B Bp e hag hrc hro (hoff 1),
    ← BallFrame.frameValue_eq_of_sameAt B Bp e h0 hp (hoff 0)]
  exact (BallFrame.frameValue_path B Bp e hoff).symm

end Lasagna.GlTwo

end
