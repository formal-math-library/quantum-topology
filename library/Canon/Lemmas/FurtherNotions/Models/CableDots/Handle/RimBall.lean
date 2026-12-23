/-
The ball of a handled cylinder, crossed along the round unknot.
-/
import Canon.Lemmas.FurtherNotions.Models.CableDots.Handle.HandleBall
import Canon.Lemmas.Lasagna.Twist.Handle.EndField
import Canon.Lemmas.Lasagna.Twist.Handle.RimFraming
import Canon.Lemmas.Lasagna.Twist.Shells.Ends

/-!
# The rim of the ball of a handled cylinder

The ball of a handled cylinder, reflected in two coordinates which keep the handle if need be,
has the rim running in the direction of the surface.  A change of framing rel boundary then makes
the shell cross the sphere of the ball along the round unknot.

## Main results

* `FoamCat.KirbyColour.exists_rimBall`: the ball and the isotopic shell.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Bundle
open Lasagna (flipCoord)
open Lasagna.StandardHandle (rimPoint rimPoint_apply)

noncomputable section

namespace FoamCat.KirbyColour

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The reflection in the second and the last coordinate. -/
private def turn : E4 →L[ℝ] E4 := (flipCoord 1).comp (flipCoord 3)

private theorem turn_apply (x : E4) : turn x = flipCoord 1 (flipCoord 3 x) := rfl

private theorem norm_turn (x : E4) : ‖turn x‖ = ‖x‖ := by
  rw [turn_apply, Lasagna.norm_flipCoord, Lasagna.norm_flipCoord]

private theorem turn_turn (x : E4) : turn (turn x) = x := by
  ext j
  simp only [turn_apply, Lasagna.flipCoord_apply]
  fin_cases j <;> simp

/-- A set kept by the reflection has the same image under a map precomposed with it. -/
private theorem image_comp_turn (f : E4 → E4) {s : Set E4} (hs : ∀ x ∈ s, turn x ∈ s) :
    (fun x => f (turn x)) '' s = f '' s := by
  refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨x, hx, rfl⟩
  · exact mem_image_of_mem f (hs x hx)
  · exact ⟨turn x, hs x hx, congrArg f (turn_turn x)⟩

/-- A ball composed with the reflection is a ball. -/
private theorem exists_turnedBall (b : Lasagna.Ball (Manifold.Orientation.euclidean 4)) :
    ∃ b' : Lasagna.Ball (Manifold.Orientation.euclidean 4),
      b'.toFun = fun x => b.toFun (turn x) := by
  obtain ⟨U, hU, hUc, hb, hinj, hor, -⟩ := b.exists_open'
  have hR : ContMDiff (𝓡 4) (𝓡 4) ∞ turn := turn.contDiff.contMDiff
  refine ⟨⟨fun x => b.toFun (turn x), turn ⁻¹' U, hU.preimage turn.continuous, fun x hx => hUc ?_,
    hb.comp hR.contMDiffOn (mapsTo_preimage _ _), fun x hx y hy h => ?_, fun p hp => ?_,
    fun _ _ => BoundarylessManifold.isInteriorPoint⟩, rfl⟩
  · rwa [mem_closedBall_zero_iff, norm_turn, ← mem_closedBall_zero_iff]
  · rw [← turn_turn x, hinj hx hy h, turn_turn]
  · refine Manifold.Orientation.PreservesAt.comp (g := b.toFun) (f := turn) (hor _ hp)
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
      (((hb _ hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
      ((hR p).mdifferentiableAt (by simp))
    rw [turn.fderiv]
    exact one_pos.trans_eq (Lasagna.det_flipCoord_pair 1 3).symm

private theorem turn_rimPoint :
    turn (rimPoint 1) = rimPoint 1 ∧ turn (rimPoint Complex.I) = -rimPoint Complex.I := by
  constructor <;> ext j <;> simp only [turn_apply, Lasagna.flipCoord_apply, rimPoint_apply] <;>
    fin_cases j <;> simp

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {m : Fin n → ℕ}

/-- **The ball of a handled cylinder.**  A shell over a handled cylinder is isotopic rel boundary
to one with the same points which crosses the sphere of a ball along the round unknot, is the
standard handle in the ball and the cylinder over the cable outside it, the cylinder meeting the
ball in the flat disc with its centre on the sheet of the parallel. -/
theorem exists_rimBall {a : Parallel m}
    {S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T m)}
    {E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m)}
    (hS : IsHandledCylinder T m a S) (hE : E.IsShellOver S) :
    ∃ (b : Lasagna.Ball (Manifold.Orientation.euclidean 4))
      (E' : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m)),
      E'.ball = E.ball ∧ E'.surface.carrier = E.surface.carrier ∧
      E'.surface.frames = E.surface.frames ∧ E.IsIsotopicRel E' ∧
      b.image ⊆ Metric.ball 0 1 ∧ Disjoint (E'.ball ()).image b.image ∧
      E'.surface.Crosses b Lasagna.roundUnknot ∧
      E'.surface.carrier ∩ b.image = b.toFun '' flatHandle ∧
      (framedCable T m).cone (1 / 2) ∩ b.image = b.toFun '' Lasagna.flatDisc ∧
      (framedCable T m).cone (1 / 2) \ b.toFun '' Metric.ball 0 1 =
        E'.surface.carrier \ b.toFun '' Metric.ball 0 1 ∧
      b.toFun 0 ∈ curveSheet T 1 a.1 (straightCurve 1 a) := by
  obtain ⟨b₁, hb, hdis, hin, hdisc, hout, hsheet⟩ := exists_handleBall hS hE
  obtain ⟨b₂, hb₂⟩ := exists_turnedBall b₁
  -- both balls have the properties
  have hH : ∀ x ∈ flatHandle, turn x ∈ flatHandle := fun x hx =>
    (flipCoord_mem_flatHandle (.inl rfl) _).2 ((flipCoord_mem_flatHandle (.inr rfl) x).2 hx)
  have hD : ∀ x ∈ Lasagna.flatDisc, turn x ∈ Lasagna.flatDisc := fun x hx =>
    ⟨(norm_turn x).trans_le hx.1, by simp [turn_apply, Lasagna.flipCoord_apply, hx.2.1],
      by simp [turn_apply, Lasagna.flipCoord_apply, hx.2.2]⟩
  have hC : b₂.image = b₁.image := by
    rw [Lasagna.Ball.image, Lasagna.Ball.image, hb₂]
    exact image_comp_turn _ fun x hx => by simpa [norm_turn] using hx
  have hO : b₂.toFun '' Metric.ball 0 1 = b₁.toFun '' Metric.ball 0 1 := by
    rw [hb₂]
    exact image_comp_turn _ fun x hx => by simpa [norm_turn] using hx
  obtain ⟨b, hbb, hor⟩ : ∃ b : Lasagna.Ball (Manifold.Orientation.euclidean 4),
      (b.image = b₁.image ∧ b.toFun '' flatHandle = b₁.toFun '' flatHandle ∧
        b.toFun '' Lasagna.flatDisc = b₁.toFun '' Lasagna.flatDisc ∧
        b.toFun '' Metric.ball 0 1 = b₁.toFun '' Metric.ball 0 1 ∧ b.toFun 0 = b₁.toFun 0) ∧
      ((⟨b.toFun (rimPoint 1), fderiv ℝ b.toFun (rimPoint 1) (rimPoint 1)⟩ :
          TangentBundle (𝓡 4) E4),
        (⟨b.toFun (rimPoint 1), fderiv ℝ b.toFun (rimPoint 1) (rimPoint Complex.I)⟩ :
          TangentBundle (𝓡 4) E4)) ∈ E.surface.frames := by
    have hsub : b₁.toFun '' Lasagna.StandardHandle.carrier ⊆ E.surface.carrier := by
      rw [← flatHandle_eq_carrier, ← hin]
      exact inter_subset_left
    rcases E.surface.rim_mem_frames_or b₁ hsub _ rfl with h | h
    · exact ⟨b₁, ⟨rfl, rfl, rfl, rfl, rfl⟩, h⟩
    refine ⟨b₂, ⟨hC, ?_, ?_, hO, ?_⟩, ?_⟩
    · rw [hb₂]; exact image_comp_turn _ hH
    · rw [hb₂]; exact image_comp_turn _ hD
    · rw [hb₂]; simp
    obtain ⟨U, hU, hUc, hsm, -⟩ := b₁.exists_open'
    obtain ⟨h1, hI⟩ := turn_rimPoint
    have hd : DifferentiableAt ℝ b₁.toFun (turn (rimPoint 1)) := by
      rw [h1]
      exact ((contMDiffOn_iff_contDiffOn.1 hsm).contDiffAt (hU.mem_nhds (hUc
        (mem_closedBall_zero_iff.2 (by rw [Lasagna.StandardHandle.norm_rimPoint, norm_one]))))
        ).differentiableAt (by simp)
    have e : b₂.toFun (rimPoint 1) = b₁.toFun (rimPoint 1) := by rw [hb₂]; simp only [h1]
    rw [e, hb₂, show (fun x => b₁.toFun (turn x)) = b₁.toFun ∘ turn from rfl,
      fderiv_comp _ hd turn.differentiableAt, turn.fderiv]
    simp only [ContinuousLinearMap.comp_apply, h1, hI, map_neg]
    exact h
  obtain ⟨hbi, hbH, hbD, hbO, hb0⟩ := hbb
  rw [← hbi] at hb hdis hdisc
  rw [← hbi, ← hbH] at hin
  rw [← hbD] at hdisc
  rw [← hbO] at hout
  rw [← hb0] at hsheet
  -- the boundary is off the ball
  have hE1 : ∀ q ∈ closedBall (0 : E4) 1, (E.ball ()).toFun q = (1 / 2 : ℝ) • q := hE.1
  have hbd : ∀ y ∈ E.surface.boundary, ∃ q ∈ (framedCable T m).carrier, ∃ t : ℝ,
      (t = 1 ∨ t = 1 / 2) ∧ y = t • (q : E4) := by
    intro y hy
    rw [E.boundary_eq'] at hy
    rcases hy with ⟨q, hq, rfl⟩ | hy
    · exact ⟨q, hq, 1, .inl rfl, (one_smul ℝ _).symm⟩
    · obtain ⟨⟨⟩, q, hq, rfl⟩ := mem_iUnion.1 hy
      exact ⟨q, hq, 1 / 2, .inr rfl, hE1 q (sphere_subset_closedBall q.2)⟩
  obtain ⟨O, u, hO', hu, huK⟩ := (framedCable T m).exists_rayField
  have hstd : ∀ q ∈ closedBall (0 : E4) 1,
      Lasagna.Ball.standard.toFun q = (1 : ℝ) • q := fun q _ => (one_smul ℝ q).symm
  obtain ⟨E', hEb, hEc, hEf, hiso, hX⟩ := E.exists_crosses_rim b
    (by rw [← flatHandle_eq_carrier]; exact hin)
    (disjoint_left.2 fun y hy hyb => by
      obtain ⟨q, -, t, ht, rfl⟩ := hbd y hyb
      rcases ht with rfl | rfl
      · have := mem_ball_zero_iff.1 (hb hy)
        rw [one_smul, norm_eq_of_mem_sphere] at this
        exact lt_irrefl _ this
      · exact disjoint_left.1 hdis
          ⟨_, sphere_subset_closedBall q.2, hE1 _ (sphere_subset_closedBall q.2)⟩ hy)
    hO' hu (fun y hy => by
      obtain ⟨q, hq, t, ht, rfl⟩ := hbd y hy
      obtain ⟨hyO, v, hv, rfl, huv⟩ := huK q hq t (by rcases ht with rfl | rfl <;> norm_num)
      refine ⟨hyO, ?_⟩
      rw [huv]
      rcases ht with rfl | rfl
      · exact (E.crosses_standard'.exists_centred one_pos hstd).2 v hv
      · exact ((E.crosses' ()).exists_centred (by norm_num) hE1).2 v hv) hor
  exact ⟨b, E', hEb, hEc, hEf, hiso, hb, hEb ▸ hdis, hX, hEc ▸ hin, hdisc, hEc ▸ hout, hsheet⟩

end FoamCat.KirbyColour

end
