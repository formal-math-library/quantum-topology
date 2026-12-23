/-
The framed chords of a knot and of a link.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.CappingPaths
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Word

/-!
# Framed chords

A framed path of a chord of the conormal torus gives it a frame and coordinates of its two ends:
the jump of the path is the angle between the frames of the torus at these ends.

## Main definitions

* `KnotContact.LinkCoordinates.FramedChord.reverse`: a framed chord in the other direction.
* `KnotContact.LinkCoordinates.FramedChord.IsOver`: framed chords of cylinders.
* `KnotContact.LinkCoordinates.IsChordFraming`: framed chords for all chords of the link.
* `KnotContact.FramedPath.framedChord`: the framed chord of a framed path.
-/

open Set Metric Quaternion
open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace KnotContact

namespace LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}

/-- A framed chord in the other direction. -/
def FramedChord.reverse (e : S.FramedChord) : S.FramedChord where
  curve t := e.curve (Real.pi - t)
  continuousOn := e.continuousOn.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by
    linarith [ht.1]⟩
  norm_eq_one t ht := e.norm_eq_one _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  frame := e.frame
  ne t ht := e.ne _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  right := e.left
  right_mem := by rw [sub_zero]; exact e.left_mem
  left := e.right
  left_mem := by rw [sub_self]; exact e.right_mem

/-- The framed chord is that of the cylinder `U` in strip coordinates. -/
def FramedChord.IsOver (e : S.FramedChord) (U : ℂ → Phase) : Prop :=
  ∀ w ∈ endStrip, (U w).2 ≠ 0 ∧ unitCovector (U w) = e.curve w.im

/-- The frame is one over all covectors of the chord, which have one direction. -/
def FramedChord.IsExact (e : S.FramedChord) : Prop :=
  ∀ t ∈ Icc 0 Real.pi, (adPair e.frame).1 = imQuat (e.curve t).2

variable (S) in
/-- The framed chords `F` are those of the chords of the link, with the given coordinates of their
ends on the torus. -/
def IsChordFraming (coord : LinkChord K p → Bool → ℝ × ℝ) (F : LinkChord K p → S.FramedChord) :
    Prop :=
  ∀ c, (F c).IsExact ∧ (F c).IsOver (c.cylinder false) ∧
    (c.start ∈ unitConormal K → ((F c).right 0, (F c).right 1) = coord c false) ∧
      (c.finish ∈ unitConormal K → ((F c).left 0, (F c).left 1) = coord c true)

/-- A point of the torus with a frame over its covector has the coordinates of this frame. -/
theorem hasCoordinates_of_eq {x : Phase} {g : sphere (0 : ℍ[ℝ]) 1} {v : Fin 3 → ℝ}
    (hx : torusPoint K S.normal (v 0) (v 1) = unitCovector x) (hg : S.frameAt v = g) :
    S.HasCoordinates x g v := by
  subst hg
  have h : (star (S.frameAt v : ℍ[ℝ]) * S.frameAt v) = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere]
    simp
  exact Or.inr ⟨hx, by simp [h], by simp [h]⟩

end LinkCoordinates

/-- The framed chords at the finite punctures of a disc, turned about at the positive ones. -/
def LinkDisc.framedEnd {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}
    {J : Phase → Phase →L[ℝ] Phase} (D : LinkDisc K p J) (F : LinkChord K p → S.FramedChord)
    (i : Fin D.arity) : S.FramedChord :=
  bif D.isPositive i then (F (D.chord i)).reverse else F (D.chord i)

/-- The unit covectors of a chord have one direction. -/
theorem ReebChord.unitCovector_curve {K : SpaceKnot} (c : ReebChord K) (q : Space) :
    unitCovector (q, c.start.2) = (q, c.start.2) := by
  obtain ⟨-, -, h, -⟩ := c.start_mem
  simp [unitCovector, direction, h]

variable {K : SpaceKnot} {p : Space} (S : LinkCoordinates K p) {c : ReebChord K}
  (γ : FramedPath K S.normal c)

/-- The frame where a chord begins is one over its covector. -/
theorem FramedPath.adPair_frameAt :
    (adPair (S.frameAt ![γ.startCoord.1, γ.startCoord.2, 0])).1 = imQuat c.start.2 := by
  rw [← γ.torusPoint_start, LinkCoordinates.frameAt, adPair_mul_halfTurn,
    S.isTorusFrame.adPair_eq]
  rfl

/-- The framed chord of a framed path. -/
def FramedPath.framedChord : S.FramedChord where
  curve t := (c.start.1 + (t / Real.pi * c.length) • c.start.2, c.start.2)
  continuousOn := by fun_prop
  norm_eq_one t _ := by
    obtain ⟨-, -, h, -⟩ := c.start_mem
    exact h
  frame := S.frameAt ![γ.startCoord.1, γ.startCoord.2, 0]
  ne t _ h := by
    have h2 : imQuat c.start.2 = -imQuat c.start.2 := (γ.adPair_frameAt S).symm.trans h
    obtain ⟨-, -, h3, -⟩ := c.start_mem
    have h4 : c.start.2 = 0 := by
      ext i
      fin_cases i
      exacts [self_eq_neg.1 (congrArg QuaternionAlgebra.imI h2),
        self_eq_neg.1 (congrArg QuaternionAlgebra.imJ h2),
        self_eq_neg.1 (congrArg QuaternionAlgebra.imK h2)]
    rw [h4, norm_zero] at h3
    exact zero_ne_one h3
  right := ![γ.startCoord.1, γ.startCoord.2, 0]
  right_mem := LinkCoordinates.hasCoordinates_of_eq (by
    rw [zero_div, zero_mul, zero_smul, add_zero, c.unitCovector_curve]
    exact γ.torusPoint_start) rfl
  left := ![γ.finishCoord.1, γ.finishCoord.2, (γ.jump 0 + γ.jump 1 + γ.jump 2) / 2]
  left_mem := LinkCoordinates.hasCoordinates_of_eq (by
    rw [div_self Real.pi_ne_zero, one_mul, c.unitCovector_curve]
    exact γ.torusPoint_finish) (by
    simp only [LinkCoordinates.frameAt, Matrix.cons_val]
    rw [S.isTorusFrame.startCoord_eq γ, mul_assoc, ← halfTurn_add]
    congr 2
    simp only [FramedPath.jump, Matrix.cons_val]
    ring)

/-- It is exact. -/
theorem FramedPath.isExact_framedChord : (γ.framedChord S).IsExact := fun _ _ =>
  γ.adPair_frameAt S

end KnotContact
