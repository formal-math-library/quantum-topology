/-
Framed quadruples of turned rectangles.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Flip
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.FramedQuadruple

/-!
# Framed quadruples of turned rectangles

The turned rectangle has the same four tori in the next cyclic order, so the same four frames
frame it; the pairs that come in the other order have the negated angles.  A shift of the first
angle at the lower end gives a framed quadruple with the same frames as well.

## Main definitions

* `FloerTheory.RectangleSigns.reversedTori`: framed tori in the other order.
* `FloerTheory.RectangleSigns.FramedQuadruple.turned`: the quadruple of the turned rectangle.
* `FloerTheory.RectangleSigns.FramedQuadruple.shifted`: the first angle at the lower end shifted.

## Main results

* `FloerTheory.RectangleSigns.FramedQuadruple.angles_turned`: the angles of the turned one.
-/

open Set FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}

/-- The framed tori in the other order: the frames exchanged, the angles negated. -/
def reversedTori (G : FramedTori (d := d) Ta Tb) : FramedTori (d := d) Tb Ta where
  frameα := G.frameβ
  frameβ := G.frameα
  angle q := -G.angle q
  bijective_α := G.bijective_β
  bijective_β := G.bijective_α
  image_α := G.image_β
  image_β := G.image_α
  smooth_α := G.smooth_β
  smooth_β := G.smooth_α
  isGeneric q hq := isGeneric_neg (G.isGeneric q ⟨hq.2, hq.1⟩)
  rotation q hq w := by
    have he : TR.endRotation (G.angle q) 1 (TR.endRotation (-G.angle q) 1 w) = w := by
      rw [← mul_apply_eq_comp, ← endRotation_add, add_neg_cancel]
      ext i
      simp
    rw [G.rotation q ⟨hq.2, hq.1⟩, he]

namespace FramedQuadruple

variable (F : FramedQuadruple (d := d) Ta Tb Tc Td)

/-- The quadruple of the turned rectangle: the same frames along the subsets in the next order. -/
def turned : FramedQuadruple (d := d) Tb Tc Td Ta where
  abc := F.bcd
  acd :=
    { ab := F.bd
      bc := reversedTori F.acd.ac
      ac := reversedTori F.abc.ab
      frame_α := fun q hq => (F.frame_b q hq).symm
      frame_β := fun q hq => (F.frame_d q hq).symm
      frame_γ := fun q hq => by
        show F.acd.ac.frameα q = F.abc.ab.frameα q
        rw [F.acd.frame_α q hq, F.ac_eq, F.abc.frame_α q hq] }
  bd := reversedTori F.abc.ac
  ac_eq := rfl
  frame_b q hq := (F.abc.frame_γ q hq).symm
  frame_d q hq := F.abc.frame_α q hq

/-- The frames of the turned quadruple extend smoothly near each point. -/
theorem ExtendsLocally.turned {F : FramedQuadruple (d := d) Ta Tb Tc Td} (hF : F.ExtendsLocally) :
    F.turned.ExtendsLocally :=
  ⟨hF.bcd, ⟨hF.2.2, hF.2.1.2.2.symm, hF.1.1.symm⟩, hF.1.2.2.symm⟩

/-- The first angle at the lower end shifted by `n` whole turns, with the same frames. -/
def shifted (n : ℤ) : FramedQuadruple (d := d) Ta Tb Tc Td where
  abc := { F.abc with ab := shiftAngle F.abc.ab n }
  acd := F.acd
  bd := F.bd
  ac_eq := F.ac_eq
  frame_b := F.frame_b
  frame_d := F.frame_d

/-- The frames of the shifted quadruple extend smoothly near each point. -/
theorem ExtendsLocally.shifted {F : FramedQuadruple (d := d) Ta Tb Tc Td} (hF : F.ExtendsLocally)
    (n : ℤ) : (F.shifted n).ExtendsLocally :=
  hF

/-- The shifted quadruple has the same frames on the edges and at the ends. -/
theorem frames_shifted (n : ℤ) (x y z v : X) :
    (F.shifted n).edgeFrame = F.edgeFrame ∧
      (F.shifted n).endFrames x y z v = F.endFrames x y z v :=
  ⟨rfl, rfl⟩

/-- The angles of the shifted quadruple. -/
theorem angles_shifted (n : ℤ) (x y z v : X) (k : ℤ) :
    (F.shifted n).angles x y z v k = ![shiftEnd n (F.abc.ab.angle x), F.abc.bc.angle y,
      F.acd.bc.angle z, shiftEnd k (F.acd.ac.angle v)] :=
  rfl

/-- **The angles of the turned quadruple.** -/
theorem angles_turned (x y z v : X) (k : ℤ) :
    F.turned.angles y z v x k = ![F.abc.bc.angle y, F.acd.bc.angle z, -F.acd.ac.angle v,
      shiftEnd k (-F.abc.ab.angle x)] :=
  rfl

end FramedQuadruple

end FloerTheory.RectangleSigns

end
