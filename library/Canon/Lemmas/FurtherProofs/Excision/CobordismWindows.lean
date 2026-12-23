/-
The additional perturbations of an excision cobordism as perturbations in windows of the ends.
-/
import Canon.Lemmas.FurtherProofs.Excision.Readings
import Canon.Lemmas.FurtherProofs.Orbifold.Window.Families

/-!
# Additional perturbations of a cobordism

The equation of an excision cobordism has additional perturbations near the beginning of its ends.
Over the orbifold of the cobordism they are perturbations in windows of the ends, if the functions
of the time are the same at both ends.

## Main result

* `FarTopology.Excision.CobordismData.IsEquation.hasWindow`
-/

open Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision.CobordismData

section Term

variable {N : BifoldSlice} {w : Set N.Space} {π : InstantonWeb.Perturbation N.atlas univ w}
  {L : SpinLift N.bundle (univ \ (N.singular ∪ w))} {Q R : SliceTerm N.quaternions}
  {C : FrameOneForm N.atlas}

/-- The perturbation of an end over the orbifold of the slice. -/
private theorem toForm_term (η : EndTerm N.atlas w)
    (hQ : N.IsTermOf Q (π.gradient N.metric L))
    (hR : N.IsTermOf R (η.auxiliary.gradient N.metric L)) (hC : N.bundle.IsConnection C) (s : ℝ) :
    toForm N.metric N.convex_domain (η.term N.metric π L s C) =
      η.cutoff s • Q.toFun (toForm N.metric N.convex_domain (C - N.form)) +
        η.bump s • R.toFun (toForm N.metric N.convex_domain (C - N.form)) := by
  rw [EndTerm.term, toForm_add, toForm_smul, toForm_smul, hQ C hC, hR C hC]

end Term

attribute [local instance] borel

variable {X X' : TwistedLink} [Nonempty X.Y] [Nonempty X'.Y] {T : TorusExcision X X'}
  {S : T.StandardCobordism} [LindelofSpace S.W] {a : TwistedFloerData X (dualClasses T.tori)}
  {b : TwistedFloerData X' (dualClasses T.symm.tori)}
  {E : CobordismData a b S.left S.right S.surface S.curve (dualClasses S.slices)}
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ S.curve}

local instance : BorelSpace S.W := ⟨rfl⟩

variable {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))} {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)}
  {Q R : SliceTerm (a.bundleSlice E.convex_left α).quaternions}
  {Q' R' : SliceTerm (b.bundleSlice E.convex_right β).quaternions} {δ : ℝ}
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex (sliceTerms Q Q') δ}
  {P : Family m.bundle Unit}

/-- **The additional perturbations** act in windows of the ends. -/
theorem IsEquation.hasWindow (hP : IsEquation m P) (hδ : 0 ≤ δ) (hQ : TwistedFloerData.IsTerm Q)
    (hQ' : TwistedFloerData.IsTerm Q') (hR : (a.bundleSlice E.convex_left α).IsTermOf R
      (E.leftTerm.auxiliary.gradient a.metric α.spin))
    (hR' : (b.bundleSlice E.convex_right β).IsTermOf R'
      (E.rightTerm.auxiliary.gradient b.metric β.spin))
    (hφ : E.rightTerm.cutoff = E.leftTerm.cutoff) (hb : E.rightTerm.bump = E.leftTerm.bump) :
    m.ends.HasWindow (fun t => E.leftTerm.cutoff (t + δ - 1)) (fun t => E.leftTerm.bump (t + δ - 1))
      (sliceTerms R R') P where
  metric_eq := hP.metric_eq
  term_eq_zero hA hx := by
    obtain ⟨B, hB, rfl⟩ := m.exists_read_sub_eq hA
    exact (hP.isTermOf B hB).1 _ hx
  term_map {A k t} y hA ht := by
    obtain ⟨B, hB, rfl⟩ := m.exists_read_sub_eq hA
    let D := E.bifoldEnds hα hβ
    have hC := ((D.isPiece k).isConnection_slicePart (D.isPullBack k) (t := D.time δ k t)
      (lt_of_lt_of_eq (by linarith) (D.sign_mul_time δ k t).symm) hB).2
    refine ((hP.isTermOf B hB).2 k (t, y) ht).trans (congrArg liftForm ?_)
    rw [m.slice_read_sub hB k ht]
    rcases k with k | k
    · have h1 : perturb.earlyDistance (D.time δ (.inl k) t) = -1 * t + δ - 1 := by
        show -(t + -1 * (1 + δ)) - 2 = _
        ring
      exact (congrFun (toForm_term (N := E.slices α β (.inl k)) E.leftTerm hQ hR hC _) y).trans
        (by rw [h1]; rfl)
    · have h1 : perturb.lateDistance (D.time δ (.inr k) t) = 1 * t + δ - 1 := by
        show t + 1 * (1 + δ) - 2 = _
        ring
      exact (congrFun (toForm_term (N := E.slices α β (.inr k)) E.rightTerm hQ' hR' hC _) y).trans
        (by rw [h1, hφ, hb]; rfl)

end FarTopology.Excision.CobordismData
