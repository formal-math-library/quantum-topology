/-
The linearised equation over the parts of a slice.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.SliceParts
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Operator

/-!
# The linearised equation over the parts of a slice

A slice is the disjoint union of parts.  Then the linearised equation at a path of connections
restricts to the parts.  If the path moves over one part only, the equation differs from the one at
a constant path only over this part.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.AreLocalParts.restrictJets`: forms restrict to a part.
* `FurtherProofs.Orbifold.SliceDatum.AreLocalParts.extendLp`: functions are extended by zero.
* `FurtherProofs.Orbifold.SliceDatum.AreLocalParts.jetEquiv`: forms and their restrictions.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.AreLocalParts.operator_eq_add`: **the linearised equation**
  along a path which moves over one part.
-/

open scoped Quaternion
open MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm pathForm)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum.AreLocalParts

section Restrictions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {π : Type*} {P : π → SliceDatum J} {N : SliceDatum J}
  {j : ∀ a, OpenPartialHomeomorph (P a).Slice N.Slice}
  (h : AreLocalParts P (fun _ : Fin 1 => N) (fun _ => 0) j) (a : π)
include h

private theorem isIdentification_cylinder : (P a).bundle.cylinder.imaginaryForms.IsIdentification
    N.bundle.cylinder.imaginaryForms ((OpenPartialHomeomorph.refl ℝ).prod (j a)) :=
  (h.isClopenPart a).isIdentification.cylinder.forms.restrict _ _

variable [J.Boundaryless]

/-- Forms over the cylinder are restricted to the part `a`. -/
def restrictJets : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
    (P a).bundle.cylinder.imaginaryForms.jets :=
  (h.areRestrictions.areParts.cylinder.isSharedCutoff a).cutJets (h.isIdentification_cylinder a)

theorem isJet_restrictJets {K : N.bundle.cylinder.imaginaryForms.jets}
    {w : ℝ × N.Slice → ImaginaryForm 4} (hK : N.bundle.cylinder.imaginaryForms.IsJet K.1 w) :
    (P a).bundle.cylinder.imaginaryForms.IsJet (h.restrictJets a K).1 fun p => w (p.1, j a p.2) :=
  (congrArg ((P a).bundle.cylinder.imaginaryForms.IsJet _) (funext fun _ => one_smul ℝ _)).mp
    ((h.areRestrictions.areParts.cylinder.isSharedCutoff a).isJet_cutJets
      (h.isIdentification_cylinder a) hK)

/-- Functions on the part `a` of the cylinder are extended by zero. -/
def extendLp : Lp (ImaginaryForm 4) 2 (P a).frame.cylinder.volume →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume :=
  (h.areRestrictions.areParts.cylinder.isSharedCutoff a).symm.cutLp _

end Restrictions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {π : Type*} {P : π → SliceDatum J} {N : SliceDatum J}
  {j : ∀ a, OpenPartialHomeomorph (P a).Slice N.Slice}
  (h : AreLocalParts P (fun _ : Fin 1 => N) (fun _ => 0) j)
  {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

variable [Fintype π]

/-- **Forms over the cylinder** are families of such forms over the parts. -/
def jetEquiv : N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ]
    ∀ k, (P k).bundle.cylinder.imaginaryForms.jets :=
  h.areRestrictions.areParts.cylinder.jetEquiv h.isIdentification_cylinder

theorem jetEquiv_apply (u : N.bundle.cylinder.imaginaryForms.jets) (k : π) :
    h.jetEquiv u k = h.restrictJets k u :=
  rfl

/-- **The linearised equation over the parts.** -/
theorem lpEquiv_operator (ha : N.bundle.IsConnectionPath a)
    (hA : N.bundle.cylinder.theory.IsField (pathForm a)) (k : π)
    (u : N.bundle.cylinder.imaginaryForms.jets) :
    h.areRestrictions.areParts.cylinder.lpEquiv _ (N.operator (pathForm a) u) k =
      (P k).operator (pathForm fun t => a t ∘ j k) (h.restrictJets k u) := by
  obtain ⟨C, hC⟩ := N.frame.exists_isSobolevPiece_cylinder
  choose C' hC' using fun k => (P k).frame.exists_isSobolevPiece_cylinder
  have hA' : (P k).bundle.cylinder.theory.IsField (pathForm fun t => a t ∘ j k) :=
    ⟨((h.isClopenPart k).isConnectionPath_comp ha).isConnection_pathForm,
      hA.2.imp fun K hK p => hK (p.1, j k p.2)⟩
  rw [operator_eq hA (N.bundle.cylinder.imaginaryForms.isEmbedded hC),
    operator_eq hA' ((P k).bundle.cylinder.imaginaryForms.isEmbedded (hC' k))]
  exact h.areRestrictions.lpEquiv_sliceDeriv _ (fun k =>
    (P k).bundle.cylinder.imaginaryForms.isEmbedded (hC' k)) hA.1 hA.2 u k hA'.1 hA'.2

theorem lpEquiv_extendLp [DecidableEq π] (k : π)
    (f : Lp (ImaginaryForm 4) 2 (P k).frame.cylinder.volume) :
    h.areRestrictions.areParts.cylinder.lpEquiv _ (h.extendLp k f) = Pi.single k f := by
  set e : ∀ l, Lp (ImaginaryForm 4) 2 (P l).frame.cylinder.volume := Pi.single k f with he
  have h1 : (∑ l, h.extendLp l ∘L .proj l) e = h.extendLp k f := by
    rw [sum_apply, Finset.sum_eq_single k (fun l _ hl => ?_) fun hk =>
      (hk (Finset.mem_univ k)).elim]
    · change h.extendLp k (e k) = _
      rw [he, Pi.single_eq_same]
    · change h.extendLp l (e l) = 0
      rw [he, Pi.single_eq_of_ne hl, map_zero]
  exact (ContinuousLinearEquiv.eq_symm_apply _).1 h1.symm

theorem lpEquiv_limitLine (A : {B // N.term.IsCritical B}) (k : π)
    (u : N.bundle.cylinder.imaginaryForms.jets) :
    h.areRestrictions.areParts.cylinder.lpEquiv _ (N.limitLine A u) k =
      (P k).limitLine (h.restrict k A) (h.restrictJets k u) := by
  rw [← N.operator_eq_limitLine A (), ← (P k).operator_eq_limitLine (h.restrict k A) ()]
  exact h.lpEquiv_operator A.2.1.path (isField_constant A.2.1) k u

/-- **The linearised equation along a path which moves over one part.** -/
theorem operator_eq_add {A : {B // N.term.IsCritical B}} (ha : N.bundle.IsConnectionPath a)
    (hA : N.bundle.cylinder.theory.IsField (pathForm a)) {i : π}
    (hi : ∀ k ≠ i, ∀ t, a t ∘ j k = A.1 ∘ j k) (u : N.bundle.cylinder.imaginaryForms.jets) :
    N.operator (pathForm a) u = N.limitLine A u + h.extendLp i
      ((P i).operator (pathForm fun t => a t ∘ j i) (h.restrictJets i u) -
        (P i).limitLine (h.restrict i A) (h.restrictJets i u)) := by
  classical
  refine (h.areRestrictions.areParts.cylinder.lpEquiv _).injective (funext fun k => ?_)
  rw [map_add, Pi.add_apply, h.lpEquiv_extendLp, h.lpEquiv_operator ha hA, h.lpEquiv_limitLine]
  rcases eq_or_ne k i with rfl | hk
  · rw [Pi.single_eq_same, add_sub_cancel]
  · rw [Pi.single_eq_of_ne hk, add_zero, funext (hi k hk),
      ← (P k).operator_eq_limitLine (h.restrict k A) ()]
    rfl

end FurtherProofs.Orbifold.SliceDatum.AreLocalParts
