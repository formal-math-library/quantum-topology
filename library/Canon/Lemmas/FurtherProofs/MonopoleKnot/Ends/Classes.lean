/-
The gauge classes of the allowed monopoles on a slice.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Basic

/-!
# Classes of allowed monopoles

The generators of monopole Floer theory on a slice are the gauge classes of its allowed monopoles.
They are irreducible classes of critical points on the blow-up, and the trajectories between them
are the flow lines of pairs.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.IsGenerator D x`: the allowed monopoles.
* `FurtherProofs.MonopoleKnot.SliceDatum.CriticalClass D`: their classes.
* `FurtherProofs.MonopoleKnot.SliceDatum.CriticalClass.IsRepresentedBy a x`: the monopoles of a
  class.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.CriticalClass.IsRepresentedBy.iff`: the monopoles of a
  class are gauge equivalent.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsGenerator.exists_isRepresentedBy`: generators have a
  class.
* `FurtherProofs.MonopoleKnot.SliceDatum.isTrajectory_iff`: trajectories are flow lines.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- Gauge transformations preserve the allowed pairs. -/
theorem gaugeField_mem_allowed_iff (D : SliceDatum) {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
    {x : MonopoleFloer.Field D.Slice} :
    gaugeField D.isLocalFrameOn D.field g x ∈ D.allowed ↔ x ∈ D.allowed :=
  ⟨fun h => gaugeField_inv_gaugeField (he := D.isLocalFrameOn) D.field_ne_zero hg x ▸
    D.gaugeField_mem _ _ (inv_mem_gaugeGroup hg) h, D.gaugeField_mem g x hg⟩

/-- The *generators* of the Floer complex: the allowed monopoles. -/
structure IsGenerator (D : SliceDatum) (x : MonopoleFloer.Field D.Slice) : Prop extends
    IsMonopole D.isLocalFrameOn D.field D.perturbation x where
  mem_allowed : x ∈ D.allowed

/-- The gauge classes of the generators, as classes of critical points on the blow-up. -/
def CriticalClass (D : SliceDatum) : Type :=
  {a : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation //
    ∃ x ∈ D.allowed, a.IsRepresentedBy _ _ _ (blowUp D.frame x)}

variable {D : SliceDatum}

namespace CriticalClass

instance : CoeOut D.CriticalClass
    (MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation) := ⟨fun a => a.1⟩

/-- The monopole `x` is in the class `a`. -/
def IsRepresentedBy (a : D.CriticalClass) (x : MonopoleFloer.Field D.Slice) : Prop :=
  a.1.IsRepresentedBy _ _ _ (blowUp D.frame x)

/-- Each class contains a monopole. -/
theorem exists_isRepresentedBy (a : D.CriticalClass) : ∃ x, a.IsRepresentedBy x :=
  a.2.imp fun _ h => h.2

variable {a b : D.CriticalClass} {x y : MonopoleFloer.Field D.Slice}

namespace IsRepresentedBy

/-- The members of a class are monopoles. -/
theorem isMonopole (h : a.IsRepresentedBy x) :
    IsMonopole D.isLocalFrameOn D.field D.perturbation x :=
  isMonopole_of_isCriticalPoint h.choose

/-- Gauge transforms are in the same class. -/
protected theorem gaugeField (h : a.IsRepresentedBy x) {g : D.Slice → ℂ}
    (hg : g ∈ gaugeGroup D.Slice) :
    a.IsRepresentedBy (gaugeField D.isLocalFrameOn D.field g x) := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  exact (isRepresentedBy_blowUp_iff D.field_ne_zero h.isMonopole
    (h.isMonopole.gaugeField D.isTame D.field_ne_zero hn hg) h).2 ⟨g, hg, rfl⟩

/-- The monopoles of a class are gauge equivalent. -/
theorem iff (hx : a.IsRepresentedBy x) :
    a.IsRepresentedBy y ↔ ∃ g ∈ gaugeGroup D.Slice,
      y = MonopoleFloer.gaugeField D.isLocalFrameOn D.field g x :=
  ⟨fun hy => (isRepresentedBy_blowUp_iff D.field_ne_zero hx.isMonopole hy.isMonopole hx).1 hy,
    fun ⟨_, hg, h⟩ => h ▸ hx.gaugeField hg⟩

/-- The members of a class are generators. -/
theorem isGenerator (hx : a.IsRepresentedBy x) : D.IsGenerator x := by
  obtain ⟨y, hy, h⟩ := a.2
  obtain ⟨_, hg, rfl⟩ := (iff (a := a) h).1 hx
  exact ⟨hx.isMonopole, D.gaugeField_mem _ y hg hy⟩

/-- A monopole has only one class. -/
theorem eq (ha : a.IsRepresentedBy x) (hb : b.IsRepresentedBy x) : a = b :=
  Subtype.ext (ha.choose_spec.symm.trans hb.choose_spec)

end IsRepresentedBy

end CriticalClass

/-- Classes of monopoles are irreducible. -/
theorem CriticalClass.mem_irreducibleClasses (a : D.CriticalClass) :
    a.1 ∈ irreducibleClasses D.isLocalFrameOn D.field D.perturbation :=
  let ⟨_, h⟩ := a.exists_isRepresentedBy
  ⟨_, h, (isConfiguration_blowUp D.isLocalFrameOn h.isMonopole.smooth
    h.isMonopole.spinor_ne_zero).2⟩

/-- Classes of monopoles are not boundary stable. -/
theorem CriticalClass.notMem_stableClasses (a : D.CriticalClass) :
    a.1 ∉ stableClasses D.isLocalFrameOn D.field D.perturbation := fun ⟨_, hc, hr, _⟩ =>
  let ⟨_, hc', hr'⟩ := a.mem_irreducibleClasses
  hr'.ne' ((radius_eq_of_isRepresentedBy hc' hc).trans hr)

/-- Classes of monopoles are not boundary unstable. -/
theorem CriticalClass.notMem_unstableClasses (a : D.CriticalClass) :
    a.1 ∉ unstableClasses D.isLocalFrameOn D.field D.perturbation := fun ⟨_, hc, hr, _⟩ =>
  let ⟨_, hc', hr'⟩ := a.mem_irreducibleClasses
  hr'.ne' ((radius_eq_of_isRepresentedBy hc' hc).trans hr)

/-- The points of the blow-up in a class are irreducible. -/
theorem CriticalClass.radius_ne_zero (a : D.CriticalClass) {c : BlownUp D.Slice}
    (h : a.1.IsRepresentedBy _ _ _ c) : c.radius ≠ 0 :=
  let ⟨_, hc, hr⟩ := a.mem_irreducibleClasses
  (radius_eq_of_isRepresentedBy h hc).trans_ne hr.ne'

/-- The points of the blow-up in a class lie over its monopoles. -/
theorem CriticalClass.isRepresentedBy_blowDown (a : D.CriticalClass) {c : BlownUp D.Slice}
    (h : a.1.IsRepresentedBy _ _ _ c) : a.IsRepresentedBy c.blowDown :=
  (congrArg (a.1.IsRepresentedBy _ _ _)
    (blowUp_blowDown h.choose.1 (a.radius_ne_zero h))).mpr h

/-- **The trajectories between classes** are the flow lines between their monopoles. -/
theorem isTrajectory_iff {a b : D.CriticalClass} {γ : ℝ → BlownUp D.Slice} :
    IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ ↔
      ∃ x y z, a.IsRepresentedBy x ∧ b.IsRepresentedBy y ∧
        IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z ∧
          γ = fun t => blowUp D.frame (z t) := by
  refine (MonopoleKnot.isTrajectory_iff D.contMDiff_field D.field_ne_zero D.isTame
    a.mem_irreducibleClasses b.mem_irreducibleClasses).trans ?_
  exact ⟨fun ⟨x, y, z, _, _, h⟩ => ⟨x, y, z, h⟩, fun ⟨x, y, z, ha, hb, h⟩ =>
    ⟨x, y, z, ha.isMonopole, hb.isMonopole, ha, hb, h⟩⟩

namespace IsGenerator

variable {x : MonopoleFloer.Field D.Slice} (hx : D.IsGenerator x)
include hx

/-- **Generators have a class.** -/
theorem exists_isRepresentedBy : ∃ a : D.CriticalClass, a.IsRepresentedBy x :=
  ⟨⟨_, x, hx.mem_allowed, hx.isCriticalPoint, rfl⟩, hx.isCriticalPoint, rfl⟩

/-- Gauge transforms of generators are generators. -/
protected theorem gaugeField {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :
    D.IsGenerator (MonopoleFloer.gaugeField D.isLocalFrameOn D.field g x) :=
  let ⟨_, h⟩ := hx.exists_isRepresentedBy
  (h.gaugeField hg).isGenerator

end IsGenerator

end FurtherProofs.MonopoleKnot.SliceDatum
