/-
Borders of smooth sections with compact support over the cylinder.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SobolevFramings
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.TestSections

/-!
# Borders of sections with compact support

A border whose vectors are smooth sections with compact support can be moved in time, carried to an
isomorphic bundle and joined to another one.  The border of classes that it gives is moved in the
same way.

## Main results

* `FurtherProofs.InstantonKnot.Official.isTestBorder_append`: joined borders.
* `FurtherProofs.InstantonKnot.Official.classBorder_transport_shift`: moved borders.
* `FurtherProofs.InstantonKnot.Official.classBorder_transport_append`: a moved border joined to
  one at rest.
-/

open scoped ContDiff
open Set MeasureTheory InstantonWeb InstantonFloer.Admissible
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P Q : BifoldBundle A} {u : FramePairPath A} {τ : FrameZeroForm A}
  {b c : Border (FramePairPath A) (FramePairPath A)}

theorem isTestBorder_transport_shift (hb : IsTestBorder P b) (r : ℝ) :
    IsTestBorder P (b.transport (shift r) (shift (-r))) :=
  ⟨fun j => shift_mem_testSections (hb.1 j) r, fun i => comp_shift_mem_testForms (hb.2 i) (-r)⟩

theorem isTestBorder_transport_conjugate (hτ : P.IsBundleIso Q τ) (hb : IsTestBorder P b) :
    IsTestBorder Q (b.transport (InstantonFloer.Admissible.conjugate τ)
      (InstantonFloer.Admissible.conjugate fun i x => star (τ i x))) :=
  ⟨fun j => conjugate_mem_testSections hτ (hb.1 j), fun i => comp_conjugate_mem_testForms
    (fun i => (starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn (hτ.1 i)) (hb.2 i)⟩

theorem isTestBorder_append (hb : IsTestBorder P b) (hc : IsTestBorder P c) :
    IsTestBorder P (b.append c) :=
  ⟨Fin.addCases
    (fun j => (congrArg (· ∈ testSections P) (Fin.append_left b.ψ c.ψ j)).mpr (hb.1 j))
    fun j => (congrArg (· ∈ testSections P) (Fin.append_right b.ψ c.ψ j)).mpr (hc.1 j),
    Fin.addCases (fun j => (funext fun u => Fin.append_left (b.Q u) (c.Q u) j).symm ▸ hb.2 j)
      fun j => (funext fun u => Fin.append_right (b.Q u) (c.Q u) j).symm ▸ hc.2 j⟩

/-- Paths which vanish almost everywhere do so when they are moved. -/
private theorem shift_mem_nullPaths (hu : u ∈ nullPaths A) (r : ℝ) : shift r u ∈ nullPaths A :=
  fun i => ((measurePreserving_sub_right volume r).prod
    (MeasurePreserving.id (volume : Measure (Coord 3)))).quasiMeasurePreserving.ae (hu i)

theorem classBorder_transport_shift (hb : IsTestBorder P b) (r : ℝ) :
    classBorder (b.transport (shift r) (shift (-r))) =
      (classBorder b).transport (mapClass (shift r)) (mapClass (shift (-r))) := by
  let q (v : FramePairPath A) : SectionClass A := Submodule.Quotient.mk v
  have h1 : (fun j => q (shift r (b.ψ j))) = fun j => q (shift r (q (b.ψ j)).out) :=
    funext fun j => ((Submodule.Quotient.eq _).2
      (shift_mem_nullPaths ((Submodule.Quotient.eq _).1 (Quotient.out_eq _)) r)).symm
  exact congrArg₂ (fun ψ Q => (⟨b.m, b.n, ψ, Q, b.M⟩ : Border (SectionClass A) (SectionClass A)))
    h1 (funext fun u => (hb.classBorder_mk _).symm)

/-- The classes of two borders at two places, the second one at rest. -/
theorem classBorder_transport_append (hb : IsTestBorder P b) (hc : IsTestBorder P c) (r : ℝ) :
    classBorder ((b.transport (shift (-r)) (shift r)).append
      (c.transport (shift 0) (shift (-0)))) =
        ((classBorder b).transport (mapClass (shift (-r))) (mapClass (shift r))).append
          ((classBorder c).transport (mapClass (shift 0)) (mapClass (shift 0))) := by
  have h1 := classBorder_transport_shift hc 0
  have h2 := classBorder_transport_shift hb (-r)
  rw [neg_zero] at h1
  rw [neg_neg] at h2
  rw [neg_zero, InstantonFloer.Admissible.classBorder_append, h1, h2]

end FurtherProofs.InstantonKnot.Official
