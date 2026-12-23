/-
Closed three-manifolds with data of instanton homology as orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.ExistsRegular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Matrix
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Counts
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.NormalSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Proofs.OfficialSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UnitForms

/-!
# Closed three-manifolds with data of instanton homology as orbifolds

A closed three-manifold with data of its instanton homology is an orbifold with such data.  The
generators, their degrees and the numbers of trajectories are the same.

## Main definitions

* `FurtherProofs.Orbifold.plainFloer A`: the orbifold.
* `FurtherProofs.Orbifold.plainGenerator A`: its generators are those of the manifold.

## Main results

* `FurtherProofs.Orbifold.degree_plainFloer`: the degrees.
* `FurtherProofs.Orbifold.differential_plainFloer`: the numbers of trajectories.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Manifold
open FurtherProofs.InstantonKnot (officialSigns)

noncomputable section

namespace FurtherProofs.Orbifold

attribute [local instance] plainSpace

variable (A : InstantonKnot.FloerSlice)

private theorem exists_unitForm :
    ∃ v : (plainSlice A.datum).UnitForm, v.toFun = A.unitForm.toFun :=
  SliceDatum.exists_unitForm_of_isSmooth
    (((isPlain_plainSlice (N := A.datum)).trivial ℝ).forms.isSmooth_iff.2 A.unitForm.isSmooth)
      A.unitForm.norm_eq_one

private theorem differential_self (s : A.Generator) : A.differential s s = 0 := by
  by_contra h
  have h1 := InstantonKnot.FloerSlice.parity_of_differential_ne_zero h
  simp at h1

/-- **The entries of the differential** are whole numbers. -/
private theorem exists_intCast_eq (s t : A.datum.CriticalClass) :
    ∃ n : ℤ, (n : ℂ) = A.differential (A.classEquiv s) (A.classEquiv t) := by
  classical
  obtain rfl | hst := eq_or_ne s t
  · exact ⟨0, by rw [differential_self, Int.cast_zero]⟩
  obtain ⟨e⟩ := A.nonempty_orientedFrame
  obtain ⟨S, hS⟩ := A.exists_isClock e t
  obtain ⟨ρ, hρ⟩ := ((InstantonKnot.isOfficial_officialSigns A).outgoing hS.isIndicator).exists
  obtain ⟨-, h⟩ := hρ ρ ⟨by linarith, by linarith⟩ (ρ + 1) (by linarith) s t
  refine ⟨_, h.trans ?_⟩
  simp [hst]

private theorem isCoherent : SliceDatum.IsCoherent
    (fun s => A.degree ((plainClass A.datum).symm s)) (plainSigns (officialSigns A)) := by
  have h1 := (SliceDatum.isPlain_cylinder A.datum).isCoherent_signs isPlain_cylinderBundle
    isPlain_sliceFamily (InstantonKnot.isOfficial_officialSigns A).isCoherent
  rw [SliceDatum.IsCoherent]
  convert h1 using 1
  · exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  · exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  · rfl

/-- **A closed three-manifold** with data of its instanton homology, as an orbifold. -/
def plainFloer : FloerSlice where
  datum := plainSlice A.datum
  isLocallyDouble := (isInvolutive_plainSpace (𝓡 3) A.datum.Slice).isLocallyDouble
  connectedSpace := inferInstanceAs (ConnectedSpace A.datum.Slice)
  isSmoothTerm_term := isPlain_plainSlice.isSmoothTerm_ofTerm A.isSmoothTerm_term
  isRegular := isPlain_plainSlice.isRegular_ofTerm A.isRegular
  isRegularTo x := by
    rw [(SliceDatum.isPlain_cylinder A.datum).withLimits_eq isPlain_cylinderBundle x]
    exact isPlain_sliceFamily.isRegularTo isPlain_cylinderBundle
      ((A.isRegularUpTo.mono (by norm_num)).isRegularTo _)
  exists_isSmoothTerm_detects := by
    obtain ⟨𝓣, h1, h2, h3⟩ := A.exists_isSmoothTerm_detects
    exact ⟨_, h1.image _, forall_mem_image.2 fun S hS =>
      isPlain_plainSlice.isSmoothTerm_ofTerm (h2 S hS), isPlain_plainSlice.detects_ofTerm h3⟩
  exists_isSmoothTerm_isClock s := by
    obtain ⟨e⟩ := A.nonempty_orientedFrame
    obtain ⟨s, rfl⟩ := (plainClass A.datum).surjective s
    obtain ⟨S, h1, h2⟩ := A.exists_isSmoothTerm_isClock e s
    exact ⟨_, isPlain_plainSlice.isSmoothTerm_ofTerm h1, isClock_plainSlice h2⟩
  unitForm := (exists_unitForm A).choose
  isSmooth_unitForm := by
    rw [SliceDatum.UnitForm.IsSmooth, (exists_unitForm A).choose_spec]
    exact ((isPlain_plainSlice (N := A.datum)).trivial ℝ).forms.isSmooth_iff.2 A.unitForm.isSmooth
  degree s := A.degree ((plainClass A.datum).symm s)
  hasParity_cylinder := hasParity_plainSlice A.hasParity_cylinder
  signs := plainSigns (officialSigns A)
  isNormal := (InstantonKnot.exists_isNormal_officialSigns A).elim fun _ h =>
    exists_isNormal_plainSigns (exists_unitForm A).choose_spec h
  isCoherent := isCoherent A
  differential s t := (exists_intCast_eq A ((plainClass A.datum).symm s)
    ((plainClass A.datum).symm t)).choose
  differential_self s := Int.cast_injective (α := ℂ) <| by
    rw [(exists_intCast_eq A _ _).choose_spec, differential_self, Int.cast_zero]
  isCount := isCount_plainSigns (InstantonKnot.isOfficial_officialSigns A).toIsCount fun s t => by
    rw [(exists_intCast_eq A _ _).choose_spec, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- **The generators** of the orbifold are those of the manifold. -/
def plainGenerator : (plainFloer A).Generator ≃ A.Generator :=
  (plainClass A.datum).symm.trans A.classEquiv

variable {A}

theorem degree_plainFloer (s : (plainFloer A).Generator) :
    (plainFloer A).degree s = A.parity (plainGenerator A s) := rfl

/-- **The numbers of trajectories** are the same. -/
theorem differential_plainFloer (s t : (plainFloer A).Generator) :
    ((plainFloer A).differential s t : ℂ) =
      A.differential (plainGenerator A s) (plainGenerator A t) :=
  (exists_intCast_eq A _ _).choose_spec

end FurtherProofs.Orbifold
