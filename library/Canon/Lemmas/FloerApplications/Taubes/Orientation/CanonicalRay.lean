/-
Canonical framings induce the canonical orientation of the determinant line of an elliptic end.
-/
import Canon.Lemmas.FloerApplications.Taubes.CanonicalFraming
import Canon.Lemmas.FloerApplications.Taubes.Orientation.CanonicalFraming
import Canon.Lemmas.Supplements.DeterminantLine.ComplexFraming

/-!
# The canonical orientation of the determinant line of an elliptic end

The operator of an elliptic end deforms through Fredholm operators to a complex linear one, whose
determinant line is oriented by the complex structure.  The orientation of the determinant line of
the end that is carried to this one is the canonical orientation.  It is the one that the canonical
framings induce.

## Main result

* `FarFloer.Taubes.isCanonicalFraming_iff_exists_ray`
-/

open Set SingularInstanton Module
open Supplements.DeterminantLine (Line IsInducedBy IsContinuousOrientation IsComplexOrientation
  isInducedBy_iff_isComplexOrientation transportSign_iff_exists_ray)
open EmbeddedContact.Ends (IsSymmetricLoop)
open scoped TensorProduct

noncomputable section

namespace FarFloer.Taubes

variable {S : ℝ → ℂ →L[ℝ] ℂ} {b : Border CylinderField CylinderField}

/-- **Canonical framings induce the canonical orientation** of the determinant line of the end: the
orientations of the determinant lines along a deformation depend continuously on the time `r`, and
the last one is that of the complex structure `I`, the multiplication by `i`. -/
theorem isCanonicalFraming_iff_exists_ray {I : cylinderSubmodule →ₗ[ℝ] cylinderSubmodule}
    (hI : ∀ u s t, (I u : CylinderField) s t = Complex.I * (u : CylinderField) s t) :
    IsCanonicalFraming S b ↔ ∃ P, IsEllipticDeformation P S ∧
      b.IsFraming (cylinderOperator (switchedPotential S fun t => complexPart (S t)))
        cylinderFields cylinderFields cylinderForms ∧
      ∃ (hD : ∀ r ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : cylinderSubmodule =>
          cylinderOperator (switchedPotential (P r) fun t => complexPart (S t)) u)
        (o : ∀ r (hr : r ∈ Icc (0 : ℝ) 1), Ray ℝ (Line (hD r hr) cylinderSubmodule)),
        IsContinuousOrientation cylinderForms o ∧ IsInducedBy b (o 0 (by simp)) ∧
          IsComplexOrientation I I (o 1 (by simp)) := by
  refine exists_congr fun P => and_congr_right fun hP => ?_
  obtain ⟨rfl, -, hr, hc⟩ := id hP
  have hS (r : ℝ) (h : r ∈ Icc (0 : ℝ) 1) : IsSymmetricLoop (P r) :=
    ⟨(hr r h).1, (hr r h).2.1, (hr r h).2.2.1⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hJ (u : cylinderSubmodule) : rotateField u = I u := funext₂ fun s t => (hI u s t).symm
  have hI2 (u : cylinderSubmodule) : I (I u) = -u := Subtype.ext <| by
    rw [← hJ, ← hJ, rotateField_rotateField]
    rfl
  let K : CylinderField →ₗ[ℝ] CylinderField := IsLinearMap.mk' rotateField
    ⟨fun f g => funext₂ fun s t => mul_add _ _ _,
      fun r f => funext₂ fun s t => mul_smul_comm r Complex.I (f s t)⟩
  have key {c : Border CylinderField CylinderField} (hcf : c.IsComplexFraming
      (cylinderOperator (switchedPotential (P 1) fun t => complexPart (P 0 t)))
      (fun f s t => Complex.I * f s t) (fun f s t => Complex.I * f s t) cylinderFields
      cylinderFields cylinderForms) (hD : IsLinearMap ℝ fun u : cylinderSubmodule =>
        cylinderOperator (switchedPotential (P 1) fun t => complexPart (P 0 t)) u)
      (o : Ray ℝ (Line hD cylinderSubmodule)) : IsInducedBy c o ↔ IsComplexOrientation I I o :=
    isInducedBy_iff_isComplexOrientation hJ hJ hI2 hI2 (K' := K) hJ
      (fun u _ => hP.commutes u) hcf o
  constructor
  · rintro ⟨c, hcf, h⟩
    obtain ⟨hb, -, hD, o, ho, h2, h3⟩ := (transportSign_iff_exists_ray
      (U0 := cylinderSubmodule) (T0 := cylinderSubmodule) 1).1 h
    exact ⟨hb, hD, o, ho, h2, (key hcf _ _).1 (by rwa [one_smul] at h3)⟩
  · rintro ⟨hb, hD, o, ho, h2, h3⟩
    obtain ⟨c, hcf, -⟩ := exists_isComplexFraming_switched (hS 1 h1) (hr 1 h1).2.2.2
      (isSymmetricLoop_complexPart (hS 0 h0)) hc fun t => complexPart_commutes (P 0 t)
    obtain ⟨-, -, -, -, -, -, -, hcf'⟩ := id hcf
    exact ⟨c, hcf, (transportSign_iff_exists_ray
      (U0 := cylinderSubmodule) (T0 := cylinderSubmodule) 1).2 ⟨hb, hcf', hD, o, ho, h2, by
        rw [one_smul]
        exact (key hcf _ _).2 h3⟩⟩

end FarFloer.Taubes
