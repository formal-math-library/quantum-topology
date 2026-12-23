import Canon.Lemmas.JonesRep.Rotations
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Basic

/-!
# Representations used to test the density notions

* `JonesRep.definingRep m`: the special unitary group `SU(m)` acting on `ℂ^m`.
* `JonesRep.rotationRep`: the free group on two generators acting on `ℂ²` through the
  rotations by one radian about two axes; its image is dense in `SU(2)`.
-/

open Matrix

namespace JonesRep

noncomputable section

/-- The defining representation of the special unitary group `SU(m)` on `ℂ^m`: a matrix acts
on column vectors by multiplication. -/
def definingRep (m : ℕ) :
    Representation ℂ (specialUnitaryGroup (Fin m) ℂ) (Fin m → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin m) (Fin m) ℂ ≃ₐ[ℂ] _).toAlgHom.toMonoidHom.comp
    (specialUnitaryGroup (Fin m) ℂ).subtype

/-- In the standard basis, the matrix of an element of `SU(m)` in the defining representation is
that element. -/
theorem toMatrix_definingRep (m : ℕ) (u : specialUnitaryGroup (Fin m) ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin m)) (Pi.basisFun ℂ (Fin m)) (definingRep m u) = u.1 := by
  rw [LinearMap.toMatrix_eq_toMatrix']
  exact LinearMap.toMatrix'_toLin' u.1

/-- The rotations by one radian about two axes, as elements of `SU(2)`. -/
def rotationGen : Fin 2 → specialUnitaryGroup (Fin 2) ℂ :=
  ![⟨rotZ 1, rotZ_mem_specialUnitaryGroup 1⟩, ⟨rotX 1, rotX_mem_specialUnitaryGroup 1⟩]

/-- The representation of the free group on two generators on `ℂ²` that sends the generators
to the rotations by one radian about two axes. -/
def rotationRep : Representation ℂ (FreeGroup (Fin 2)) (Fin 2 → ℂ) :=
  (definingRep 2).comp (FreeGroup.lift rotationGen)

/-- The first generator acts through the diagonal matrix with the entries `e^i` and `e^{-i}`. -/
theorem rotationRep_of_zero (v : Fin 2 → ℂ) : rotationRep (FreeGroup.of 0) v =
    !![Complex.exp Complex.I, 0; 0, Complex.exp (-Complex.I)] *ᵥ v := by
  have h : rotationRep (FreeGroup.of 0) = definingRep 2 (rotationGen 0) := by
    simp [rotationRep]
  rw [h]
  change (rotationGen 0).1 *ᵥ v = _
  simp [rotationGen, rotZ]

/-- The second generator acts through the matrix with the entries `cos 1` on the diagonal and
`i sin 1` off it. -/
theorem rotationRep_of_one (v : Fin 2 → ℂ) : rotationRep (FreeGroup.of 1) v =
    !![Complex.cos 1, Complex.I * Complex.sin 1; Complex.I * Complex.sin 1, Complex.cos 1] *ᵥ v := by
  have h : rotationRep (FreeGroup.of 1) = definingRep 2 (rotationGen 1) := by
    simp [rotationRep]
  rw [h]
  change (rotationGen 1).1 *ᵥ v = _
  simp [rotationGen, rotX]

/-- In the standard basis, the matrix of a word in the representation by rotations is its image
in `SU(2)`. -/
theorem toMatrix_rotationRep (g : FreeGroup (Fin 2)) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 2)) (Pi.basisFun ℂ (Fin 2)) (rotationRep g) =
      (FreeGroup.lift rotationGen g).1 :=
  toMatrix_definingRep 2 _

/-- The matrices of the free group on the two rotations form a submonoid whose closure
contains `SU(2)`. -/
theorem mem_closure_range_rotationRep {u : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ specialUnitaryGroup (Fin 2) ℂ) :
    u ∈ closure (Set.range fun g : FreeGroup (Fin 2) =>
      LinearMap.toMatrix (Pi.basisFun ℂ (Fin 2)) (Pi.basisFun ℂ (Fin 2)) (rotationRep g)) := by
  set φ : FreeGroup (Fin 2) →* Matrix (Fin 2) (Fin 2) ℂ :=
    (specialUnitaryGroup (Fin 2) ℂ).subtype.comp (FreeGroup.lift rotationGen) with hφ
  have hrange : (Set.range fun g : FreeGroup (Fin 2) =>
      LinearMap.toMatrix (Pi.basisFun ℂ (Fin 2)) (Pi.basisFun ℂ (Fin 2)) (rotationRep g)) =
      (MonoidHom.mrange φ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext A
    simp only [Set.mem_range, toMatrix_rotationRep, MonoidHom.coe_mrange]
    rfl
  rw [hrange]
  have hZ : rotZ 1 ∈ MonoidHom.mrange φ := ⟨FreeGroup.of 0, by simp [hφ, rotationGen]⟩
  have hX : rotX 1 ∈ MonoidHom.mrange φ := ⟨FreeGroup.of 1, by simp [hφ, rotationGen]⟩
  have hinvZ : ((⟨rotZ 1, rotZ_mem_specialUnitaryGroup 1⟩ : specialUnitaryGroup (Fin 2) ℂ)⁻¹ :
      specialUnitaryGroup (Fin 2) ℂ).1 = rotZ (-1) := by
    have : (⟨rotZ 1, rotZ_mem_specialUnitaryGroup 1⟩ : specialUnitaryGroup (Fin 2) ℂ)⁻¹ =
        ⟨rotZ (-1), rotZ_mem_specialUnitaryGroup (-1)⟩ := by
      rw [inv_eq_iff_mul_eq_one]
      ext1
      simp only [Submonoid.coe_mul, Submonoid.coe_one]
      rw [← rotZ_add]; simp [rotZ_zero]
    rw [this]
  have hinvX : ((⟨rotX 1, rotX_mem_specialUnitaryGroup 1⟩ : specialUnitaryGroup (Fin 2) ℂ)⁻¹ :
      specialUnitaryGroup (Fin 2) ℂ).1 = rotX (-1) := by
    have : (⟨rotX 1, rotX_mem_specialUnitaryGroup 1⟩ : specialUnitaryGroup (Fin 2) ℂ)⁻¹ =
        ⟨rotX (-1), rotX_mem_specialUnitaryGroup (-1)⟩ := by
      rw [inv_eq_iff_mul_eq_one]
      ext1
      simp only [Submonoid.coe_mul, Submonoid.coe_one]
      rw [← rotX_add]; simp [rotX_zero]
    rw [this]
  have hZ' : rotZ (-1) ∈ MonoidHom.mrange φ :=
    ⟨(FreeGroup.of 0)⁻¹, by simp [hφ, rotationGen, hinvZ]⟩
  have hX' : rotX (-1) ∈ MonoidHom.mrange φ :=
    ⟨(FreeGroup.of 1)⁻¹, by simp [hφ, rotationGen, hinvX]⟩
  exact mem_closure_of_rotations_mem _ hZ hZ' hX hX' hu

end

end JonesRep
