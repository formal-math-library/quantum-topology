/-
The class of the bigon in the first symmetric product of the plane.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerTheory.StripExamples.SymBigon

/-!
# The bigon between the real axis and the unit circle

The upper half of the unit disc is a bigon between the real axis and the unit circle.  Its class, in
the first symmetric product of the plane, has Maslov index one; it covers the half disc once and
nothing else.

## Main definition

* `HeegaardFloer.PlaneModel.symBigonClass`: this class of Whitney disks from `-1` to `1`.
-/

open FloerTheory.StripExamples

noncomputable section

namespace HeegaardFloer.PlaneModel

/-- The class of the upper half of the unit disc in the first symmetric product of the plane. -/
def symBigonClass : WhitneyClass (torus axis) (torus arc) (symPlane fun _ => -1)
    (symPlane fun _ => 1) :=
  MaslovTransport.classEquiv symPlane.toHomeomorph (fun _ => rfl) axis arc _ _ bigonClass

theorem isMaslovIndex_symBigonClass_iff (μ : ℤ) :
    IsMaslovIndex axis arc symBigonClass μ ↔ μ = 1 :=
  (ComplexTransport.hasClassMaslovIndex_classEquiv_iff symPlane (fun _ => rfl) axis arc _ μ).trans
    (hasClassMaslovIndex_bigon_iff _ μ)

/-- A class of disks from a point to itself has Maslov index zero. -/
theorem isMaslovIndex_self_iff {x : ℂ}
    (φ : WhitneyClass (torus axis) (torus arc) (symPlane fun _ => x) (symPlane fun _ => x))
    (μ : ℤ) : IsMaslovIndex axis arc φ μ ↔ μ = 0 := by
  obtain ⟨ψ, rfl⟩ := (MaslovTransport.classEquiv symPlane.toHomeomorph (fun _ => rfl) axis arc
    (fun _ => x) (fun _ => x)).surjective φ
  exact (ComplexTransport.hasClassMaslovIndex_classEquiv_iff symPlane (fun _ => rfl) axis arc ψ
    μ).trans (hasClassMaslovIndex_same_iff x ψ μ)

theorem isClassMultiplicity_symBigonClass_iff (p : ℂ) (n : ℤ) :
    FloerAnalysis.IsClassMultiplicity axis arc p symBigonClass n ↔
      HasClassMultiplicity (fun p : Fin 1 → ℂ => p) axis arc p bigonClass n :=
  ComplexTransport.hasClassMultiplicity_classEquiv_iff symPlane.toHomeomorph (fun _ => rfl) axis arc
    p _ n

open Classical in
/-- Off the two curves the class covers the half disc once and nothing else. -/
theorem isClassMultiplicity_symBigonClass_iff_ite {p : ℂ} (hp : ‖p‖ ≠ 1) (him : p.im ≠ 0) (n : ℤ) :
    FloerAnalysis.IsClassMultiplicity axis arc p symBigonClass n ↔
      n = if ‖p‖ < 1 ∧ 0 < p.im then 1 else 0 := by
  rw [isClassMultiplicity_symBigonClass_iff]
  split_ifs with h
  · exact hasClassMultiplicity_bigonClass_iff_of_im_pos h.1 h.2
  · refine hasClassMultiplicity_bigonClass_iff_of_off ?_
    rcases hp.lt_or_gt with h1 | h1
    · exact Or.inl ⟨h1, (not_lt.1 fun h2 => h ⟨h1, h2⟩).lt_of_ne him⟩
    · exact Or.inr ⟨h1, him⟩

end HeegaardFloer.PlaneModel
