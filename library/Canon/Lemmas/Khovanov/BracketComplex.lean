/-
The Khovanov bracket of a planar diagram as a cochain complex of modules.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Homology.Pieces

/-!
# The Khovanov bracket as a cochain complex

`KhovanovB.bracketHomology R D i j` is defined as a module of cycles modulo boundaries.  For a
planar diagram the chains of a fixed degree `j` form a cochain complex of `R`-modules graded by
the height, and `KhovanovB.bracketHomology` is its homology in the sense of Mathlib.

* `KhovanovB.exists_cochainComplex_homology`: there is a cochain complex whose module in height
  `i` is the module of the chains of height `i` and degree `j`, whose differential is the
  Khovanov differential, and whose homology in height `i` is `KhovanovB.bracketHomology R D i j`.
-/

namespace KhovanovB

open Diagram

universe u

/-- For a planar diagram `D` and a degree `j` there is a cochain complex of `R`-modules whose
module in height `i` is identified with the chains of height `i` and degree `j` of `D`, whose
differential corresponds to the Khovanov differential, and whose homology in height `i`, in the
sense of Mathlib, is isomorphic to `KhovanovB.bracketHomology R D i j`. -/
theorem exists_cochainComplex_homology (R : Type u) [CommRing R] {D : PD} (hD : D.IsPlanar)
    (j : ℤ) :
    ∃ (C : CochainComplex (ModuleCat.{u} R) ℤ) (e : ∀ i, C.X i ≃ₗ[R] ↥(bracketPiece R D i j)),
      (∀ (i : ℤ) (x : C.X i),
        ((e (i + 1) ((C.d i (i + 1)).hom x) : ↥(bracketPiece R D (i + 1) j)) :
          EnhancedState D → R) = differential R D (e i x : ↥(bracketPiece R D i j))) ∧
      ∀ i, Nonempty (C.homology i ≃ₗ[R] bracketHomology R D i j) := by
  have hP : ∀ i, ∀ x ∈ bracketPiece R D i j, differential R D x ∈ bracketPiece R D (i + 1) j :=
    fun i x hx => differential_mem_bracketPiece R hD hx
  have hd : ∀ i, ∀ x ∈ bracketPiece R D i j, differential R D (differential R D x) = 0 :=
    fun i x _ => LinearMap.congr_fun (differential_comp_differential R hD) x
  refine ⟨ModuleComplex.ofPieces (differential R D) (fun i => bracketPiece R D i j) hP hd,
    fun i => LinearEquiv.refl R _, fun i x => ?_, fun i => ⟨?_⟩⟩
  · exact ModuleComplex.ofPieces_d_apply (differential R D) (fun i => bracketPiece R D i j) hP hd
      rfl x
  · exact ModuleComplex.ofPiecesHomologyEquiv (differential R D) (fun i => bracketPiece R D i j)
      hP hd i

end KhovanovB
