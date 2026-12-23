import Canon.LanglandsStatement.ExtensionByZero
import Canon.Lemmas.ClassicalLanglands.DifferentialOperators.SmoothCoordinates
import Canon.Lemmas.LanglandsStatement.SupportedExtUniv

/-!
# The parts of a pure-dimensional scheme

For a scheme smooth of relative dimension `d` over a field the part of dimension `d` is everything
and the other parts are empty; the sections supported in everything are all sections and those
supported in nothing are zero.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite ClassicalLanglands

namespace LanglandsStatement

section Sheaf

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (M : SheafOfModules.{u} R)

/-- The sections supported in everything are all sections. -/
theorem isIso_sectionsSupportedInι {U : Opens X} (hU : U = ⊤) :
    IsIso (sectionsSupportedInι M U) :=
  ⟨toSectionsSupportedIn M (U := U) (fun x => by simp [hU]), rfl, rfl⟩

/-- The sheaf of sections supported in nothing is zero. -/
theorem isZero_sectionsSupportedIn {U : Opens X} (hU : U = ⊥) :
    Limits.IsZero (sectionsSupportedIn M U) := by
  subst hU
  rw [Limits.IsZero.iff_id_eq_zero]
  apply SheafOfModules.hom_ext
  ext W s
  obtain ⟨W⟩ := W
  exact Subtype.ext (eq_zero_of_mem_supportedIn_bot M (s := s.1) s.2)

end Sheaf

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (d : ℕ)
  [SmoothOfRelativeDimension d X.hom]

/-- A scheme smooth of relative dimension `d` is its part of dimension `d`. -/
theorem dimensionLocus_eq_top : dimensionLocus X d = ⊤ := by
  refine eq_top_iff.2 (le_sSup (show SmoothOfRelativeDimension d
    ((⊤ : X.left.Opens).ι ≫ X.hom) from ?_))
  have := smoothOfRelativeDimension_comp 0 d (⊤ : X.left.Opens).ι X.hom
  rwa [Nat.zero_add] at this

/-- A scheme smooth of relative dimension `d` has no part of another dimension. -/
theorem dimensionLocus_eq_bot {n : ℕ} (h : n ≠ d) : dimensionLocus X n = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (h ?_).elim
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth d X.hom
  obtain ⟨m, T, hT, hxT, hTm⟩ := exists_standardSmooth_nhd x
  exact (eq_of_mem_dimensionLocus hT hTm hxT hx).trans (eq_of_mem_dimensionLocus hT hTm hxT
    ((dimensionLocus_eq_top X d).ge (show x ∈ (⊤ : X.left.Opens) from trivial))).symm

end LanglandsStatement
