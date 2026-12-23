import Canon.Lemmas.FurtherTheory.DerivedGeometry.Sheaves.SupportedSection
import Canon.Lemmas.DerivedGeometry.DG.ResolvedAlgebras
import Mathlib.Analysis.Complex.Basic

/-!
# A family of modules that does not respect base change

Over `ℚ` let a semifree algebra have the property that it has no map to `ℚ`.  The section of the
family of modules supported there is zero at `ℚ`, but at a resolution of `ℂ` it is that algebra:
it is no sheaf on the point, as the base change of zero is zero.

## Main results

* `FurtherTheory.exists_section_not_isCoCartesianEdge`.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry CommDGAlgCat

namespace FurtherTheory

/-- Having no map to the ground ring passes along maps. -/
theorem passesAlongMaps_isEmpty_hom (G : CommDGAlgCat.{0} ℚ) :
    PassesAlongMaps fun R : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} => IsEmpty (R.1 ⟶ G) :=
  fun R S χ h => ⟨fun g => h.false ((constIncl R.1).app (op ⦋0⦌) ≫ χ ≫ pointValue S.1 ≫ g)⟩

/-- The complex numbers, as a dg algebra over the rational numbers in degree zero. -/
noncomputable abbrev complexAlgebra : CommDGAlgCat.{0} ℚ :=
  CommDGAlgCat.ofAlgebra ℚ ℂ

/-- The unit of a semifree resolution of the complex numbers is no boundary. -/
theorem d_resolution_ne_one (y : (semifreeResolution complexAlgebra).obj.carrier) :
    (semifreeResolution complexAlgebra).obj.d y ≠ 1 := fun h => by
  have := (resolutionProj complexAlgebra).hom.map_d y
  rw [h, map_one] at this
  exact one_ne_zero (α := ℂ) this

/-- A semifree resolution of the complex numbers has no map to the rational numbers, which have no
square root of `-1`. -/
theorem isEmpty_resolution_hom :
    IsEmpty (semifreeResolution complexAlgebra ⟶ groundAlgebra ℚ) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨x, hx⟩ := surjective_resolutionProj complexAlgebra
    (fun m hm a ha => eq_zero_of_mem_degreeZeroDeg hm.ne ha) Complex.I
  obtain ⟨c, hc, hdc⟩ := resolutionProj_exists_primitive complexAlgebra
    ((semifreeResolution complexAlgebra).obj.d x) ((resolutionProj complexAlgebra).hom.map_d x)
    ((semifreeResolution complexAlgebra).obj.d_d x)
  have hz : (semifreeResolution complexAlgebra).obj.d (x - c) = 0 := by
    rw [map_sub, hdc, sub_self]
  have hpz : (resolutionProj complexAlgebra).hom.toAlgHom (x - c) = Complex.I := by
    rw [map_sub, hc, sub_zero, hx]
  obtain ⟨b, -, hb⟩ := resolutionProj_exists_primitive complexAlgebra ((x - c) * (x - c) + 1)
    (by
      rw [map_add, map_mul, map_one, hpz]
      exact (congrArg (· + 1) Complex.I_mul_I).trans (neg_add_cancel 1))
    (by rw [map_add, Twist.d_mul, d_one, hz, zero_mul, mul_zero, add_zero, add_zero])
  have hq : φ.hom.toAlgHom ((x - c) * (x - c) + 1) = 0 := by
    rw [← hb]
    exact φ.hom.map_d b
  rw [map_add, map_mul, map_one] at hq
  have h0 : ∀ q : ℚ, q * q + 1 ≠ 0 := fun q h => by nlinarith [mul_self_nonneg q]
  exact h0 _ hq

/-- There is a section of the family of modules over semifree algebras over `ℚ`, by single modules,
that is not coCartesian on some map of algebras. -/
theorem exists_section_not_isCoCartesianEdge :
    ∃ s : DGAlgebra ℚ ⟶ moduleFamily ℚ, s ≫ moduleFamilyToAlgebra ℚ = 𝟙 _ ∧
      s ≫ moduleFamilyToNFin ℚ = SSet.const (NFin.pt.{1} 1) ∧
      ∃ e : (DGAlgebra ℚ) _⦋1⦌, ¬ InfinityCat.IsCoCartesianEdge (moduleFamilyProj ℚ) (s.app _ e) :=
  let hP := passesAlongMaps_isEmpty_hom (groundAlgebra ℚ)
  ⟨supportedSection hP, supportedSection_toAlgebra hP, supportedSection_toNFin hP, _,
    not_isCoCartesianEdge_supportedSection hP (R := ⟨groundAlgebra ℚ, isSemifree_groundAlgebra ℚ⟩)
      (S := ⟨semifreeResolution complexAlgebra, isSemifree_semifreeResolution _⟩)
      (fromGround _) (fun h => h.false (𝟙 _)) isEmpty_resolution_hom d_resolution_ne_one⟩

end FurtherTheory
