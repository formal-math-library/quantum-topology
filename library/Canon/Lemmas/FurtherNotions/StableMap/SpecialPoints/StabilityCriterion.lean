import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.ArithmeticGenus
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.Extension
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.NodalAutomorphisms
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.RationalCurve
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.Restriction

/-!
# The stability criterion with special points

A map from a nodal curve to the projective line has finitely many automorphisms if and only if each
component that it contracts has sufficiently many special points, that is points on other
components: three on a projective line, and one on a curve of arithmetic genus one.

## Main results

* `FurtherNotions.StableMap.finite_automorphisms_iff`
* `FurtherNotions.StableMap.isStableMap_iff`
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet StatementNotions.GromovWitten

noncomputable section

namespace FurtherNotions.StableMap

variable {C : Scheme.{0}} (φ : C ⟶ (projectiveLine ℂ).left)

/-- Each component of a curve that is contracted by a map has sufficiently many special points:
three if it is a projective line, and one if its arithmetic genus is one. -/
def HasSpecialPoints : Prop :=
  ∀ (E : Scheme.{0}) [IsIntegral E] (i : E ⟶ C) [IsClosedImmersion i],
    Set.range i ∈ irreducibleComponents C → (φ '' Set.range i).Subsingleton →
    ((∃ e : E ≅ (projectiveLine ℂ).left,
        e.hom ≫ (projectiveLine ℂ).hom = i ≫ φ ≫ (projectiveLine ℂ).hom) →
      3 ≤ (specialPoints i).ncard) ∧
    ((∀ [HasDerivedCategory.{1} E.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)],
        Module.finrank ℂ (Scheme.Modules.cohomologyModule (i ≫ φ ≫ (projectiveLine ℂ).hom)
          (SheafOfModules.unit E.ringCatSheaf) 1) = 1) →
      1 ≤ (specialPoints i).ncard)

/-- A component has sufficiently many special points if and only if twice its genus, the number of
its special points and twice the number of its nodes have a sum above two. -/
theorem hasSpecialPoints_iff [IsProper (φ ≫ (projectiveLine ℂ).hom)]
    (hp : ∀ x, HasAxesChart (φ ≫ (projectiveLine ℂ).hom) x) :
    HasSpecialPoints φ ↔ ∀ (E : Scheme.{0}) [IsIntegral E] (i : E ⟶ C) [IsClosedImmersion i],
      Set.range i ∈ irreducibleComponents C → (φ '' Set.range i).Subsingleton →
      letI := functionFieldAlgebra (i ≫ φ ≫ (projectiveLine ℂ).hom)
      2 < 2 * CurveField.genus ℂ E.functionField + (specialPoints i).ncard +
        2 * (nodes (i ≫ φ ≫ (projectiveLine ℂ).hom)).ncard := by
  refine forall₂_congr fun E _ => forall₂_congr fun i _ => forall₂_congr fun hi _ => ?_
  have h := isNodalCurve_component i hp hi
  have h1 := @IsNodalCurve.finrank_cohomology _ _ _ h
  rw [h.exists_iso_projectiveLine_iff, ← Set.ncard_eq_zero h.finite_nodes]
  refine ⟨fun ⟨h3, h4⟩ => ?_, fun hlt => ⟨fun h3 => by omega, fun h4 => ?_⟩⟩
  · by_contra hle
    have h5 := fun h6 => h4 fun {_ _} => h1.trans h6
    omega
  · let _ := HasDerivedCategory.standard E.Modules
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℂ)
    have h5 := h1.symm.trans h4
    omega

/-- **A map from a nodal curve to the projective line has finitely many automorphisms** if and only
if each component that it contracts has sufficiently many special points. -/
theorem finite_automorphisms_iff [IsProper (φ ≫ (projectiveLine ℂ).hom)]
    (hp : ∀ x, HasAxesChart (φ ≫ (projectiveLine ℂ).hom) x) :
    Finite {e : C ≅ C // e.hom ≫ φ = φ} ↔ HasSpecialPoints φ := by
  rw [hasSpecialPoints_iff φ hp]
  refine ⟨fun hfin E _ i _ hi hφ => ?_, fun h => finite_automorphisms_of_components φ hp
    fun E _ i _ hi hφ => ?_⟩
  · by_contra hle
    have hinf := (isNodalCurve_component i hp hi).infinite_automorphisms
      (finite_specialPoints i hp hi) (fun _ => isClosed_of_mem_specialPoints i hp hi)
      (disjoint_specialPoints i hp hi) (not_lt.1 hle)
    have := isReduced_of_hasAxesChart hp
    choose d hdp hid hd using fun e => exists_extension_iso i hp hi (e := e)
    refine hinf (Set.finite_coe_iff.1 (Finite.of_injective (fun e => (⟨d e.1 e.2.1 e.2.2, ?_⟩ :
      {d : C ≅ C // d.hom ≫ φ = φ})) fun e e' he => ?_))
    · refine (ext_of_apply_eq (projectiveLine ℂ).hom Set.univ isClosed_univ.isLocallyClosed
        dense_univ (fun x _ _ => Eq.symm ?_) (by rw [Category.assoc, hdp])).symm
      by_cases hx : x ∈ Set.range i
      · obtain ⟨y, rfl⟩ := hx
        have h1 : (d e.1 e.2.1 e.2.2).hom (i y) = i (e.1.hom y) :=
          congr($(hid e.1 e.2.1 e.2.2) y)
        exact (congrArg φ h1).trans (hφ ⟨_, ⟨_, rfl⟩, rfl⟩ ⟨_, ⟨_, rfl⟩, rfl⟩)
      · exact congrArg φ (hd e.1 e.2.1 e.2.2 x hx)
    · have h1 := congrArg (i ≫ ·.1.hom) he
      exact Subtype.ext (Iso.ext ((cancel_mono i).1
        ((hid e.1 e.2.1 e.2.2).symm.trans (h1.trans (hid e'.1 e'.2.1 e'.2.2)))))
  · exact (isNodalCurve_component i hp hi).finite_automorphisms (finite_specialPoints i hp hi)
      (fun _ => isClosed_of_mem_specialPoints i hp hi) (disjoint_specialPoints i hp hi)
      (h E i hi hφ)

/-- **The stable maps** from connected nodal curves are those for which each contracted component
has sufficiently many special points. -/
theorem isStableMap_iff {g d : ℕ} :
    IsStableMap φ g d ↔ IsProper (φ ≫ (projectiveLine ℂ).hom) ∧ ConnectedSpace C ∧
      (∀ x, HasAxesChart (φ ≫ (projectiveLine ℂ).hom) x) ∧
      (∀ [HasDerivedCategory.{1} C.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)],
        Module.finrank ℂ (Scheme.Modules.cohomologyModule (φ ≫ (projectiveLine ℂ).hom)
          (SheafOfModules.unit C.ringCatSheaf) 1) = g) ∧
      (∀ η : (projectiveLine ℂ).left, IsGenericPoint η Set.univ → φ.finrank η = d) ∧
      HasSpecialPoints φ := by
  refine ⟨fun h => ?_, fun ⟨_, hc, hp, hg, hd, h⟩ =>
    ⟨‹_›, hc, hp, hg, hd, (finite_automorphisms_iff φ hp).2 h⟩⟩
  have := h.isProper
  exact ⟨h.isProper, h.connectedSpace, h.exists_etale, h.genus, h.degree,
    (finite_automorphisms_iff φ h.exists_etale).1 h.finite_automorphisms⟩

end FurtherNotions.StableMap
