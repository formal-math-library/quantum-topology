/-
The degrees of the basis of a full knot complex: the notion of the proofs and the official one.
-/
import Canon.KnotFloer.MappingCone
import Canon.Lemmas.FloerLinks.Staircase.DegreeClasses

/-!
# The degrees of the basis of a full knot complex

The proofs give the basis element `[x, a]` of a full knot complex the degree
`FloerLinks.Staircase.degree M (x, a) = M x + 2 a`.  The official degree is the grading of the
complex `KnotFloer.region`.

## Main results

* `Published2.Links.StaircaseDegree.grading_region`: the degrees agree.
* `Published2.Links.StaircaseDegree.exists_maslov_eq`: the functions `M` on finite sets all occur.
-/

namespace Published2.Links.StaircaseDegree

open KnotFloer

variable {G : Type*}

/-- **The degrees agree.**  For every knot complex `C`, every convex set `S` of levels and every
basis element `[x, a]` of the official complex `C{S}`, its official degree is the degree of the
proofs for the Maslov grading of `C`. -/
theorem grading_region (C : KnotComplex G) {S : Set (ℤ × ℤ)} (hS : S.OrdConnected)
    (p : (region C S hS).basis) :
    (region C S hS).grading p = FloerLinks.Staircase.degree C.maslov p :=
  rfl

/-- Every function `M` on a finite set of generators is the Maslov grading of a knot complex. -/
theorem exists_maslov_eq [Finite G] (M : G → ℤ) : ∃ C : KnotComplex G, C.maslov = M :=
  ⟨{ differential := 0
     maslov := M
     alexander := 0
     finite_generator := ‹_›
     differential_sq := LinearMap.comp_zero _
     maslov_differential := by simp
     alexander_differential := by simp }, rfl⟩

end Published2.Links.StaircaseDegree
