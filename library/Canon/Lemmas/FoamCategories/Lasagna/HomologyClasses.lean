/-
Maps on link homology, on the classes of cycles.
-/
import Canon.FoamCategories.Lasagna.LinkHomology

/-!
# Maps on link homology, on the classes of cycles

Linear maps out of the homology of a diagram agree when they do on the classes of homogeneous
cycles, and a graded chain map sends the class of a cycle to the class of its value.
-/

open GlFoam

namespace FoamCat

set_option maxSynthPendingDepth 3

variable {N : ℕ} {D D' : DrawnDiagram} {d : ℤ}

/-- Maps on the homology that agree on the classes of cycles are equal. -/
theorem KhR.ext_mk {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
    {f g : KhR N k D →ₗ[k] M}
    (h : ∀ (i j : ℤ)
      (y : ↥(D.specialPart N ℤ k i j ⊓ LinearMap.ker (D.specialDifferential N ℤ k i (i + 1)))),
      f (KhR.of N k D i j (Submodule.Quotient.mk y)) =
        g (KhR.of N k D i j (Submodule.Quotient.mk y))) : f = g := by
  refine KhR.hom_ext fun i j v => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact h i j y

/-- Classes of equal degree with equal cycles are equal. -/
theorem KhR.of_mk_eq {k : Type} [CommRing k] {i j j' : ℤ} (e : j = j')
    (y : ↥(D.specialPart N ℤ k i j ⊓ LinearMap.ker (D.specialDifferential N ℤ k i (i + 1))))
    (y' : ↥(D.specialPart N ℤ k i j' ⊓ LinearMap.ker (D.specialDifferential N ℤ k i (i + 1))))
    (h : y.1 = y'.1) :
    KhR.of N k D i j (Submodule.Quotient.mk y) =
      KhR.of N k D i j' (Submodule.Quotient.mk y') := by
  subst e
  rw [Subtype.ext h]

/-- The map on homology takes the class of a cycle to that of its image. -/
theorem GradedChainMap.homologyMap_class {k : Type} [CommRing k] (f : GradedChainMap N D D' d)
    (i j : ℤ)
    (y : ↥(D.specialPart N ℤ k i j ⊓ LinearMap.ker (D.specialDifferential N ℤ k i (i + 1)))) :
    f.homologyMap k (KhR.of N k D i j (Submodule.Quotient.mk y)) =
      KhR.of N k D' i (j + d) (Submodule.Quotient.mk (f.cycleMap k i j y)) :=
  f.homologyMap_of i j (Submodule.Quotient.mk y)

end FoamCat
