/-
The discs that the hat differential of a pair of families of circles counts are rigid disks.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints
import Canon.Published2.IndexOneDisks

/-!
# The discs of a pair of families in a multi-diagram

The classes `FloerAnalysis.MultiDiagram.DiscClass` of discs between two generators are the homotopy
classes of Whitney disks between the two tori. The discs `FloerAnalysis.MultiDiagram.DiscPoints`
that the hat differential counts are, for two different families of circles, the unparametrised
holomorphic disks of Maslov index one with multiplicity zero at the basepoints. If the two families
are the same, the latter are those discs whose class has no second Maslov index.

## Main results

* `Published2.Links.FloerAnalysis.discClass_eq`: the classes agree.
* `Published2.Links.FloerAnalysis.exists_discPoints_equiv`: the discs agree for two different
  families.
* `Published2.Links.FloerAnalysis.exists_discPoints_subtype_equiv`: the comparison for all families.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold

namespace Published2.Links.FloerAnalysis

variable {n : ℕ} (D : MultiDiagram n) {i j : Fin n} (x y : D.Generator i j)

/-- The classes of discs between two generators are the homotopy classes of Whitney disks between
the tori of the two families of circles. -/
theorem discClass_eq : D.DiscClass x y =
    WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 y.1 :=
  rfl

variable (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
  TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

/-- For any two families of circles, equal or not, the unparametrised disks of Maslov index one with
multiplicity zero at the basepoints are the counted discs whose class has no second Maslov index,
with the same classes and orbits. -/
theorem exists_discPoints_subtype_equiv :
    ∃ e : {p : D.DiscPoints J x y //
        ∀ μ, IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) p.1.1 μ → μ = 1} ≃
          IndexOneDisks.DisksOver (range ∘ D.curve i) (range ∘ D.curve j) J D.w x.1 y.1 0,
      ∀ p, (e p).1.1 = p.1.1.1 ∧ Subtype.val (e p).2 = p.1.2.1 :=
  ⟨{  toFun := fun p => ⟨⟨p.1.1.1, fun μ => ⟨p.2 μ, fun h => h ▸ p.1.1.2.2⟩, p.1.1.2.1⟩, p.1.2⟩
      invFun := fun p => ⟨⟨⟨p.1.1, p.1.2.2, (p.1.2.1 1).2 rfl⟩, p.2⟩, fun μ => (p.1.2.1 μ).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, fun _ => ⟨rfl, rfl⟩⟩

/-- For two different families of circles the discs that the hat differential counts are the
unparametrised disks of Maslov index one with multiplicity zero at the basepoints, with the same
classes and orbits. -/
theorem exists_discPoints_equiv (hij : i ≠ j) :
    ∃ e : D.DiscPoints J x y ≃
        IndexOneDisks.DisksOver (range ∘ D.curve i) (range ∘ D.curve j) J D.w x.1 y.1 0,
      ∀ p, (e p).1.1 = p.1.1 ∧ Subtype.val (e p).2 = p.2.1 := by
  obtain ⟨e, he⟩ := exists_discPoints_subtype_equiv D x y J
  refine ⟨(Equiv.subtypeUnivEquiv fun p μ hμ => ?_).symm.trans e, fun p => he _⟩
  exact (DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.transverse i j hij) p.1.1).unique hμ p.1.2.2

end Published2.Links.FloerAnalysis
