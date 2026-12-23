/-
Families over spectra as points of charts modulo a group.
-/
import Canon.ClassicalLanglands.AlgebraicStack
import Canon.Lemmas.FurtherProofs.BundleQuotient.Charts

/-!
# Points of charts

Every point of a chart modulo a group, with values in an algebra, is that of a map from a family
over the spectrum of the algebra, and it gives the image of this family in the quotient.

## Main results

* `AlgebraicGeometry.exists_hom_of_spec`: the inverse image of a family along a map from a spectrum.
* `AlgebraicGeometry.QuotientCharts.exists_hom_liesOver`: the family of a point of a chart.
* `AlgebraicGeometry.QuotientCharts.Quotient.q_app`: the image of a family in the quotient.
-/

universe u v w

open CategoryTheory

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {Y : Type w} [Category.{v} Y]
  {π : Y ⥤ Over (Spec (CommRingCat.of k))}

/-- The inverse image of a family along a map from a spectrum. -/
theorem exists_hom_of_spec [π.IsFiberedInGroupoids] {y : Y} {R : Type u} [CommRing R] [Algebra k R]
    (c : (Spec (.of R)).asOver (Spec (.of k)) ⟶ π.obj y) :
    ∃ (z : Y) (e : π.obj z ≅ (Spec (.of R)).asOver (Spec (.of k))) (g : z ⟶ y),
      π.map g = e.hom ≫ c := by
  obtain ⟨z, g, hg⟩ := Functor.IsFiberedInGroupoids.exists_lift (p := π) c
  exact ⟨z, eqToIso (IsHomLift.domain_eq π c g), g, by simpa using (IsHomLift.fac' π c g)⟩

namespace QuotientCharts

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u} {A : QuotientCharts H π ι}
  {R : Type u} [CommRing R] [Algebra k R] {i : ι}

/-- Every point of a chart is that of a map. -/
theorem exists_hom_liesOver [π.IsFiberedInGroupoids] (b : A.B i →ₐ[k] R) :
    ∃ (z : Y) (e : π.obj z ≅ (Spec (.of R)).asOver (Spec (.of k))) (f : z ⟶ A.obj i),
      A.LiesOver e f b := by
  obtain ⟨z, e, g, hg⟩ := exists_hom_of_spec (algHomEquivSpec b ≫ (A.base i).inv)
  exact ⟨z, e, g, by simp [LiesOver, hg]⟩

/-- The image in the quotient of a family that lies over a point of a chart. -/
theorem Quotient.q_app (Q : A.Quotient) {z : Y}
    {e : π.obj z ≅ (Spec (.of R)).asOver (Spec (.of k))} {f : z ⟶ A.obj i} {b : A.B i →ₐ[k] R}
    (h : A.LiesOver e f b) :
    Q.q.app z = e.hom ≫ algHomEquivSpec (b.comp (A.invariants i).val) ≫ Q.chart i := by
  have h₁ := Q.q.naturality f
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at h₁
  rw [← h₁, Q.q_obj, ← Category.assoc, h, Category.assoc, algHomEquivSpec_comp_assoc]

end QuotientCharts

end AlgebraicGeometry
