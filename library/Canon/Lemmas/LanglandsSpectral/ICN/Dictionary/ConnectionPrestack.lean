import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyPrestack
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PoleFamily

/-!
# Families with connections as prestacks in groupoids

A connection has exactly one image under a map of families, so the families with a connection
along vertices of the diagram of connections with poles form a prestack in groupoids over that
of families of torsors on two charts.

## Main definitions

* `LanglandsSpectral.PoleChart.connectionFamilies`: the prestack.
* `LanglandsSpectral.PoleChart.connectionFamiliesForget`: forgetting the connection, as a map of
  prestacks.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry

namespace LanglandsSpectral.PoleChart

variable {k : Type u} [Field k] [CharZero k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X)
  {J : Type (u + 1)} [Category.{u} J] (ι : J ⥤ PoleVertex.{u})

variable {H P} in
omit [CharZero k] [Algebra.Smooth k H] in
/-- A map of families factors uniquely through another over a map of algebras. -/
theorem existsUnique_lift_comp {a b c : ChartFamily H P.C} (φ : a ⟶ b)
    (g : (ChartFamily.algebra H P.C).obj b ⟶ (ChartFamily.algebra H P.C).obj c) (ψ : a ⟶ c)
    (h : (ChartFamily.algebra H P.C).map ψ = (ChartFamily.algebra H P.C).map φ ≫ g) :
    ∃! χ : b ⟶ c, (ChartFamily.algebra H P.C).map χ = g ∧ φ ≫ χ = ψ := by
  have : Functor.IsStronglyCocartesian (ChartFamily.algebra H P.C)
      ((ChartFamily.algebra H P.C).map φ) φ :=
    (chartFamilies H P.C).isStronglyCocartesian φ
  have : (ChartFamily.algebra H P.C).IsHomLift ((ChartFamily.algebra H P.C).map φ ≫ g) ψ := by
    rw [← h]
    exact IsHomLift.map (ChartFamily.algebra H P.C) ψ
  obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ := Functor.IsStronglyCocartesian.universal_property'
    (p := ChartFamily.algebra H P.C) (f := (ChartFamily.algebra H P.C).map φ) (φ := φ) g ψ
  refine ⟨χ, ⟨(IsHomLift.eq_of_isHomLift (ChartFamily.algebra H P.C) g χ).symm, hc⟩,
    fun χ' hχ' => hu χ' ⟨?_, hχ'.2⟩⟩
  exact hχ'.1 ▸ IsHomLift.map (ChartFamily.algebra H P.C) χ'

/-- **The prestack of families with a connection** along vertices of the diagram. -/
def connectionFamilies : ClassicalPrestack k where
  toBasedCategory :=
    BasedCategory.ofFunctor (ConnectionFamily.forget H P ι ⋙ ChartFamily.algebra H P.C)
  exists_lift a S f :=
    let φ : a.family ⟶ ⟨S, (a.family.family.exists_hom f.hom).choose⟩ :=
      ⟨f, (a.family.family.exists_hom f.hom).choose_spec.some⟩
    let A := (Connection.existsUnique_isPushforward φ a.conn).choose
    let φ' : a ⟶ ⟨_, A⟩ :=
      ⟨φ, (Connection.existsUnique_isPushforward φ a.conn).choose_spec.1⟩
    ⟨⟨_, A⟩, φ',
      IsHomLift.map (ConnectionFamily.forget H P ι ⋙ ChartFamily.algebra H P.C) φ'⟩
  isStronglyCocartesian {a b} φ :=
    ClassicalPrestack.isStronglyCocartesian_of_unique _ φ fun {c} g ψ h => by
      obtain ⟨χ, ⟨hg, hc⟩, hu⟩ := existsUnique_lift_comp (H := H) φ.map g ψ.map h
      obtain ⟨A, hA, -⟩ := Connection.existsUnique_isPushforward χ b.conn
      obtain rfl : A = c.conn := (Connection.existsUnique_isPushforward ψ.map a.conn).unique
        (hc ▸ φ.isPushforward.comp hA) ψ.isPushforward
      exact ⟨⟨χ, hA⟩, ⟨hg, ConnectionFamily.hom_ext hc⟩, fun χ' hχ' =>
        ConnectionFamily.hom_ext
          (hu χ'.map ⟨hχ'.1, congrArg ConnectionFamily.Map.map hχ'.2⟩)⟩

/-- Forgetting the connection. -/
def connectionFamiliesForget :
    (connectionFamilies H P ι).toBasedCategory ⥤ᵇ (chartFamilies H P.C).toBasedCategory where
  toFunctor := ConnectionFamily.forget H P ι

end LanglandsSpectral.PoleChart

end
