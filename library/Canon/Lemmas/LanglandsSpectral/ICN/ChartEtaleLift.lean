import Canon.Lemmas.LanglandsSpectral.ICN.BundleEtaleLift
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.ChartSquare
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyCategory

/-!
# Families of torsors lift to a chart after étale coverings

A family of torsors on two charts all whose primes lie under families with a map from the family
of a chart of bundles, affine and smooth over the stack, receives a map from that family after a
faithfully flat étale extension of its algebra.

## Main results

* `LanglandsSpectral.ChartFamily.exists_etale_lift`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

namespace LanglandsSpectral.ChartFamily

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Maps from a base change: every map of algebras out of the algebra of a family lifts. -/
theorem exists_map_lift {C : TwoChartCurve k} (c : ChartFamily H C) {R : CommAlgCat.{u} k}
    (φ : c.base ⟶ R) :
    ∃ (c' : ChartFamily H C) (m : c ⟶ c') (h : c'.base = R),
      m.base ≫ eqToHom h = φ := by
  obtain ⟨T', ⟨w⟩⟩ := c.family.exists_hom φ.hom
  exact ⟨⟨R, T'⟩, ⟨φ, w⟩, rfl, Category.comp_id _⟩

variable [IsAlgClosed k] [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {R : Type u} [CommRing R] [Algebra k R] {TR : TwoChartTorsor H C.toTwoChartCurve R}

/-- **Families lift to a chart after étale coverings.** -/
theorem exists_etale_lift (M : Model TR)
    (hM : (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
      (@IsAffineHom ⊓ @Smooth) M.obj) (c : ChartFamily H C.toTwoChartCurve)
    (hc : ∀ q : PrimeSpectrum c.base, ∃ (c' : ChartFamily H C.toTwoChartCurve) (m : c ⟶ c')
      (_ : (⟨CommAlgCat.of k R, TR⟩ : ChartFamily H C.toTwoChartCurve) ⟶ c'),
        q ∈ Set.range (PrimeSpectrum.comap m.base.hom.toRingHom)) :
    ∃ (c' : ChartFamily H C.toTwoChartCurve) (m : c ⟶ c')
      (_ : (⟨CommAlgCat.of k R, TR⟩ : ChartFamily H C.toTwoChartCurve) ⟶ c'),
        m.base.hom.toRingHom.Etale ∧ m.base.hom.toRingHom.FaithfullyFlat := by
  obtain ⟨Mc⟩ := nonempty_model c.family
  obtain ⟨T', _, _, g, hEt, hff, Q', r, hr, ⟨χ⟩⟩ :=
    exists_etale_map_of_isSchematicAt hM (Q := Mc.E) fun y ↦ by
      obtain ⟨c', m, n, z, hz⟩ := hc y
      obtain ⟨M'⟩ := nonempty_model c'.family
      exact ⟨M'.obj, Mc.map M' m.map, M.map M' n.map, z, hz⟩
  obtain ⟨TT, MT, v, hv⟩ := exists_model_hom C
    (⟨(Spec (.of T')).asOver (Spec (.of k)), Q'⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k))))
    (R := T') (𝟙 _)
  obtain ⟨g', w, hw⟩ := Mc.exists_map MT (v ≫ r)
  obtain ⟨a, u, -⟩ := M.exists_map MT (v ≫ χ)
  obtain rfl : g' = g := algHomEquivSpec.injective (by
    refine (congrArg Bun.Hom.base hw).trans ?_
    change v.base ≫ r.base = _
    rw [hv, hr]
    exact Category.id_comp _)
  exact ⟨⟨CommAlgCat.of k T', TT⟩, ⟨CommAlgCat.ofHom g', w⟩, ⟨CommAlgCat.ofHom a, u⟩, hEt, hff⟩

end LanglandsSpectral.ChartFamily
