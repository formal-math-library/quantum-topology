import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.ChartSquare
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.BundleChart
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Cover
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.UniversalConnection

/-!
# A smooth cover of the stack of local systems

For a reductive group one family of bundles over a smooth algebra is affine and smooth over the
stack of bundles and is met by all bundles with connection over fields. Its universal connection is
a smooth cover of the stack of local systems by a scheme of finite type.

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_isSmoothCover`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open ClassicalLanglands.Picard (TwoChartCover)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **The stack of local systems has a smooth cover** by a scheme of finite type. -/
theorem exists_isSmoothCover (hH : HopfAlgebra.IsReductive k (A := H))
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
    {F : C.toTwoChartCurve.CoordinateFields} (hF : F.IsDual) :
    ∃ (P : Type u) (_ : CommRing P) (_ : Algebra k P) (_ : Algebra.FiniteType k P)
      (U : TwoChartTorsor H C.toTwoChartCurve P) (DU : U.Connection F), IsSmoothCover DU := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨R₀, _, _, _, Q, hz, hfields, -⟩ := LanglandsStatement.exists_bundleChart X hH
  obtain ⟨T₀, M, i, -, hM⟩ := LanglandsSpectral.exists_model_isSchematicAt C Q hz
  obtain ⟨P, _, _, φ, U, h, DU, hφ, huniv⟩ := exists_universal_connection hμ F T₀
  have : Algebra.FiniteType k P := RingHom.finiteType_algebraMap.1
    (φ.comp_algebraMap ▸ hφ.comp (RingHom.finiteType_algebraMap.2 inferInstance))
  refine ⟨P, inferInstance, inferInstance, this, U, DU, fun R _ _ T DT ↦ ?_⟩
  obtain ⟨A, _, _, a, b, V, u, v, hb, hV⟩ := LanglandsSpectral.exists_smooth_square M hM T
  obtain ⟨DV, hv⟩ := v.exists_carries DT
  obtain ⟨χ, ⟨hχ, β, hβ, hβD⟩, -⟩ := huniv u DV
  refine ⟨A, inferInstance, inferInstance, b, χ, V, DV, v, β, hb,
    RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2 ⟨hb.flat, fun q ↦ ?_⟩, hv, hβD, ?_⟩
  · obtain ⟨TL, ⟨hL⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R q.asIdeal.ResidueField)
    obtain ⟨DL, -⟩ := hL.exists_carries DT
    obtain ⟨E, c, q₀, q₁, hE, -⟩ := LocalSystemPoint.exists_isGivenBy_of_connection hF DL
    obtain ⟨m⟩ := hfields ⟨⟨CommAlgCat.of k q.asIdeal.ResidueField, E⟩, c⟩ (Field.toIsField _)
    obtain ⟨f, hf, -⟩ := M.exists_map ⟨E, q₀, q₁, hE⟩ (m ≫ i.inv)
    obtain ⟨ξ, ⟨-, -, hξ, -⟩, -⟩ := hV _ f _ TL hf hL
    refine ⟨PrimeSpectrum.comap ξ.toRingHom ⊥, PrimeSpectrum.ext (Ideal.ext fun r ↦ ?_)⟩
    have hr : ξ (b r) = algebraMap R q.asIdeal.ResidueField r := DFunLike.congr_fun hξ r
    change ξ (b r) = 0 ↔ _
    rw [hr, Ideal.algebraMap_residueField_eq_zero]
  · intro A' _ _ f' g' V' D' u' v' hu' hv'
    obtain ⟨ξ, ⟨w, ⟨ha, hwu⟩, ⟨hb', hwv⟩⟩, hξ⟩ := hV A' _ f' V' (v'.comp h) u'
    replace hwu : (w.comp u).maps = (v'.comp h).maps := Prod.ext hwu.1 (Prod.ext hwu.2.1 hwu.2.2)
    replace hwv : (w.comp v).maps = u'.maps := Prod.ext hwv.1 (Prod.ext hwv.2.1 hwv.2.2)
    have hw : w.Carries DV D' := hv.of_comp hwv hu'
    have hm : ((w.comp β).comp h).maps = (v'.comp h).maps :=
      (Hom.maps_comp_congr (e₁ := w) hβ rfl).trans hwu
    have hg : ξ.comp χ = g' := (huniv (v'.comp h) D').unique
      ⟨(congrArg ξ.comp hχ).trans ha, w.comp β, hm, hw.comp hβD⟩ ⟨rfl, v', rfl, hv'⟩
    refine ⟨ξ, ⟨hb', hg, w, hwv, h.maps_eq_of_comp hg.symm hm⟩, ?_⟩
    rintro ξ' ⟨hf', hg', e, heu, hev⟩
    have hm' : (e.comp u).maps = (v'.comp h).maps :=
      (Hom.maps_comp_congr (e₁ := e) hβ.symm rfl).trans (Hom.maps_comp_congr (h₁ := h) rfl hev)
    exact hξ ξ' ⟨e, ⟨(congrArg ξ'.comp hχ).symm.trans (congrArg (·.comp φ) hg'),
      congrArg (·.1) hm', congrArg (·.2.1) hm', congrArg (·.2.2) hm'⟩,
      hf', congrArg (·.1) heu, congrArg (·.2.1) heu, congrArg (·.2.2) heu⟩

end ClassicalLanglands.BunG.TwoChartTorsor
