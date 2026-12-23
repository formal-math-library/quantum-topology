/-
The connections on a torsor on two charts form an affine space.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.SystemCategory
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.UniversalConnection

/-!
# The connections on a torsor

Let `T₀` be a torsor on two charts over the ground field, for a reductive group. If it has a
connection, then the connections on its base changes are the points of an affine space.

* `LanglandsSpectral.TwoChartSystem.exists_isInitial_structuredArrow`.
-/

noncomputable section

universe u

open CategoryTheory Limits
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral.TwoChartSystem

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {C : TwoChartCurve k} {E : C.CoordinateFields}
  {T₀ : TwoChartTorsor H C k}

/-- **The connections on a torsor** over the ground field form an affine space. -/
theorem exists_isInitial_structuredArrow (hH : HopfAlgebra.IsReductive k H)
    (A₀ : T₀.Connection E) :
    ∃ u : StructuredArrow (⟨.of k k, T₀⟩ : ChartFamily H C) (forget H E), Nonempty (IsInitial u) ∧
      IsDomain u.right.toChartFamily.base ∧ Algebra.Smooth k u.right.toChartFamily.base := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨S, _, _, φ, U, h, D, hS, hS', hD⟩ := exists_isDomain_universal_connection hμ A₀
  let s : TwoChartSystem H E := ⟨⟨.of k S, U⟩, D⟩
  let t : (⟨.of k k, T₀⟩ : ChartFamily H C) ⟶ (forget H E).obj s := ⟨CommAlgCat.ofHom φ, h⟩
  have ht (v : StructuredArrow (⟨.of k k, T₀⟩ : ChartFamily H C) (forget H E)) :
      Nonempty (Unique (.mk t ⟶ v)) := by
    obtain ⟨χ, ⟨e, he, heD⟩, hχ⟩ := hD v.hom.map v.right.connection
    have he' : (e.comp h).Agrees v.hom.map :=
      ⟨Subsingleton.elim _ _, congrArg (·.1) he, congrArg (·.2.1) he, congrArg (·.2.2) he⟩
    refine ⟨⟨StructuredArrow.homMk ⟨⟨CommAlgCat.ofHom χ, e⟩, heD⟩
      (ChartFamily.hom_ext_of_agrees he')⟩, fun m ↦ StructuredArrow.hom_ext _ _
        (Subtype.ext (ChartFamily.hom_ext_of_agrees ?_))⟩
    have hw : t ≫ m.right.1 = v.hom := StructuredArrow.w m
    have hm : (m.right.1.map.comp h).Agrees v.hom.map := hw ▸ Hom.agrees_rfl _
    exact h.agrees_of_comp (hχ _ ⟨m.right.1.map, Prod.ext hm.2.1 (Prod.ext hm.2.2.1 hm.2.2.2),
      m.right.2⟩) (hm.trans he'.symm)
  exact ⟨.mk t, ⟨@IsInitial.ofUnique _ _ _ fun v ↦ (ht v).some⟩, hS, hS'⟩

end LanglandsSpectral.TwoChartSystem
