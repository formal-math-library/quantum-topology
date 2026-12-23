import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.JoinedSystems
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.InducedFamily

/-!
# Bundles with connection induced along a family of homomorphisms

A bundle with connection and a family of homomorphisms of groups over the affine line induce a
family of bundles with connection. So those induced along two members of the family are joined.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.Connection.isJoined_of_homFamily`
-/

noncomputable section

open HopfAlgebra Polynomial
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]
  {C : TwoChartCurve k} {E : C.CoordinateFields}

/-- **Systems induced along the homomorphisms of a family over the line** are joined. -/
theorem Connection.isJoined_of_homFamily (φ : HomFamily k A H k[X]) {ρ₀ ρ₁ : H →ₐc[k] A}
    (h₀ : ∀ {Z : Type u} [CommRing Z] [Algebra k Z] (δ : k[X] →ₐ[k] Z) g, δ X = 0 →
      φ.hom δ g = pointsComap ρ₀ Z g)
    (h₁ : ∀ {Z : Type u} [CommRing Z] [Algebra k Z] (δ : k[X] →ₐ[k] Z) g, δ X = 1 →
      φ.hom δ g = pointsComap ρ₁ Z g) {U : TwoChartTorsor A C k} {D : U.Connection E}
    {T₀ T₁ : TwoChartTorsor H C k} {D₀ : T₀.Connection E} {D₁ : T₁.Connection E}
    {s₀ : FamilyAlong ρ₀ T₀ U} {s₁ : FamilyAlong ρ₁ T₁ U} (hs₀ : s₀.Carries D₀ D)
    (hs₁ : s₁.Carries D₁ D) : D₀.IsJoined D₁ := by
  obtain ⟨V, ⟨i⟩⟩ := U.exists_hom (Algebra.ofId k k[X])
  obtain ⟨DV, hV⟩ := i.exists_carries D
  obtain ⟨T, ⟨r⟩⟩ := exists_familyOver φ V
  obtain ⟨DT, hT⟩ := r.exists_carries DV
  have key (t : k) : ∃ j : Hom (aeval t : k[X] →ₐ[k] k) V U, j.Carries DV D := by
    obtain ⟨j, hj⟩ := i.exists_factor (χ := aeval t) (Subsingleton.elim _ _) (Hom.id U)
    exact ⟨j, hV.of_comp hj ⟨AffineTorsor.Hom.isRestriction_one.2 fun _ ↦ rfl,
      AffineTorsor.Hom.isRestriction_one.2 fun _ ↦ rfl⟩⟩
  obtain ⟨j₀, hj₀⟩ := key 0
  obtain ⟨j₁, hj₁⟩ := key 1
  obtain ⟨m₀, a₀, b₀⟩ := r.exists_hom (x := aeval (0 : k)) (fun δ g ↦ h₀ _ g (by simp)) j₀ s₀
  obtain ⟨m₁, a₁, b₁⟩ := r.exists_hom (x := aeval (1 : k)) (fun δ g ↦ h₁ _ g (by simp)) j₁ s₁
  exact ⟨k[X], inferInstance, inferInstance, inferInstance, ⟨inferInstance, inferInstance⟩, T, DT,
    _, _, m₀, m₁, hT.carries hj₀ hs₀ a₀ b₀, hT.carries hj₁ hs₁ a₁ b₁⟩

end ClassicalLanglands.BunG.TwoChartTorsor
