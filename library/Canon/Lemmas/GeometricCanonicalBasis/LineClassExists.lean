import Canon.Lemmas.GeometricCanonicalBasis.LineClassExtension
import Canon.Lemmas.GeometricCanonicalBasis.LineClassStart

/-!
# Nontrivial classes of lines

There are classes of lines that do not vanish on the lines in a constant plane.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

open AdicComplex

/-- There are nontrivial classes of lines in a free module of rank at least two. -/
theorem LineClass.exists_isNontrivial {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [IsAlgClosed k]
    (hℓ : (ℓ : k) ≠ 0) {ι : Type} [Fintype ι] (hι : 2 ≤ Fintype.card ι) :
    ∃ c : LineClass ℓ k ι, c.IsNontrivial := by
  classical
  obtain ⟨Z, z, F, _, _, hF⟩ := exists_isUniversalLine ι (Spec (.of k))
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian z
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 hι
  obtain ⟨c, T, x, g, v, w, hg, hwv, hx, hc⟩ := exists_class_rowOpens hℓ hF hab
  obtain ⟨d, rfl⟩ := hF.surjective_pullbackClass hℓ {a, b} c
  refine ⟨hF.lineClass d, T, x ≫ (rowOpens F {a, b}).ι ≫ z, g, v, w, hg, hwv, fun h => hc ?_⟩
  rw [← hx] at h
  exact (pullbackClass_comp _ _ _).trans ((hF.lineClass_cls d _).symm.trans h)

end ComparisonTheorems.GeometricCanonicalBasis
