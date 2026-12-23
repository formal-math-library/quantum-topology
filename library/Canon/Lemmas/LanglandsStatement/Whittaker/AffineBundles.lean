import Canon.Lemmas.ClassicalLanglands.BunUnipotent.IndependentAtlas
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.LineSections
import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasPoint

/-!
# Torus bundles whose roots have no sections

If the lines of the positive roots of a torus bundle have no sections, the bundles of the unipotent
radical with this torus bundle have no automorphisms and form an affine space.

## Main result

* `LanglandsStatement.BunUnipotentPoint.exists_atlasPoint_of_sections`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands ClassicalLanglands.CurveBridge HopfAlgebra
open HopfAlgebra.BorelTorus BunUnipotent BunUnipotent.Cospan

namespace LanglandsStatement.BunUnipotentPoint

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : IsReductive k (A := H)) (P : BorelTorus k H X)
  (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
  (F : SchemeTorsor P.torusGroup C)

include hG in
/-- **The bundles with fixed torus bundle are an affine space** if the lines of the positive roots
have no sections. -/
theorem exists_atlasPoint_of_sections
    (hF : ∀ β ∈ P.positiveRoots, ∀ s : Γ(F.associatedBundle (FDComod.character k β), ⊤), s = 0) :
    ∃ (n : ℕ) (a₀ : BunUnipotentPoint P C F),
      a₀.borel.algebra = CommAlgCat.of k (MvPolynomial (Fin n) k) ∧
        ∀ a : BunUnipotentPoint P C F, ∃ (b : BunUnipotentPoint P C F) (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b)
          (x : Fin 0 → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
          ∀ {y : BunUnipotentPoint P C F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
            ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀ := by
  classical
  have : IsIntegral C.left := CurveBridge.isIntegral C.hom
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  let _ := HasDerivedCategory.standard C.left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  obtain ⟨U₀, U₁, h₀, h₁, hcov, h₀₁, _, c, hc₀, hc₁⟩ :=
    BunUnipotent.exists_curveTwoCharts (k := k) (C := C) F
  obtain ⟨d, hd⟩ := BunUnipotent.TwoCharts.exists_characterDegree h₀ h₁ h₀₁ hcov c hc₀ hc₁
  obtain ⟨deg, I, _, G, hA, hI⟩ := P.exists_generators_radical hG
  have (i : I) := (hd (G.degree i)).2.2.1
  have (i : I) := (hd (G.degree i)).2.2.2.1
  have hN := P.hasAtlas_radicalCospan G hA (chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀))
    (chartAlgRes C.hom (inf_le_right : U₀ ⊓ U₁ ≤ U₁)) c.point
  rw [Finset.sum_eq_zero (f := fun i => Module.finrank k (LinearMap.ker _)) fun i _ => by
    rw [c.ker_lineDifference_eq_bot h₀ h₁ h₀₁ hcov hc₀ hc₁ (hF _ (hI i)), finrank_bot]] at hN
  obtain ⟨π⟩ := P.nonempty_presentation_of_twoCharts hG c
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨a, ha, hpairs⟩ := exists_atlas hA hinj hr c π hN
  exact ⟨_, a, ha, hpairs⟩

end LanglandsStatement.BunUnipotentPoint

end
