import Canon.Lemmas.LanglandsStatement.Whittaker.RegularCharacterTransition

/-!
# The coordinate of one simple root on `Bun_{N,ρ(ω)}`

The line of a simple root `α` of `ρ(ω)` is the canonical bundle.  The character of `Bun_{N,ρ(ω)}`
of the map that identifies the two, and of the zero maps for the other simple roots, reads the
coordinate of `α` only.

## Main result

* `LanglandsStatement.IsRhoTorsor.exists_simpleCoordinate`
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra BunUnipotent ClassicalLanglands
open ClassicalLanglands.CurveBridge AlgebraicGeometry.SplitTorus
open ClassicalLanglands.Picard (TwoChartCover)

namespace LanglandsStatement

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : Pinning k H Λ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {θ : X.left.Modules}
  {F : SchemeTorsor P.toBorelTorus.torusGroup X}

/-- **The coordinate of a simple root** is a function on `Bun_{N,ρ(ω)}`. -/
theorem IsRhoTorsor.exists_simpleCoordinate (hG : IsReductive k H)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hF : IsRhoTorsor P.toBorelTorus θ F)
    {D : TwoChartCover X.hom} (c : TwoCharts Λ X F (chartAlg X.hom D.U₀) (chartAlg X.hom D.U₁)
      (chartAlg X.hom (D.U₀ ⊓ D.U₁)) (chartAlgRes X.hom inf_le_left)
      (chartAlgRes X.hom inf_le_right))
    (hc₀ : c.chart₀ = chartι D.isAffineOpen₀) (hc₁ : c.chart₁ = chartι D.isAffineOpen₁)
    (α : P.simpleRoots) :
    ∃ (ψ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
        (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory)
      (l : P.simpleRoots → Module.Dual k (chartAlg X.hom (D.U₀ ⊓ D.U₁))),
      HasRootFunctionals c ψ l ∧ l α ≠ 0 ∧ ∀ β ≠ α, l β = 0 := by
  classical
  obtain ⟨e⟩ := hF.nonempty_iso_canonicalBundle hG hθω α.2
  let f : ∀ β : P.simpleRoots,
      F.associatedBundle (FDComod.character k β.1) ⟶ Scheme.canonicalBundle X.hom :=
    Function.update 0 α e.hom
  have hf : f α = e.hom := Function.update_self ..
  obtain ⟨ψ, hψ⟩ := exists_isCharacterOf hG f
  obtain ⟨l, hl, h⟩ := hψ.exists_hasRootFunctionals hG c hc₀ hc₁
  refine ⟨ψ, l, hl, fun h0 ↦ ?_, fun β hβ ↦ (h β).2 (Function.update_of_ne hβ _ _)⟩
  obtain ⟨t, ht⟩ := exists_isCechTrace (C := X) D.isAffineOpen₀ D.isAffineOpen₁ D.sup_eq_top
  obtain ⟨x, hx⟩ := ht.surjective 1
  have he : 𝟙 (Scheme.canonicalBundle X.hom) = 0 := by
    rw [← e.inv_hom_id, ← hf, (h α).1 h0, Limits.comp_zero]
  have h1 : x = 0 := congrArg (fun φ ↦ φ.app (D.U₀ ⊓ D.U₁) x) he
  exact zero_ne_one (((ht.eq_zero_iff x).2
    ⟨0, 0, by rw [h1, map_zero, map_zero, sub_zero]⟩).symm.trans hx)

end LanglandsStatement
