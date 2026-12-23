import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.Detection
import Canon.Lemmas.MainEquivalence.Covectors.ClosedFieldRoots

/-!
# Algebras of isomorphisms for gerbes of square roots

Over an algebraically closed field all square roots of a line are isomorphic, and maps of points
lift to them.  So the gerbe of square roots of a line on a prestack in groupoids has algebras of
isomorphisms if the prestack has, and smooth quasi-finite charts detect its crystals.

## Main result

* `LanglandsTheory.HasIsomorphismAlgebras.squareRootGerbe`
-/

universe u

open CategoryTheory DerivedGeometry LanglandsStatement LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

/-- **Gerbes of square roots have algebras of isomorphisms** if the base has. -/
theorem HasIsomorphismAlgebras.squareRootGerbe (h : HasIsomorphismAlgebras X) (L : StackLine X) :
    HasIsomorphismAlgebras (squareRootGerbe L) := by
  intro a₀ hd hf
  obtain ⟨a, m, hdom, hft, hinj, halg, B, _, _, q₁, q₂, hB, hq, hq'⟩ :=
    h (SquareRootPoint.point a₀) hd hf
  obtain ⟨N, hN, sq, hs, m, rfl⟩ := exists_squareRootPoint_push a₀ m
  let P : SquareRootPoint L := ⟨a, N, hN, sq, hs⟩
  refine ⟨P, m, hdom, hft, hinj, halg, B, inferInstance, inferInstance, q₁, q₂, hB,
    fun b φ ψ e => hq _ φ.point ψ.point e, fun K _ _ r => ?_⟩
  obtain ⟨K', _, _, g, c, φ, ψ, h, h₁, h₂⟩ := hq' K r
  let γ : K' →ₐ[k] AlgebraicClosure K' := IsScalarTower.toAlgHom k K' (AlgebraicClosure K')
  let f : X.p.obj c ⟶ CommAlgCat.of k (AlgebraicClosure K') := eqToHom h ≫ CommAlgCat.ofHom γ
  obtain ⟨c', χ, hχ⟩ := X.exists_lift c f
  have hc : X.p.obj c' = CommAlgCat.of k (AlgebraicClosure K') := IsHomLift.codomain_eq X.p f χ
  have hχ' : X.p.map χ ≫ eqToHom hc = f := by simp [IsHomLift.fac' X.p f χ]
  obtain ⟨N', hN', sq', hs', φ', hφ⟩ := exists_squareRootPoint_push P (φ ≫ χ)
  obtain ⟨ψ', hψ⟩ := SatakeTheory.MainEquivalence.exists_squareRootPoint_hom P
    ⟨c', N', hN', sq', hs'⟩ (eqToIso hc) (ψ ≫ χ)
  have key {θ : a ⟶ c} {q : X.p.obj a →ₐ[k] B}
      (hθ : X.p.map θ ≫ eqToHom h = CommAlgCat.ofHom ((g.comp r).comp q)) :
      X.p.map (θ ≫ χ) ≫ eqToHom hc = CommAlgCat.ofHom (((γ.comp g).comp r).comp q) := by
    rw [X.p.map_comp, Category.assoc, hχ', ← Category.assoc, hθ]
    rfl
  exact ⟨AlgebraicClosure K', inferInstance, inferInstance, γ.comp g, ⟨c', N', hN', sq', hs'⟩,
    φ', ψ', hc, (congrArg (X.p.map · ≫ eqToHom hc) hφ).trans (key h₁),
    (congrArg (X.p.map · ≫ eqToHom hc) hψ).trans (key h₂)⟩

end LanglandsTheory

end
