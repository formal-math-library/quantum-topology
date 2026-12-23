/-
Two modules over one algebra are the modules with a bar resolution.
-/
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.BarResolutionExists

/-!
# Pairs of modules have bar resolutions

A left module `M` in the arrows from `x` to `y` and a right module `N` among the endomorphisms of
the unit have a bar resolution `N ⊗ α^{⊗ n} ⊗ M` exactly when both are modules over the algebra `α`.

* `HigherFusion.isModulePair_iff_exists_isBarDiagram`
-/

open CategoryTheory Simplicial Opposite HigherCat TensorCat

namespace HigherFusion

/-- **A pair of modules over `α` is a pair with a bar resolution.** In a complete symmetric monoidal
3-category, `M` is a left module over `α` in the arrows from `x` to `y` and `N` a right module over
`α` among the endomorphisms of the unit exactly when some diagram is their bar resolution over
`α`, the one whose colimit is the relative tensor product `N ⊠_α M`. -/
theorem isModulePair_iff_exists_isBarDiagram {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete C) {α : CoherentMap monadShape (C.obj (1 : ℕ))}
    {x y : (C.obj (1 : ℕ)).Obj} {M : CoherentMap leftModuleShape (C.obj (1 : ℕ))}
    {N : CoherentMap rightModuleShape (C.obj (1 : ℕ))} :
    IsModulePair C α x y M N ↔ ∃ B, IsBarDiagram C (· = α) x y M N B := by
  constructor
  · intro hp
    obtain ⟨R, h₀, h₁⟩ := FurtherTheory.GappedBoundary.exists_segalPair hC.1
      (ModulePairs.kanComplex_obj hC) N (constDiagram rightModuleShape (C.obj (1 : ℕ)) y)
    obtain ⟨G, hM, hR⟩ := BarResolution.exists_coherent_modules (hC.2 (1 : ℕ)).1.1
      (ModulePairs.kanComplex_obj hC _) M _
      (ModulePairs.π₀_monad_eq_of_isModulePair hC hp h₀ h₁).symm
    exact ModulePairs.exists_isBarDiagram_of_extension hC rfl hp h₀ h₁ hM hR.symm
  · rintro ⟨B, hB⟩
    have eq := fun a b => isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 (1 : ℕ)) a b
    obtain ⟨_, rfl, h⟩ := ModulePairs.exists_isModulePair_of_isBarDiagram
      (fun e hz => (eq _ _).2 (e.trans ((eq _ _).1 hz))) hB
    exact h

end HigherFusion
