/-
The two notions of a symmetric monoidal complete n-fold Segal space agree.
-/
import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Monoidal
import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Gamma
import Canon.Lemmas.Links2.Proofs.HigherCat.NFoldSegal

/-!
# Symmetric monoidal complete n-fold Segal spaces

The older notion is a condition on a diagram on `Γ × (Δ^op)^n`, the official one is a condition on
a functor from `Γ` to n-uple simplicial spaces. The two categories of diagrams are equivalent, and
the two conditions agree along the equivalence.

## Main definitions and results

* `Published2.Links.HigherCat.segalGammaEquivalence`: the two forms of Segal's category.
* `Published2.Links.HigherCat.gammaSpaceEquivalence`: the two forms of `Γ`-objects.
* `Published2.Links.HigherCat.isSymmetricMonoidalCompleteNFoldSegalSpace_iff`
* `Published2.Links.HigherCat.isSymmetricMonoidalComplete_iff`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Published2.Links.HigherCat

open _root_.HigherCat _root_.HigherCat.Bridge

/-- The two forms of Segal's category: pointed maps, and maps defined away from the base point. -/
def segalGammaEquivalence : SegalGamma ≌ Canon.SegalGamma where
  functor := toCanonGamma
  inverse := fromCanonGamma
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
    (Category.comp_id _).trans ((fromCanonGamma_map_toCanonGamma f).symm.trans
      (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
    (Category.comp_id _).trans ((toCanonGamma_map_fromCanonGamma f).trans
      (Category.id_comp _).symm)

/-- Diagrams on `Γ × (Δ^op)^n` are functors from `Γ` to n-uple simplicial spaces. -/
def gammaSpaceEquivalence (n : ℕ) :
    Canon.GammaSpace.{u} n ≌ (SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :=
  Functor.currying.symm.trans segalGammaEquivalence.symm.congrLeft

variable {n : ℕ}

/-- At each multi-index the two forms of the Segal map to the `m`-th power of the level at `⟨1⟩` are
the same map. -/
theorem segalMap_eq (A : Canon.GammaSpace.{u} n) (m : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    A.segalMap m k = Limits.Pi.lift fun β : Fin m =>
      (((gammaSpaceEquivalence n).functor.obj A).map (SegalGamma.segalMorphism m β)).app k :=
  congrArg Limits.Pi.lift (funext fun β =>
    (congrArg (fun t => (A.levels.map t).app k) (toCanonGamma_map_segalMorphism m β)).symm)

/-- **The two notions of a symmetric monoidal complete n-fold Segal space agree**, along the
equivalence of the two categories of diagrams. -/
theorem isSymmetricMonoidalCompleteNFoldSegalSpace_iff {A : Canon.GammaSpace.{u} n} :
    A.IsSymmetricMonoidalCompleteNFoldSegalSpace ↔
      IsSymmetricMonoidalComplete ((gammaSpaceEquivalence n).functor.obj A) := by
  refine ⟨isSymmetricMonoidalComplete_ofGammaSpace, fun h => ?_⟩
  have hc : ∀ m, (A.level m).IsCompleteNFoldSegalSpace := fun m =>
    isCompleteNFoldSegalSpace_iff.2 (h.2 m)
  exact ⟨⟨fun m => (hc m).toIsNFoldSegalSpace, fun m k =>
    (isWeakEquivalence_iff _).2 (segalMap_eq A m k ▸ h.1.2 m k)⟩, hc⟩

/-- The two notions agree on every functor from `Γ` as well. -/
theorem isSymmetricMonoidalComplete_iff {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} :
    IsSymmetricMonoidalComplete B ↔
      ((gammaSpaceEquivalence n).inverse.obj B).IsSymmetricMonoidalCompleteNFoldSegalSpace := by
  have e := (gammaSpaceEquivalence n).counitIso.app B
  rw [isSymmetricMonoidalCompleteNFoldSegalSpace_iff]
  exact ⟨CobordismLurie.AnyUniverse.isSymmetricMonoidalComplete_of_iso e.symm,
    CobordismLurie.AnyUniverse.isSymmetricMonoidalComplete_of_iso e⟩

end Published2.Links.HigherCat
