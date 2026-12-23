import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Monoidal
import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.Duals.Witnesses.PicardSpace
import Canon.HigherCat.SymmetricMonoidalSegal
import Canon.Lemmas.HigherCat.DiscreteSpacePi
import Canon.Lemmas.HigherCat.InftyNCatFiniteProducts

/-!
# Segal's category and symmetric monoidal n-fold Segal spaces

The two forms of Segal's category are isomorphic, compatibly with the Segal morphisms. A diagram
on `Γ × (Δ^op)^n` is a symmetric monoidal n-fold Segal space exactly when the functor on `Γ` that
it gives is one levelwise and has Kan complexes as levels. When its values are complete this is
the condition with Dwyer–Kan equivalences; in general it asks for more.

## Main results

* `Published3.Links.Gamma.segalGamma_agreement`
* `Published3.Links.Gamma.isSymmetricMonoidal_iff`
* `Published3.Links.Gamma.isSymmetricMonoidalSegal_iff`
* `Published3.Links.Gamma.exists_isSymmetricMonoidalSegal_and_not`
-/

universe u

open CategoryTheory Limits Opposite Simplicial HigherCat HigherCat.Bridge

namespace Published3.Links.Gamma

/-- The two forms of Segal's category are isomorphic, and the isomorphism carries the Segal
morphisms of the one to those of the other. -/
theorem segalGamma_agreement :
    toCanonGamma ⋙ fromCanonGamma = 𝟭 HigherCat.SegalGamma ∧
      fromCanonGamma ⋙ toCanonGamma = 𝟭 Canon.SegalGamma ∧
        ∀ (m : ℕ) (β : Fin m), toCanonGamma.map (HigherCat.SegalGamma.segalMorphism m β) =
          Canon.SegalGamma.proj m β := by
  refine ⟨CategoryTheory.Functor.ext (fun _ => rfl) fun m k f => ?_,
    CategoryTheory.Functor.ext (fun _ => rfl) fun m k f => ?_, toCanonGamma_map_segalMorphism⟩
  · exact (fromCanonGamma_map_toCanonGamma f).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact (toCanonGamma_map_fromCanonGamma f).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {n : ℕ} (A : Canon.GammaSpace.{u} n)

/-- A diagram is a symmetric monoidal n-fold Segal space exactly when its functor on `Γ` is one
levelwise and has Kan complexes as levels. -/
theorem isSymmetricMonoidal_iff :
    A.IsSymmetricMonoidalNFoldSegalSpace ↔
      IsSymmetricMonoidal (ofGammaSpace A) ∧ ∀ m K, SSet.KanComplex ((A.level m).obj K) := by
  have e : ∀ (m : ℕ) k, (fun β : Fin m =>
      ((ofGammaSpace A).map (HigherCat.SegalGamma.segalMorphism m β)).app k) =
        fun β : Fin m => (A.levelMap (Canon.SegalGamma.proj m β)).app k := fun m k =>
    funext fun β => congrArg (fun t => (A.levels.map t).app k) (toCanonGamma_map_segalMorphism m β)
  constructor
  · refine fun h => ⟨⟨fun m => isNFoldSegal_of_canon (h.isNFold m), fun m k => ?_⟩,
      fun m => (h.isNFold m).isKan⟩
    rw [e]
    exact (isWeakEquivalence_iff _).1 (h.segal m k)
  · refine fun h => ⟨fun m => canon_isNFoldSegalSpace (h.1.1 m) (h.2 m), fun m k => ?_⟩
    rw [isWeakEquivalence_iff, Canon.GammaSpace.segalMap, ← e]
    exact h.1.2 m k

/-- For complete values the Segal maps may be asked to be Dwyer–Kan equivalences. -/
theorem isSymmetricMonoidalSegal_iff (hA : ∀ m, IsCompleteNFoldSegal (A.level m)) :
    A.IsSymmetricMonoidalNFoldSegalSpace ↔ IsSymmetricMonoidalSegal (ofGammaSpace A) := by
  rw [isSymmetricMonoidal_iff]
  refine ⟨fun h => ⟨h.1.1, isDwyerKanEquivalence_pi_lift_of_isSymmetricMonoidal h.1⟩,
    fun h => ⟨⟨h.1, fun m k => ?_⟩, fun m K => (hA m).2.1 K.unop⟩⟩
  exact (isWeakEquivalence_pi_lift_app_iff _ _ k).1
    ((h.2 m).isWeakEquivalence_app_of_isCompleteNFoldSegal (hA m)
      (ObjectProperty.prop_of_isLimit (P := IsCompleteNFoldSegal.{u} (n := n))
        (limit.isLimit (Discrete.functor _)) fun _ => hA 1) k)

/-- For values that are not complete the two conditions differ: the constant diagram on the nerve
of the category with two objects and one arrow between any two of them has Segal maps that are
Dwyer–Kan equivalences, but not levelwise weak equivalences. -/
theorem exists_isSymmetricMonoidalSegal_and_not :
    ∃ A : Canon.GammaSpace.{0} 1,
      IsSymmetricMonoidalSegal (ofGammaSpace A) ∧ ¬ A.IsSymmetricMonoidalNFoldSegalSpace := by
  let X : NUpleSimplicialSpace.{0} 1 := discreteSpace.obj (nerve (Codiscrete Bool))
  have e : ofGammaSpace (CategoryTheory.Prod.snd _ _ ⋙ X) = (Functor.const _).obj X :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun m k f => by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      ext K : 2
      exact X.map_id K
  refine ⟨CategoryTheory.Prod.snd _ _ ⋙ X, ?_, fun h => ?_⟩
  · rw [e]
    refine ⟨fun _ => isNFoldSegal_discreteSpace_nerve _, fun m => ?_⟩
    have := isIso_piComparison_discreteSpace fun _ : Fin m => nerve (Codiscrete Bool)
    have hm := (isDwyerKanEquivalence_discreteSpace_map_pi_lift_id Bool m).comp_isIso
      (piComparison discreteSpace.{0} fun _ : Fin m => nerve (Codiscrete Bool))
    rwa [← pi_lift_id_discreteSpace_obj] at hm
  · have h' := ((isSymmetricMonoidal_iff _).1 h).1
    rw [e] at h'
    exact isDwyerKanEquivalence_pi_lift_and_not_isSymmetricMonoidal_const_discreteSpace.2.2 h'

end Published3.Links.Gamma
