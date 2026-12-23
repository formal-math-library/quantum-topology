/-
The choices in the definition of coloured Khovanov homology along one tube.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lemmas.CategoryTheory.GradedModuleObject
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.GeneratorUniqueness
import Canon.Lemmas.KhovanovStudies.ColouredUnique.Extension

/-!
# Cabling functors and their extensions to colours are unique

A functor whose generators act by all the surfaces that represent them is, up to a natural
isomorphism, the only cabling functor of its tube, and so is the value of its extension at every
tuple of colours.

## Main results

* `KhovanovStudies.nonempty_natIso_of_actsByCobordisms`: cabling functors along one tube agree.
* `KhovanovStudies.nonempty_iso_value_of_actsByCobordisms`: so do their values at colours.
-/

noncomputable section

open CategoryTheory FoamCat FoamCat.KirbyColour
open scoped Manifold

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive

namespace KhovanovStudies

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {A : Lasagna.Theory.{0} k 2}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {Φ Φ' : MultilinearFunctor k n}

omit [CharZero k] in
/-- A class has one image under a diagram. -/
theorem eq_of_isShellImage {K K' : Lasagna.SphereLink}
    {E : Lasagna.Diagram (fun _ : Unit => K) K'} {p q : ℤ × ℤ} {x : A.space K p}
    {y y' : A.space K' q} (h : IsShellImage E x y) (h' : IsShellImage E x y') : y = y' :=
  DirectSum.of_injective (β := fun r => A.space K' r) q (h.symm.trans h')

/-- **Cabling functors agree**: a cabling functor is naturally isomorphic to every functor along its
tube whose generators act by their cobordisms. -/
theorem nonempty_natIso_of_actsByCobordisms (hΦ : IsKhovanovCablingFunctor A T Φ)
    (hΦ' : ActsByCobordisms A T Φ') : Nonempty (Φ.toFunctor ≅ Φ'.toFunctor) := by
  obtain ⟨η, hu, ha, hh⟩ := hΦ.exists_cableIso
  obtain ⟨η', hu', ha', hh'⟩ := hΦ'
  let e (t : Fin n → ℤ) (m : Fin n → ℕ) :
      Φ.toFunctor.obj (powers k t m) ≅ Φ'.toFunctor.obj (powers k t m) :=
    GradedObject.isoMk _ _ fun p => ((η t m p).trans (η' t m p).symm).toModuleIso
  have square : ∀ {t t' : Fin n → ℤ} {m m' : Fin n → ℕ} (f : powers k t m ⟶ powers k t' m'),
      (∀ p x, η t' m' p ((Φ.toFunctor.map f p).hom x) =
        η' t' m' p ((Φ'.toFunctor.map f p).hom ((η' t m p).symm (η t m p x)))) →
      Φ.toFunctor.map f ≫ (e t' m').hom = (e t m).hom ≫ Φ'.toFunctor.map f := fun f h =>
    funext fun p => ModuleCat.hom_ext (LinearMap.ext fun x =>
      (LinearEquiv.symm_apply_eq _).2 (h p x))
  obtain ⟨α, -⟩ := MultilinearFunctor.exists_iso_of_generatorMaps e
    (fun t m i j hj => square _ fun p x => by
      obtain ⟨S, E, hS, hE, hx⟩ := hu t m i j hj
      have h' := hu' t m i j hj p ((η' t m p).symm (η t m p x)) S hS E hE
      rw [LinearEquiv.apply_symm_apply] at h'
      exact eq_of_isShellImage (hx p x) h')
    (fun t m i j hj => square _ fun p x => by
      obtain ⟨S, E, hS, hE, hx⟩ := ha t m i j hj
      have h' := ha' t m i j hj p ((η' t (addPair m i) p).symm (η t (addPair m i) p x)) S hS E hE
      rw [LinearEquiv.apply_symm_apply] at h'
      exact eq_of_isShellImage (hx p x) h')
    fun t m a => square _ fun p x => by
      obtain ⟨S, E, hS, hE, hx⟩ := hh t m a
      have h' := hh' t m a p ((η' t m p).symm (η t m p x)) S hS E hE
      rw [LinearEquiv.apply_symm_apply, ← two_smul k] at h'
      exact smul_right_injective _ (two_ne_zero : (2 : k) ≠ 0) (eq_of_isShellImage (hx p x) h')
  exact ⟨α⟩

/-- **Values at colours agree**: the extensions to colours of two such functors along one tube have
isomorphic values at every tuple of colours, in every bidegree. -/
theorem nonempty_iso_value_of_actsByCobordisms (hΦ : IsKhovanovCablingFunctor A T Φ)
    (hΦ' : ActsByCobordisms A T Φ')
    {Ψ Ψ' : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hΨ : IsColourExtension Φ.toFunctor Ψ) (hΨ' : IsColourExtension Φ'.toFunctor Ψ')
    (X : Fin n → AnnularColour k) (p : ℤ × ℤ) : Nonempty (Ψ.obj X p ≅ Ψ'.obj X p) := by
  obtain ⟨α⟩ := nonempty_natIso_of_actsByCobordisms hΦ hΦ'
  have := GradedModuleObject.hasFiniteBiproducts (k := k) (I := ℤ × ℤ)
  obtain ⟨β⟩ := nonempty_iso_of_isColourExtension hΨ hΨ' α
  exact ⟨(GradedObject.eval p).mapIso (β.app X)⟩

end KhovanovStudies

end
