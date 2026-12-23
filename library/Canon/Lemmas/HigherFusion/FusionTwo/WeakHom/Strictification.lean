import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Factor
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.StrictEnd
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.WordTransformation

/-!
# Monoidal 2-functors out of a resolution are strict

A monoidal 2-functor between linear Gray monoids whose underlying 2-functor is a linear equivalence
becomes strict on the standard resolution, up to a monoidal transformation with equivalences as
components.

## Main results

* `HigherFusion.LinearGrayCat.exists_strictification`
-/

universe w u

open CategoryTheory Bicategory

namespace HigherFusion.LinearGrayCat

variable {k : Type w} [Field k] {C D : LinearGrayCat.{w, u} k (Fin 1)}

private theorem exists_strictification_reindex {r : Fin 1 → Fin 1} (hr : r = fun _ => 0)
    (H : MonoidalHomomorphism ((C.reindex r).monoidalBicategory 0)
      ((D.reindex r).monoidalBicategory 0)) (hH : H.toPseudofunctor.IsLinear k) :
    ∃ (Φ : (C.reindex r).resolution.left ⟶ D.reindex r) (θ : MonoidalTransformation (strictHom Φ)
      (FurtherNotions.compHomomorphism (C.reindex r).counitHom H)),
        ∀ a, Bicategory.IsEquivalence (θ.app a) := by
  subst hr
  let H' : MonoidalHomomorphism (C.monoidalBicategory 0) (D.monoidalBicategory 0) := H
  have : H'.toMonoidalHomomorphismData.toPseudofunctor.IsLinear k := hH
  obtain ⟨G, hG⟩ := Ends.exists_comp_tgtFunctor H'
  have h (Ψ) (hΨ : G ≫ Ends.tgtFunctor H' = Ψ) : ∃ θ : MonoidalTransformation (Ends.srcHom G)
      (FurtherNotions.compHomomorphism (Functor.strictTensorHom 0 Ψ).monoidalHomomorphism H'),
        ∀ a, Bicategory.IsEquivalence (θ.app a) := by
    subst hΨ
    exact Ends.exists_wordTransformation G
  exact ⟨G ≫ Ends.srcFunctor H', h _ hG⟩

/-- **Monoidal 2-functors are strict on the standard resolution**, up to a monoidal transformation
with equivalences as components. -/
theorem exists_strictification (H : MonoidalHomomorphism (C.monoidalBicategory 0)
    (D.monoidalBicategory 0)) (hH : IsLinearBiequivalence k H.toPseudofunctor) :
    ∃ (Φ : C.resolution.left ⟶ D) (θ : MonoidalTransformation (strictHom Φ)
      (FurtherNotions.compHomomorphism C.counitHom H)), ∀ a, Bicategory.IsEquivalence (θ.app a) :=
  exists_strictification_reindex (C := C) (D := D) (r := id)
    (funext fun _ => Subsingleton.elim _ _) H hH.isLinear

end HigherFusion.LinearGrayCat
